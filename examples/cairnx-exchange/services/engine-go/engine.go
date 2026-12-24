package main

import (
	"cairnxkernel"
	"encoding/json"
	"errors"
	"fmt"
	"sort"
	"sync"
	"time"
)

const (
	genesisRefPriceCents int64 = 68000
	defaultOrderTtlMs    int64 = 60000
	maxRecentTrades            = 200
	maxRecentLiqs              = 100
)

var (
	ErrUnknownAccount = errors.New("unknown account_id")
	ErrUnknownOrder   = errors.New("unknown order_id")
	ErrInvalidEnum    = errors.New("invalid enum value")
)

type Engine struct {
	mu sync.Mutex

	wal       *WAL
	kernelDir string

	refPriceCents  int64
	markPriceCents int64
	priceShockBps  int32
	manualHalt     bool
	circuitState   cairnxkernel.CairnxTypesCircuitState
	lastFundBps    int32

	initialSystemCents    int64
	clearingPoolCents     int64
	protocolTreasuryCents int64
	referrerPoolCents     int64
	insuranceFundCents    int64

	accountOrder []string
	accounts     map[string]*Account

	bids         []*Order
	asks         []*Order
	closedOrders map[string]*Order

	recentTrades []Trade
	recentLiqs   []LiquidationEvent

	walSeq            uint64
	nextOrderNum      uint64
	nextOrderSeq      uint64
	nextTradeNum      uint64
	totalOrders       uint64
	totalFills        uint64
	totalRejects      uint64
	totalCancels      uint64
	totalLiquidations uint64
	totalVolumeCents  int64

	subs map[chan StateSnapshot]struct{}
}

func NewEngine(walPath string, kernelDir string) (*Engine, error) {
	e := &Engine{
		kernelDir:    kernelDir,
		accounts:     make(map[string]*Account),
		closedOrders: make(map[string]*Order),
		recentTrades: make([]Trade, 0),
		recentLiqs:   make([]LiquidationEvent, 0),
		subs:         make(map[chan StateSnapshot]struct{}),
	}
	e.seedLocked()

	records, err := ReadWAL(walPath)
	if err != nil {
		return nil, err
	}
	for _, rec := range records {
		if err := e.replayRecordLocked(rec); err != nil {
			return nil, fmt.Errorf("replay wal seq=%d kind=%s: %w", rec.Seq, rec.Kind, err)
		}
	}

	wal, err := OpenWAL(walPath)
	if err != nil {
		return nil, err
	}
	e.wal = wal
	return e, nil
}

func (e *Engine) Close() error {
	e.mu.Lock()
	defer e.mu.Unlock()
	for ch := range e.subs {
		close(ch)
		delete(e.subs, ch)
	}
	return e.wal.Close()
}

func (e *Engine) seedLocked() {
	e.refPriceCents = genesisRefPriceCents
	e.markPriceCents = genesisRefPriceCents
	e.priceShockBps = 0
	e.manualHalt = false
	e.circuitState = cairnxkernel.CairnxRiskEvaluateCircuitBreaker(0, false)

	e.clearingPoolCents = 0
	e.protocolTreasuryCents = 0
	e.referrerPoolCents = 0
	e.insuranceFundCents = 10_000_000

	seeded := []*Account{
		{ID: "maker_desk", Name: "MakerDesk MM", Vip: cairnxkernel.CairnxTypesVipTierVip5, HasReferrer: false, CashCents: 500_000_000},
		{ID: "alpha_fund", Name: "AlphaQuant Fund", Vip: cairnxkernel.CairnxTypesVipTierVip2, HasReferrer: true, CashCents: 150_000_000},
		{ID: "retail_alice", Name: "Alice Retail", Vip: cairnxkernel.CairnxTypesVipTierVip0, HasReferrer: true, CashCents: 2_500_000},
		{ID: "whale_bob", Name: "Bob Leveraged", Vip: cairnxkernel.CairnxTypesVipTierVip1, HasReferrer: false, CashCents: 1_500_000, PositionQty: 150, EntryPriceCents: genesisRefPriceCents},
		{ID: "hedger_carol", Name: "Carol Short Hedge", Vip: cairnxkernel.CairnxTypesVipTierVip3, HasReferrer: false, CashCents: 50_000_000, PositionQty: -150, EntryPriceCents: genesisRefPriceCents},
	}

	var sumCash int64
	for _, a := range seeded {
		e.accountOrder = append(e.accountOrder, a.ID)
		e.accounts[a.ID] = a
		sumCash += a.CashCents
	}
	e.initialSystemCents = sumCash + e.clearingPoolCents + e.protocolTreasuryCents + e.referrerPoolCents + e.insuranceFundCents

	type seedOrd struct {
		id    string
		acct  string
		side  cairnxkernel.CairnxTypesOrderSide
		price int64
		qty   int32
	}
	orders := []seedOrd{
		{"seed-bid-1", "maker_desk", cairnxkernel.CairnxTypesOrderSideBuy, 67950, 25},
		{"seed-bid-2", "alpha_fund", cairnxkernel.CairnxTypesOrderSideBuy, 67900, 40},
		{"seed-bid-3", "maker_desk", cairnxkernel.CairnxTypesOrderSideBuy, 67800, 55},
		{"seed-bid-4", "maker_desk", cairnxkernel.CairnxTypesOrderSideBuy, 67600, 70},
		{"seed-bid-5", "alpha_fund", cairnxkernel.CairnxTypesOrderSideBuy, 67400, 90},
		{"seed-bid-6", "maker_desk", cairnxkernel.CairnxTypesOrderSideBuy, 67000, 120},
		{"seed-ask-1", "maker_desk", cairnxkernel.CairnxTypesOrderSideSell, 68050, 25},
		{"seed-ask-2", "alpha_fund", cairnxkernel.CairnxTypesOrderSideSell, 68100, 40},
		{"seed-ask-3", "maker_desk", cairnxkernel.CairnxTypesOrderSideSell, 68200, 55},
		{"seed-ask-4", "maker_desk", cairnxkernel.CairnxTypesOrderSideSell, 68400, 70},
		{"seed-ask-5", "alpha_fund", cairnxkernel.CairnxTypesOrderSideSell, 68600, 90},
		{"seed-ask-6", "maker_desk", cairnxkernel.CairnxTypesOrderSideSell, 69000, 120},
	}
	for _, s := range orders {
		e.nextOrderSeq++
		o := &Order{
			OrderID:         s.id,
			OrderSeq:        e.nextOrderSeq,
			AccountID:       s.acct,
			Side:            s.side,
			OrderType:       cairnxkernel.CairnxTypesOrderTypeLimit,
			Tif:             cairnxkernel.CairnxTypesTimeInForceGtc,
			OriginalQty:     s.qty,
			RemainingQty:    s.qty,
			LimitPriceCents: s.price,
			Leverage:        1,
			Status:          cairnxkernel.CairnxTypesOrderStatusOpen,
		}
		e.insertRestingOrderLocked(o)
	}
}

// --- Pure accounting helpers (strict penny conservation) ---

func abs64(v int64) int64 {
	if v < 0 {
		return -v
	}
	return v
}

func (e *Engine) unrealizedPnlLocked(a *Account) int64 {
	if a.PositionQty > 0 {
		return (e.markPriceCents - a.EntryPriceCents) * int64(a.PositionQty)
	}
	if a.PositionQty < 0 {
		return (a.EntryPriceCents - e.markPriceCents) * int64(-a.PositionQty)
	}
	return 0
}

func (e *Engine) accountEquityLocked(a *Account) int64 {
	return a.CashCents + e.unrealizedPnlLocked(a)
}

func (e *Engine) accountNotionalLocked(a *Account) int64 {
	return abs64(int64(a.PositionQty)) * e.markPriceCents
}

func (e *Engine) accountUsedMarginLocked(a *Account) int64 {
	notional := e.accountNotionalLocked(a)
	if notional <= 0 {
		return 0
	}
	return cairnxkernel.CairnxRiskCeilBps64(notional, cairnxkernel.CairnxRiskBracketMaintBps(notional)) * 2
}

// applyPositionFillLocked updates position, weighted-average entry, and realizes PnL
// against clearingPoolCents so net system cents never drift.
func (e *Engine) applyPositionFillLocked(a *Account, side cairnxkernel.CairnxTypesOrderSide, qty int32, execPrice int64) {
	if qty <= 0 {
		return
	}
	delta := qty
	if side == cairnxkernel.CairnxTypesOrderSideSell {
		delta = -qty
	}
	pos := a.PositionQty
	if pos == 0 {
		a.PositionQty = delta
		a.EntryPriceCents = execPrice
		return
	}
	if (pos > 0 && delta > 0) || (pos < 0 && delta < 0) {
		oldAbs := abs64(int64(pos))
		qty64 := int64(qty)
		newAbs := oldAbs + qty64
		a.EntryPriceCents = (oldAbs*a.EntryPriceCents + qty64*execPrice) / newAbs
		a.PositionQty = pos + delta
		return
	}

	oldAbs := abs64(int64(pos))
	qty64 := int64(qty)
	closeQty := oldAbs
	if qty64 < closeQty {
		closeQty = qty64
	}
	var realized int64
	if pos > 0 {
		realized = (execPrice - a.EntryPriceCents) * closeQty
	} else {
		realized = (a.EntryPriceCents - execPrice) * closeQty
	}
	a.CashCents += realized
	a.RealizedPnl += realized
	e.clearingPoolCents -= realized

	newPos := pos + delta
	a.PositionQty = newPos
	if newPos == 0 {
		a.EntryPriceCents = 0
	} else if qty64 > oldAbs {
		a.EntryPriceCents = execPrice
	}
}

func (e *Engine) applyFeeSplitLocked(a *Account, fee cairnxkernel.CairnxTypesFeeSplit) {
	if fee.TotalFeeCents == 0 {
		return
	}
	a.CashCents -= fee.TotalFeeCents
	a.TotalFeesPaid += fee.TotalFeeCents
	e.protocolTreasuryCents += fee.ProtocolFeeCents
	e.referrerPoolCents += fee.ReferrerFeeCents
}

// --- Orderbook helpers ---

func (e *Engine) oppositeBookLocked(side cairnxkernel.CairnxTypesOrderSide) []*Order {
	if side == cairnxkernel.CairnxTypesOrderSideBuy {
		return e.asks
	}
	return e.bids
}

func (e *Engine) removeTopOppositeLocked(side cairnxkernel.CairnxTypesOrderSide) {
	if side == cairnxkernel.CairnxTypesOrderSideBuy {
		e.asks = e.asks[1:]
	} else {
		e.bids = e.bids[1:]
	}
}

func (e *Engine) bestOppositePriceLocked(side cairnxkernel.CairnxTypesOrderSide) int64 {
	opp := e.oppositeBookLocked(side)
	if len(opp) == 0 {
		return 0
	}
	return opp[0].LimitPriceCents
}

func (e *Engine) insertRestingOrderLocked(o *Order) {
	if o.Side == cairnxkernel.CairnxTypesOrderSideBuy {
		e.bids = append(e.bids, o)
		sort.SliceStable(e.bids, func(i, j int) bool {
			if e.bids[i].LimitPriceCents != e.bids[j].LimitPriceCents {
				return e.bids[i].LimitPriceCents > e.bids[j].LimitPriceCents
			}
			return e.bids[i].OrderSeq < e.bids[j].OrderSeq
		})
	} else {
		e.asks = append(e.asks, o)
		sort.SliceStable(e.asks, func(i, j int) bool {
			if e.asks[i].LimitPriceCents != e.asks[j].LimitPriceCents {
				return e.asks[i].LimitPriceCents < e.asks[j].LimitPriceCents
			}
			return e.asks[i].OrderSeq < e.asks[j].OrderSeq
		})
	}
}

func (e *Engine) findOpenOrderLocked(orderID string) (*Order, int, cairnxkernel.CairnxTypesOrderSide) {
	for i, o := range e.bids {
		if o.OrderID == orderID {
			return o, i, cairnxkernel.CairnxTypesOrderSideBuy
		}
	}
	for i, o := range e.asks {
		if o.OrderID == orderID {
			return o, i, cairnxkernel.CairnxTypesOrderSideSell
		}
	}
	return nil, -1, 0
}

func (e *Engine) removeOrderAtLocked(side cairnxkernel.CairnxTypesOrderSide, idx int) {
	if side == cairnxkernel.CairnxTypesOrderSideBuy {
		e.bids = append(e.bids[:idx], e.bids[idx+1:]...)
	} else {
		e.asks = append(e.asks[:idx], e.asks[idx+1:]...)
	}
}

func (e *Engine) pushTradeLocked(t Trade) {
	e.recentTrades = append([]Trade{t}, e.recentTrades...)
	if len(e.recentTrades) > maxRecentTrades {
		e.recentTrades = e.recentTrades[:maxRecentTrades]
	}
}

func (e *Engine) pushLiqLocked(ev LiquidationEvent) {
	e.recentLiqs = append([]LiquidationEvent{ev}, e.recentLiqs...)
	if len(e.recentLiqs) > maxRecentLiqs {
		e.recentLiqs = e.recentLiqs[:maxRecentLiqs]
	}
}

// --- Core state transitions (shared between live execution and WAL replay) ---

func (e *Engine) executeOrderSubmitLocked(
	orderID string,
	tsMs int64,
	acct *Account,
	side cairnxkernel.CairnxTypesOrderSide,
	orderType cairnxkernel.CairnxTypesOrderType,
	tif cairnxkernel.CairnxTypesTimeInForce,
	qty int32,
	limitPrice int64,
	leverage int32,
	isReduceOnly bool,
	nowMs int64,
	expiresAtMs int64,
) (WalOrderSubmitPayload, WalOrderSubmitKernel, int, int) {
	e.totalOrders++

	bestOpp := e.bestOppositePriceLocked(side)
	estPrice := limitPrice
	if orderType == cairnxkernel.CairnxTypesOrderTypeMarket {
		estPrice = bestOpp
		if estPrice <= 0 {
			estPrice = e.markPriceCents
		}
	}
	var orderNotional int64
	if estPrice > 0 && qty > 0 {
		orderNotional = estPrice * int64(qty)
	}

	isMaker := false
	if orderType == cairnxkernel.CairnxTypesOrderTypeLimit {
		if tif == cairnxkernel.CairnxTypesTimeInForcePostOnly || bestOpp == 0 {
			isMaker = true
		} else if side == cairnxkernel.CairnxTypesOrderSideBuy && limitPrice < bestOpp {
			isMaker = true
		} else if side == cairnxkernel.CairnxTypesOrderSideSell && limitPrice > bestOpp {
			isMaker = true
		}
	}

	riskIn := cairnxkernel.CairnxTypesRiskCheckInput{
		NowMs:              nowMs,
		ExpiresAtMs:        expiresAtMs,
		EquityCents:        e.accountEquityLocked(acct),
		UsedMarginCents:    e.accountUsedMarginLocked(acct),
		OrderNotionalCents: orderNotional,
		RequestedLeverage:  leverage,
		Vip:                acct.Vip,
		IsMaker:            isMaker,
		Circuit:            e.circuitState,
		IsReduceOnly:       isReduceOnly,
	}
	riskOut := cairnxkernel.CairnxRiskAssessOrderRisk(riskIn)

	payload := WalOrderSubmitPayload{
		OrderID:         orderID,
		AccountID:       acct.ID,
		Side:            int32(side),
		OrderType:       int32(orderType),
		Tif:             int32(tif),
		Qty:             qty,
		LimitPriceCents: limitPrice,
		Leverage:        leverage,
		IsReduceOnly:    isReduceOnly,
		NowMs:           nowMs,
		ExpiresAtMs:     expiresAtMs,
	}

	matchSteps := make([]WalMatchStep, 0)
	if riskOut.Code != cairnxkernel.CairnxTypesRejectCodeOk {
		e.totalRejects++
		e.nextOrderSeq++
		e.closedOrders[orderID] = &Order{
			OrderID:         orderID,
			OrderSeq:        e.nextOrderSeq,
			AccountID:       acct.ID,
			Side:            side,
			OrderType:       orderType,
			Tif:             tif,
			OriginalQty:     qty,
			RemainingQty:    qty,
			LimitPriceCents: limitPrice,
			Leverage:        leverage,
			IsReduceOnly:    isReduceOnly,
			Status:          cairnxkernel.CairnxTypesOrderStatusRejected,
			CreatedAtMs:     nowMs,
			ExpiresAtMs:     expiresAtMs,
		}
		k := WalOrderSubmitKernel{
			RiskIn:      toWalRiskIn(riskIn),
			RiskOut:     toWalRiskOut(riskOut),
			MatchSteps:  matchSteps,
			FinalStatus: int32(cairnxkernel.CairnxTypesOrderStatusRejected),
		}
		return payload, k, int(riskOut.Code), 0
	}

	remaining := qty
	finalStatus := cairnxkernel.CairnxTypesOrderStatusOpen
	lastCode := cairnxkernel.CairnxTypesRejectCodeOk
	fillsCount := 0

	for remaining > 0 {
		opp := e.oppositeBookLocked(side)
		if len(opp) == 0 {
			stepIn := cairnxkernel.CairnxTypesMatchStepInput{
				Side:              side,
				OrderType:         orderType,
				Tif:               tif,
				OrderQty:          remaining,
				AvailableQty:      0,
				LimitPriceCents:   limitPrice,
				BestOppositeCents: 0,
				SameOwner:         false,
				Vip:               acct.Vip,
				HasReferrer:       acct.HasReferrer,
				Circuit:           e.circuitState,
			}
			stepOut := cairnxkernel.CairnxMatchingExecuteFillStep(stepIn)
			matchSteps = append(matchSteps, WalMatchStep{
				In:  toWalMatchIn(stepIn),
				Out: toWalMatchOut(stepOut),
			})
			lastCode = stepOut.Code
			finalStatus = stepOut.Status
			remaining = stepOut.RemainingQty
			break
		}

		makerOrder := opp[0]
		makerAcct := e.accounts[makerOrder.AccountID]
		stepIn := cairnxkernel.CairnxTypesMatchStepInput{
			Side:              side,
			OrderType:         orderType,
			Tif:               tif,
			OrderQty:          remaining,
			AvailableQty:      makerOrder.RemainingQty,
			LimitPriceCents:   limitPrice,
			BestOppositeCents: makerOrder.LimitPriceCents,
			SameOwner:         makerOrder.AccountID == acct.ID,
			Vip:               acct.Vip,
			HasReferrer:       acct.HasReferrer,
			Circuit:           e.circuitState,
		}
		stepOut := cairnxkernel.CairnxMatchingExecuteFillStep(stepIn)
		lastCode = stepOut.Code

		if stepOut.FilledQty > 0 {
			takerFeeIn := cairnxkernel.CairnxTypesFeeInput{
				GrossCents:  stepOut.GrossNotionalCents,
				Vip:         acct.Vip,
				IsMaker:     false,
				HasReferrer: acct.HasReferrer,
			}
			takerFeeOut := cairnxkernel.CairnxFeesCalcFeeSplit(takerFeeIn)
			makerFeeIn := cairnxkernel.CairnxTypesFeeInput{
				GrossCents:  stepOut.GrossNotionalCents,
				Vip:         makerAcct.Vip,
				IsMaker:     true,
				HasReferrer: makerAcct.HasReferrer,
			}
			makerFeeOut := cairnxkernel.CairnxFeesCalcFeeSplit(makerFeeIn)

			matchSteps = append(matchSteps, WalMatchStep{
				In:             toWalMatchIn(stepIn),
				Out:            toWalMatchOut(stepOut),
				MakerOrderID:   makerOrder.OrderID,
				MakerAccountID: makerOrder.AccountID,
				TakerFeeIn:     toWalFeeIn(takerFeeIn),
				TakerFeeOut:    toWalFeeOut(takerFeeOut),
				MakerFeeIn:     toWalFeeIn(makerFeeIn),
				MakerFeeOut:    toWalFeeOut(makerFeeOut),
			})

			e.applyPositionFillLocked(acct, side, stepOut.FilledQty, stepOut.ExecPriceCents)
			e.applyPositionFillLocked(makerAcct, makerOrder.Side, stepOut.FilledQty, stepOut.ExecPriceCents)
			e.applyFeeSplitLocked(acct, takerFeeOut)
			e.applyFeeSplitLocked(makerAcct, makerFeeOut)

			makerOrder.RemainingQty -= stepOut.FilledQty
			if makerOrder.RemainingQty <= 0 {
				tr := cairnxkernel.CairnxMatchingStepOrderLifecycle(cairnxkernel.CairnxTypesOrderTransitionInput{
					Current:            makerOrder.Status,
					CancelRequested:    false,
					LiquidateRequested: false,
					RemainingQty:       0,
				})
				makerOrder.Status = tr.NextStatus
				makerOrder.RemainingQty = tr.RemainingQty
				e.removeTopOppositeLocked(side)
				e.closedOrders[makerOrder.OrderID] = makerOrder
			} else {
				makerOrder.Status = cairnxkernel.CairnxTypesOrderStatusPartialFill
			}

			e.nextTradeNum++
			e.totalFills++
			e.totalVolumeCents += stepOut.GrossNotionalCents
			fillsCount++
			e.pushTradeLocked(Trade{
				TradeID:            fmt.Sprintf("trd-%d", e.nextTradeNum),
				Seq:                e.walSeq + 1,
				TsMs:               tsMs,
				TakerOrderID:       orderID,
				MakerOrderID:       makerOrder.OrderID,
				TakerAccountID:     acct.ID,
				MakerAccountID:     makerAcct.ID,
				TakerSide:          int32(side),
				ExecPriceCents:     stepOut.ExecPriceCents,
				Qty:                stepOut.FilledQty,
				GrossNotionalCents: stepOut.GrossNotionalCents,
				TakerFeeCents:      takerFeeOut.TotalFeeCents,
				MakerFeeCents:      makerFeeOut.TotalFeeCents,
			})

			// For IOC/Market, kernel clamps rem=0 with Cancelled after a partial step;
			// continue sweeping remaining quantity across deeper crossing levels.
			if tif == cairnxkernel.CairnxTypesTimeInForceIoc || orderType == cairnxkernel.CairnxTypesOrderTypeMarket {
				remaining -= stepOut.FilledQty
				if remaining <= 0 {
					finalStatus = cairnxkernel.CairnxTypesOrderStatusFilled
					break
				}
				nextOpp := e.oppositeBookLocked(side)
				if len(nextOpp) == 0 {
					finalStatus = cairnxkernel.CairnxTypesOrderStatusCancelled
					remaining = 0
					break
				}
				if orderType == cairnxkernel.CairnxTypesOrderTypeLimit {
					crosses := (side == cairnxkernel.CairnxTypesOrderSideBuy && limitPrice >= nextOpp[0].LimitPriceCents) ||
						(side == cairnxkernel.CairnxTypesOrderSideSell && limitPrice <= nextOpp[0].LimitPriceCents)
					if !crosses {
						finalStatus = cairnxkernel.CairnxTypesOrderStatusCancelled
						remaining = 0
						break
					}
				}
				finalStatus = cairnxkernel.CairnxTypesOrderStatusCancelled
				continue
			}

			remaining = stepOut.RemainingQty
			finalStatus = stepOut.Status
			if tif == cairnxkernel.CairnxTypesTimeInForceFok || remaining <= 0 {
				break
			}
			continue
		}

		// No fill on this step.
		matchSteps = append(matchSteps, WalMatchStep{
			In:             toWalMatchIn(stepIn),
			Out:            toWalMatchOut(stepOut),
			MakerOrderID:   makerOrder.OrderID,
			MakerAccountID: makerOrder.AccountID,
		})
		finalStatus = stepOut.Status
		remaining = stepOut.RemainingQty
		break
	}

	if lastCode != cairnxkernel.CairnxTypesRejectCodeOk {
		e.totalRejects++
	}

	e.nextOrderSeq++
	ord := &Order{
		OrderID:         orderID,
		OrderSeq:        e.nextOrderSeq,
		AccountID:       acct.ID,
		Side:            side,
		OrderType:       orderType,
		Tif:             tif,
		OriginalQty:     qty,
		RemainingQty:    remaining,
		LimitPriceCents: limitPrice,
		Leverage:        leverage,
		IsReduceOnly:    isReduceOnly,
		Status:          finalStatus,
		CreatedAtMs:     nowMs,
		ExpiresAtMs:     expiresAtMs,
	}
	if (finalStatus == cairnxkernel.CairnxTypesOrderStatusOpen || finalStatus == cairnxkernel.CairnxTypesOrderStatusPartialFill) && remaining > 0 {
		e.insertRestingOrderLocked(ord)
	} else {
		e.closedOrders[orderID] = ord
	}

	k := WalOrderSubmitKernel{
		RiskIn:      toWalRiskIn(riskIn),
		RiskOut:     toWalRiskOut(riskOut),
		MatchSteps:  matchSteps,
		FinalStatus: int32(finalStatus),
	}
	return payload, k, int(lastCode), fillsCount
}

func (e *Engine) executeCancelOrderLocked(orderID string, accountID string) (WalOrderCancelPayload, WalOrderCancelKernel, error) {
	ord, idx, side := e.findOpenOrderLocked(orderID)
	inOpen := ord != nil
	if !inOpen {
		closed, ok := e.closedOrders[orderID]
		if !ok {
			return WalOrderCancelPayload{}, WalOrderCancelKernel{}, ErrUnknownOrder
		}
		ord = closed
	}
	if accountID == "" {
		accountID = ord.AccountID
	}

	transIn := cairnxkernel.CairnxTypesOrderTransitionInput{
		Current:            ord.Status,
		CancelRequested:    true,
		LiquidateRequested: false,
		RemainingQty:       ord.RemainingQty,
	}
	transOut := cairnxkernel.CairnxMatchingStepOrderLifecycle(transIn)

	if transOut.Code == cairnxkernel.CairnxTypesRejectCodeOk {
		if inOpen {
			e.removeOrderAtLocked(side, idx)
		}
		ord.Status = transOut.NextStatus
		ord.RemainingQty = transOut.RemainingQty
		e.closedOrders[ord.OrderID] = ord
		e.totalCancels++
	}

	payload := WalOrderCancelPayload{OrderID: orderID, AccountID: accountID}
	kernel := WalOrderCancelKernel{
		TransIn: WalOrderTransIn{
			Current:            int32(transIn.Current),
			CancelRequested:    transIn.CancelRequested,
			LiquidateRequested: transIn.LiquidateRequested,
			RemainingQty:       transIn.RemainingQty,
		},
		TransOut: WalOrderTransOut{
			Code:         int32(transOut.Code),
			NextStatus:   int32(transOut.NextStatus),
			RemainingQty: transOut.RemainingQty,
		},
	}
	return payload, kernel, nil
}

func (e *Engine) executeMarketTickLocked(newMark int64, shockBps int32, manualHalt bool) (WalMarketTickPayload, WalMarketTickKernel) {
	if newMark <= 0 {
		newMark = 1
	}
	// Reset reference price when a circuit reset brings shock back to 0 at a new price level.
	if shockBps == 0 && newMark != e.refPriceCents {
		e.refPriceCents = newMark
	}
	e.markPriceCents = newMark
	e.priceShockBps = shockBps
	e.manualHalt = manualHalt
	e.circuitState = cairnxkernel.CairnxRiskEvaluateCircuitBreaker(shockBps, manualHalt)

	payload := WalMarketTickPayload{
		NewMarkPriceCents: e.markPriceCents,
		PriceShockBps:     e.priceShockBps,
		ManualHalt:        e.manualHalt,
	}
	kernel := WalMarketTickKernel{
		PriceShockBps: e.priceShockBps,
		ManualHalt:    e.manualHalt,
		CircuitState:  int32(e.circuitState),
	}
	return payload, kernel
}

func (e *Engine) executeFundingSettleLocked(rateBps int32) (WalFundingSettlePayload, WalFundingSettleKernel) {
	entries := make([]WalFundingEntry, 0)
	for _, id := range e.accountOrder {
		acct := e.accounts[id]
		if acct.PositionQty == 0 {
			continue
		}
		in := cairnxkernel.CairnxTypesFundingInput{
			PositionNotionalCents: e.accountNotionalLocked(acct),
			FundingRateBps:        rateBps,
			IsLong:                acct.PositionQty > 0,
		}
		pay := cairnxkernel.CairnxFeesCalcFundingPayment(in)
		acct.CashCents -= pay
		acct.TotalFunding += pay
		e.clearingPoolCents += pay
		entries = append(entries, WalFundingEntry{
			AccountID: acct.ID,
			In: WalFundingInput{
				PositionNotionalCents: in.PositionNotionalCents,
				FundingRateBps:        in.FundingRateBps,
				IsLong:                in.IsLong,
			},
			PaymentCents: pay,
		})
	}
	e.lastFundBps = rateBps
	return WalFundingSettlePayload{FundingRateBps: rateBps}, WalFundingSettleKernel{Entries: entries}
}

func (e *Engine) cancelAccountOrdersForLiquidationLocked(accountID string) {
	keepBids := make([]*Order, 0, len(e.bids))
	for _, o := range e.bids {
		if o.AccountID == accountID {
			tr := cairnxkernel.CairnxMatchingStepOrderLifecycle(cairnxkernel.CairnxTypesOrderTransitionInput{
				Current: o.Status, LiquidateRequested: true, RemainingQty: o.RemainingQty,
			})
			o.Status = tr.NextStatus
			o.RemainingQty = tr.RemainingQty
			e.closedOrders[o.OrderID] = o
			continue
		}
		keepBids = append(keepBids, o)
	}
	e.bids = keepBids

	keepAsks := make([]*Order, 0, len(e.asks))
	for _, o := range e.asks {
		if o.AccountID == accountID {
			tr := cairnxkernel.CairnxMatchingStepOrderLifecycle(cairnxkernel.CairnxTypesOrderTransitionInput{
				Current: o.Status, LiquidateRequested: true, RemainingQty: o.RemainingQty,
			})
			o.Status = tr.NextStatus
			o.RemainingQty = tr.RemainingQty
			e.closedOrders[o.OrderID] = o
			continue
		}
		keepAsks = append(keepAsks, o)
	}
	e.asks = keepAsks
}

func (e *Engine) executeLiquidationSweepLocked(tsMs int64) (WalLiquidationSweepPayload, WalLiquidationSweepKernel) {
	plans := make([]WalLiquidationEntry, 0)
	for _, id := range e.accountOrder {
		acct := e.accounts[id]
		if acct.PositionQty == 0 {
			continue
		}
		notional := e.accountNotionalLocked(acct)
		eq := e.accountEquityLocked(acct)
		liqIn := cairnxkernel.CairnxTypesLiquidationInput{
			EquityCents:           eq,
			PositionNotionalCents: notional,
			InsuranceFundCents:    e.insuranceFundCents,
			MarkPriceCents:        e.markPriceCents,
		}
		liqOut := cairnxkernel.CairnxLiquidationEvaluateLiquidation(liqIn)
		plans = append(plans, WalLiquidationEntry{
			AccountID: acct.ID,
			In: WalLiquidationInput{
				EquityCents:           liqIn.EquityCents,
				PositionNotionalCents: liqIn.PositionNotionalCents,
				InsuranceFundCents:    liqIn.InsuranceFundCents,
				MarkPriceCents:        liqIn.MarkPriceCents,
			},
			Out: WalLiquidationPlan{
				Stage:               int32(liqOut.Stage),
				MaintMarginCents:    liqOut.MaintMarginCents,
				ClosePct:            liqOut.ClosePct,
				InsuranceDrawCents:  liqOut.InsuranceDrawCents,
				InsuranceAfterCents: liqOut.InsuranceAfterCents,
				AdlRequired:         liqOut.AdlRequired,
			},
		})

		if liqOut.ClosePct <= 0 {
			continue
		}
		absQty := abs64(int64(acct.PositionQty))
		closeQty := int32((absQty * int64(liqOut.ClosePct)) / 100)
		if closeQty <= 0 {
			closeQty = 1
		}
		if int64(closeQty) > absQty {
			closeQty = int32(absQty)
		}

		origSide := cairnxkernel.CairnxTypesOrderSideBuy
		closeSide := cairnxkernel.CairnxTypesOrderSideSell
		if acct.PositionQty < 0 {
			origSide = cairnxkernel.CairnxTypesOrderSideSell
			closeSide = cairnxkernel.CairnxTypesOrderSideBuy
		}
		cpID := "maker_desk"
		if acct.ID == "maker_desk" {
			cpID = "hedger_carol"
		}
		cp := e.accounts[cpID]

		e.applyPositionFillLocked(acct, closeSide, closeQty, e.markPriceCents)
		e.applyPositionFillLocked(cp, origSide, closeQty, e.markPriceCents)

		if liqOut.InsuranceDrawCents > 0 {
			e.insuranceFundCents -= liqOut.InsuranceDrawCents
			acct.CashCents += liqOut.InsuranceDrawCents
		}
		var adlShortfall int64
		if acct.CashCents < 0 {
			adlShortfall = -acct.CashCents
			acct.CashCents = 0
			e.clearingPoolCents -= adlShortfall
		}
		if liqOut.Stage == cairnxkernel.CairnxTypesLiquidationStageFullLiquidation ||
			liqOut.Stage == cairnxkernel.CairnxTypesLiquidationStageInsuranceTakeover {
			e.cancelAccountOrdersForLiquidationLocked(acct.ID)
		}

		e.totalLiquidations++
		e.pushLiqLocked(LiquidationEvent{
			Seq:                e.walSeq + 1,
			TsMs:               tsMs,
			AccountID:          acct.ID,
			CounterpartyID:     cpID,
			Stage:              int32(liqOut.Stage),
			CloseQty:           closeQty,
			MarkPriceCents:     e.markPriceCents,
			InsuranceDrawCents: liqOut.InsuranceDrawCents,
			AdlShortfallCents:  adlShortfall,
			AdlRequired:        liqOut.AdlRequired,
		})
	}
	return WalLiquidationSweepPayload{MarkPriceCents: e.markPriceCents}, WalLiquidationSweepKernel{Plans: plans}
}

// --- WAL replay ---

func (e *Engine) replayRecordLocked(rec WalRecord) error {
	switch rec.Kind {
	case "order_submit":
		var p WalOrderSubmitPayload
		if err := json.Unmarshal(rec.Payload, &p); err != nil {
			return err
		}
		acct, ok := e.accounts[p.AccountID]
		if !ok {
			return fmt.Errorf("%w: %s", ErrUnknownAccount, p.AccountID)
		}
		side, ok := cairnxkernel.CairnxTypesOrderSideFromI32(p.Side)
		if !ok {
			return ErrInvalidEnum
		}
		ot, ok := cairnxkernel.CairnxTypesOrderTypeFromI32(p.OrderType)
		if !ok {
			return ErrInvalidEnum
		}
		tif, ok := cairnxkernel.CairnxTypesTimeInForceFromI32(p.Tif)
		if !ok {
			return ErrInvalidEnum
		}
		e.executeOrderSubmitLocked(p.OrderID, rec.TsMs, acct, side, ot, tif, p.Qty, p.LimitPriceCents, p.Leverage, p.IsReduceOnly, p.NowMs, p.ExpiresAtMs)
		e.nextOrderNum++
	case "order_cancel":
		var p WalOrderCancelPayload
		if err := json.Unmarshal(rec.Payload, &p); err != nil {
			return err
		}
		if _, _, err := e.executeCancelOrderLocked(p.OrderID, p.AccountID); err != nil {
			return err
		}
	case "market_tick":
		var p WalMarketTickPayload
		if err := json.Unmarshal(rec.Payload, &p); err != nil {
			return err
		}
		e.executeMarketTickLocked(p.NewMarkPriceCents, p.PriceShockBps, p.ManualHalt)
	case "funding_settle":
		var p WalFundingSettlePayload
		if err := json.Unmarshal(rec.Payload, &p); err != nil {
			return err
		}
		e.executeFundingSettleLocked(p.FundingRateBps)
	case "liquidation_sweep":
		e.executeLiquidationSweepLocked(rec.TsMs)
	default:
		return fmt.Errorf("unknown wal kind: %s", rec.Kind)
	}
	e.walSeq = rec.Seq
	return nil
}

// --- Public Engine API ---

func (e *Engine) SubmitOrder(req SubmitOrderRequest) (SubmitOrderResponse, error) {
	e.mu.Lock()
	defer e.mu.Unlock()

	acct, ok := e.accounts[req.AccountID]
	if !ok {
		return SubmitOrderResponse{}, ErrUnknownAccount
	}
	side, ok := cairnxkernel.CairnxTypesOrderSideFromI32(req.Side)
	if !ok {
		return SubmitOrderResponse{}, ErrInvalidEnum
	}
	orderType, ok := cairnxkernel.CairnxTypesOrderTypeFromI32(req.OrderType)
	if !ok {
		return SubmitOrderResponse{}, ErrInvalidEnum
	}
	tif, ok := cairnxkernel.CairnxTypesTimeInForceFromI32(req.Tif)
	if !ok {
		return SubmitOrderResponse{}, ErrInvalidEnum
	}

	nowMs := time.Now().UnixMilli()
	if req.NowMs != nil {
		nowMs = *req.NowMs
	}
	expiresAtMs := nowMs + defaultOrderTtlMs
	if req.ExpiresAtMs != nil {
		expiresAtMs = *req.ExpiresAtMs
	} else if req.TtlMs != nil {
		expiresAtMs = nowMs + *req.TtlMs
	}
	leverage := int32(1)
	if req.Leverage != nil {
		leverage = *req.Leverage
	}

	e.nextOrderNum++
	orderID := fmt.Sprintf("ord-%d", e.nextOrderNum)
	tsMs := time.Now().UnixMilli()
	payload, kernel, code, fillsCount := e.executeOrderSubmitLocked(
		orderID, tsMs, acct, side, orderType, tif, req.Qty, req.LimitPriceCents, leverage, req.IsReduceOnly, nowMs, expiresAtMs,
	)

	nextSeq := e.walSeq + 1
	if err := e.wal.Append(nextSeq, tsMs, "order_submit", payload, kernel); err != nil {
		return SubmitOrderResponse{}, err
	}
	e.walSeq = nextSeq
	e.broadcastLocked()

	return SubmitOrderResponse{
		Ok:         code == int(cairnxkernel.CairnxTypesRejectCodeOk),
		OrderID:    orderID,
		Code:       code,
		Status:     int(kernel.FinalStatus),
		Risk:       kernel.RiskOut,
		MatchSteps: kernel.MatchSteps,
		FillsCount: fillsCount,
		StateSeq:   e.walSeq,
	}, nil
}

func (e *Engine) CancelOrder(orderID string, accountID string) (CancelOrderResponse, error) {
	e.mu.Lock()
	defer e.mu.Unlock()

	payload, kernel, err := e.executeCancelOrderLocked(orderID, accountID)
	if err != nil {
		return CancelOrderResponse{}, err
	}
	tsMs := time.Now().UnixMilli()
	nextSeq := e.walSeq + 1
	if err := e.wal.Append(nextSeq, tsMs, "order_cancel", payload, kernel); err != nil {
		return CancelOrderResponse{}, err
	}
	e.walSeq = nextSeq
	e.broadcastLocked()

	return CancelOrderResponse{
		Ok:           kernel.TransOut.Code == int32(cairnxkernel.CairnxTypesRejectCodeOk),
		OrderID:      orderID,
		Code:         int(kernel.TransOut.Code),
		Status:       int(kernel.TransOut.NextStatus),
		RemainingQty: kernel.TransOut.RemainingQty,
		TransOut:     kernel.TransOut,
		StateSeq:     e.walSeq,
	}, nil
}

func (e *Engine) MarketTick(req MarketTickRequest) (StateSnapshot, error) {
	e.mu.Lock()
	defer e.mu.Unlock()

	var shockBps int32
	hasShock := false
	if req.PriceShockBps != nil {
		shockBps = *req.PriceShockBps
		hasShock = true
	} else if req.ShockBps != nil {
		shockBps = *req.ShockBps
		hasShock = true
	}

	var newMark int64
	if req.MarkPriceCents != nil && *req.MarkPriceCents > 0 {
		newMark = *req.MarkPriceCents
		if !hasShock && e.refPriceCents > 0 {
			shockBps = int32((newMark - e.refPriceCents) * 10000 / e.refPriceCents)
		}
	} else {
		newMark = e.refPriceCents * (10000 + int64(shockBps)) / 10000
		if newMark <= 0 {
			newMark = 1
		}
	}

	manualHalt := e.manualHalt
	if req.ManualHalt != nil {
		manualHalt = *req.ManualHalt
	}

	payload, kernel := e.executeMarketTickLocked(newMark, shockBps, manualHalt)
	tsMs := time.Now().UnixMilli()
	nextSeq := e.walSeq + 1
	if err := e.wal.Append(nextSeq, tsMs, "market_tick", payload, kernel); err != nil {
		return StateSnapshot{}, err
	}
	e.walSeq = nextSeq
	snap := e.snapshotLocked()
	e.broadcastSnapLocked(snap)
	return snap, nil
}

func (e *Engine) MarketCircuit(req MarketCircuitRequest) (StateSnapshot, error) {
	e.mu.Lock()
	defer e.mu.Unlock()

	shockBps := e.priceShockBps
	newMark := e.markPriceCents
	if req.ResetShock {
		e.refPriceCents = e.markPriceCents
		shockBps = 0
	}
	payload, kernel := e.executeMarketTickLocked(newMark, shockBps, req.ManualHalt)
	tsMs := time.Now().UnixMilli()
	nextSeq := e.walSeq + 1
	if err := e.wal.Append(nextSeq, tsMs, "market_tick", payload, kernel); err != nil {
		return StateSnapshot{}, err
	}
	e.walSeq = nextSeq
	snap := e.snapshotLocked()
	e.broadcastSnapLocked(snap)
	return snap, nil
}

func (e *Engine) SettleFunding(rateBps int32) (WalFundingSettleKernel, StateSnapshot, error) {
	e.mu.Lock()
	defer e.mu.Unlock()

	payload, kernel := e.executeFundingSettleLocked(rateBps)
	tsMs := time.Now().UnixMilli()
	nextSeq := e.walSeq + 1
	if err := e.wal.Append(nextSeq, tsMs, "funding_settle", payload, kernel); err != nil {
		return WalFundingSettleKernel{}, StateSnapshot{}, err
	}
	e.walSeq = nextSeq
	snap := e.snapshotLocked()
	e.broadcastSnapLocked(snap)
	return kernel, snap, nil
}

func (e *Engine) SweepLiquidations() (WalLiquidationSweepKernel, StateSnapshot, error) {
	e.mu.Lock()
	defer e.mu.Unlock()

	tsMs := time.Now().UnixMilli()
	payload, kernel := e.executeLiquidationSweepLocked(tsMs)
	nextSeq := e.walSeq + 1
	if err := e.wal.Append(nextSeq, tsMs, "liquidation_sweep", payload, kernel); err != nil {
		return WalLiquidationSweepKernel{}, StateSnapshot{}, err
	}
	e.walSeq = nextSeq
	snap := e.snapshotLocked()
	e.broadcastSnapLocked(snap)
	return kernel, snap, nil
}

func (e *Engine) Reconcile() ReconcileReport {
	e.mu.Lock()
	defer e.mu.Unlock()
	return e.reconcileLocked()
}

func (e *Engine) reconcileLocked() ReconcileReport {
	var sumCash, netOI, grossLong, grossShort int64
	for _, id := range e.accountOrder {
		a := e.accounts[id]
		sumCash += a.CashCents
		netOI += int64(a.PositionQty)
		if a.PositionQty > 0 {
			grossLong += int64(a.PositionQty)
		} else if a.PositionQty < 0 {
			grossShort += int64(-a.PositionQty)
		}
	}
	current := sumCash + e.clearingPoolCents + e.protocolTreasuryCents + e.referrerPoolCents + e.insuranceFundCents
	drift := current - e.initialSystemCents
	insSolvent := e.insuranceFundCents >= 0
	return ReconcileReport{
		Ok:                    drift == 0 && netOI == 0 && insSolvent,
		StateSeq:              e.walSeq,
		InitialSystemCents:    e.initialSystemCents,
		AccountsCashCents:     sumCash,
		ClearingPoolCents:     e.clearingPoolCents,
		ProtocolTreasuryCents: e.protocolTreasuryCents,
		ReferrerPoolCents:     e.referrerPoolCents,
		InsuranceFundCents:    e.insuranceFundCents,
		CurrentSystemCents:    current,
		DriftCents:            drift,
		NetOpenInterest:       netOI,
		GrossLongQty:          grossLong,
		GrossShortQty:         grossShort,
		InsuranceSolvent:      insSolvent,
		WalSeq:                e.walSeq,
	}
}

func (e *Engine) Snapshot() StateSnapshot {
	e.mu.Lock()
	defer e.mu.Unlock()
	return e.snapshotLocked()
}

func orderToView(o *Order) OrderView {
	return OrderView{
		OrderID:         o.OrderID,
		OrderSeq:        o.OrderSeq,
		AccountID:       o.AccountID,
		Side:            int32(o.Side),
		OrderType:       int32(o.OrderType),
		Tif:             int32(o.Tif),
		OriginalQty:     o.OriginalQty,
		RemainingQty:    o.RemainingQty,
		LimitPriceCents: o.LimitPriceCents,
		Leverage:        o.Leverage,
		IsReduceOnly:    o.IsReduceOnly,
		Status:          int32(o.Status),
		CreatedAtMs:     o.CreatedAtMs,
		ExpiresAtMs:     o.ExpiresAtMs,
	}
}

func (e *Engine) snapshotLocked() StateSnapshot {
	accounts := make([]AccountView, 0, len(e.accountOrder))
	for _, id := range e.accountOrder {
		a := e.accounts[id]
		upnl := e.unrealizedPnlLocked(a)
		eq := a.CashCents + upnl
		notional := e.accountNotionalLocked(a)
		used := e.accountUsedMarginLocked(a)
		free := eq - used
		liqPlan := cairnxkernel.CairnxLiquidationEvaluateLiquidation(cairnxkernel.CairnxTypesLiquidationInput{
			EquityCents:           eq,
			PositionNotionalCents: notional,
			InsuranceFundCents:    e.insuranceFundCents,
			MarkPriceCents:        e.markPriceCents,
		})
		accounts = append(accounts, AccountView{
			ID:                 a.ID,
			Name:               a.Name,
			Vip:                int32(a.Vip),
			HasReferrer:        a.HasReferrer,
			CashCents:          a.CashCents,
			PositionQty:        a.PositionQty,
			EntryPriceCents:    a.EntryPriceCents,
			UnrealizedPnlCents: upnl,
			EquityCents:        eq,
			NotionalCents:      notional,
			UsedMarginCents:    used,
			FreeMarginCents:    free,
			MaintMarginCents:   liqPlan.MaintMarginCents,
			LiquidationStage:   int32(liqPlan.Stage),
			RealizedPnlCents:   a.RealizedPnl,
			TotalFeesPaidCents: a.TotalFeesPaid,
			TotalFundingCents:  a.TotalFunding,
			MakerFeeBps:        cairnxkernel.CairnxFeesFeeRateBps(a.Vip, true),
			TakerFeeBps:        cairnxkernel.CairnxFeesFeeRateBps(a.Vip, false),
		})
	}

	bids := make([]OrderView, len(e.bids))
	for i, o := range e.bids {
		bids[i] = orderToView(o)
	}
	asks := make([]OrderView, len(e.asks))
	for i, o := range e.asks {
		asks[i] = orderToView(o)
	}

	var bestBid, bestAsk, spread int64
	if len(e.bids) > 0 {
		bestBid = e.bids[0].LimitPriceCents
	}
	if len(e.asks) > 0 {
		bestAsk = e.asks[0].LimitPriceCents
	}
	if bestBid > 0 && bestAsk > 0 {
		spread = bestAsk - bestBid
	}

	trades := make([]Trade, len(e.recentTrades))
	copy(trades, e.recentTrades)
	liqs := make([]LiquidationEvent, len(e.recentLiqs))
	copy(liqs, e.recentLiqs)

	return StateSnapshot{
		StateSeq: e.walSeq,
		TsMs:     time.Now().UnixMilli(),
		Market: MarketView{
			Symbol:         "BTC-PERP",
			ContractSize:   "0.01 BTC",
			RefPriceCents:  e.refPriceCents,
			MarkPriceCents: e.markPriceCents,
			BestBidCents:   bestBid,
			BestAskCents:   bestAsk,
			SpreadCents:    spread,
			PriceShockBps:  e.priceShockBps,
			ManualHalt:     e.manualHalt,
			CircuitState:   int32(e.circuitState),
			LastFundingBps: e.lastFundBps,
		},
		Pools: PoolsView{
			ClearingPoolCents:     e.clearingPoolCents,
			ProtocolTreasuryCents: e.protocolTreasuryCents,
			ReferrerPoolCents:     e.referrerPoolCents,
			InsuranceFundCents:    e.insuranceFundCents,
		},
		Accounts:           accounts,
		Book:               BookView{Bids: bids, Asks: asks},
		RecentTrades:       trades,
		RecentLiquidations: liqs,
		Stats: StatsView{
			TotalOrders:       e.totalOrders,
			TotalFills:        e.totalFills,
			TotalRejects:      e.totalRejects,
			TotalCancels:      e.totalCancels,
			TotalLiquidations: e.totalLiquidations,
			TotalVolumeCents:  e.totalVolumeCents,
			WalSeq:            e.walSeq,
		},
		Reconcile: e.reconcileLocked(),
	}
}

// --- SSE Broadcast Hub ---

func (e *Engine) Subscribe() chan StateSnapshot {
	e.mu.Lock()
	defer e.mu.Unlock()
	ch := make(chan StateSnapshot, 16)
	e.subs[ch] = struct{}{}
	ch <- e.snapshotLocked()
	return ch
}

func (e *Engine) Unsubscribe(ch chan StateSnapshot) {
	e.mu.Lock()
	defer e.mu.Unlock()
	if _, ok := e.subs[ch]; ok {
		delete(e.subs, ch)
		close(ch)
	}
}

func (e *Engine) broadcastLocked() {
	if len(e.subs) == 0 {
		return
	}
	e.broadcastSnapLocked(e.snapshotLocked())
}

func (e *Engine) broadcastSnapLocked(snap StateSnapshot) {
	for ch := range e.subs {
		select {
		case ch <- snap:
		default:
			// Drop oldest frame for slow client so matching never blocks.
			select {
			case <-ch:
			default:
			}
			select {
			case ch <- snap:
			default:
			}
		}
	}
}
