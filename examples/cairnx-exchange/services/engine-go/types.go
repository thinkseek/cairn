package main

import (
	"cairnxkernel"
	"encoding/json"
)

// Domain state structs.

type Account struct {
	ID              string
	Name            string
	Vip             cairnxkernel.CairnxTypesVipTier
	HasReferrer     bool
	CashCents       int64
	PositionQty     int32
	EntryPriceCents int64
	RealizedPnl     int64
	TotalFeesPaid   int64
	TotalFunding    int64
}

type Order struct {
	OrderID         string
	OrderSeq        uint64
	AccountID       string
	Side            cairnxkernel.CairnxTypesOrderSide
	OrderType       cairnxkernel.CairnxTypesOrderType
	Tif             cairnxkernel.CairnxTypesTimeInForce
	OriginalQty     int32
	RemainingQty    int32
	LimitPriceCents int64
	Leverage        int32
	IsReduceOnly    bool
	Status          cairnxkernel.CairnxTypesOrderStatus
	CreatedAtMs     int64
	ExpiresAtMs     int64
}

type Trade struct {
	TradeID            string `json:"trade_id"`
	Seq                uint64 `json:"seq"`
	TsMs               int64  `json:"ts_ms"`
	TakerOrderID       string `json:"taker_order_id"`
	MakerOrderID       string `json:"maker_order_id"`
	TakerAccountID     string `json:"taker_account_id"`
	MakerAccountID     string `json:"maker_account_id"`
	TakerSide          int32  `json:"taker_side"`
	ExecPriceCents     int64  `json:"exec_price_cents"`
	Qty                int32  `json:"qty"`
	GrossNotionalCents int64  `json:"gross_notional_cents"`
	TakerFeeCents      int64  `json:"taker_fee_cents"`
	MakerFeeCents      int64  `json:"maker_fee_cents"`
}

type LiquidationEvent struct {
	Seq                uint64 `json:"seq"`
	TsMs               int64  `json:"ts_ms"`
	AccountID          string `json:"account_id"`
	CounterpartyID     string `json:"counterparty_id"`
	Stage              int32  `json:"stage"`
	CloseQty           int32  `json:"close_qty"`
	MarkPriceCents     int64  `json:"mark_price_cents"`
	InsuranceDrawCents int64  `json:"insurance_draw_cents"`
	AdlShortfallCents  int64  `json:"adl_shortfall_cents"`
	AdlRequired        bool   `json:"adl_required"`
}

// API view structs.

type AccountView struct {
	ID                 string `json:"id"`
	Name               string `json:"name"`
	Vip                int32  `json:"vip"`
	HasReferrer        bool   `json:"has_referrer"`
	CashCents          int64  `json:"cash_cents"`
	PositionQty        int32  `json:"position_qty"`
	EntryPriceCents    int64  `json:"entry_price_cents"`
	UnrealizedPnlCents int64  `json:"unrealized_pnl_cents"`
	EquityCents        int64  `json:"equity_cents"`
	NotionalCents      int64  `json:"notional_cents"`
	UsedMarginCents    int64  `json:"used_margin_cents"`
	FreeMarginCents    int64  `json:"free_margin_cents"`
	MaintMarginCents   int64  `json:"maint_margin_cents"`
	LiquidationStage   int32  `json:"liquidation_stage"`
	RealizedPnlCents   int64  `json:"realized_pnl_cents"`
	TotalFeesPaidCents int64  `json:"total_fees_paid_cents"`
	TotalFundingCents  int64  `json:"total_funding_cents"`
	MakerFeeBps        int32  `json:"maker_fee_bps"`
	TakerFeeBps        int32  `json:"taker_fee_bps"`
}

type OrderView struct {
	OrderID         string `json:"order_id"`
	OrderSeq        uint64 `json:"order_seq"`
	AccountID       string `json:"account_id"`
	Side            int32  `json:"side"`
	OrderType       int32  `json:"order_type"`
	Tif             int32  `json:"tif"`
	OriginalQty     int32  `json:"original_qty"`
	RemainingQty    int32  `json:"remaining_qty"`
	LimitPriceCents int64  `json:"limit_price_cents"`
	Leverage        int32  `json:"leverage"`
	IsReduceOnly    bool   `json:"is_reduce_only"`
	Status          int32  `json:"status"`
	CreatedAtMs     int64  `json:"created_at_ms"`
	ExpiresAtMs     int64  `json:"expires_at_ms"`
}

type BookView struct {
	Bids []OrderView `json:"bids"`
	Asks []OrderView `json:"asks"`
}

type PoolsView struct {
	ClearingPoolCents     int64 `json:"clearing_pool_cents"`
	ProtocolTreasuryCents int64 `json:"protocol_treasury_cents"`
	ReferrerPoolCents     int64 `json:"referrer_pool_cents"`
	InsuranceFundCents    int64 `json:"insurance_fund_cents"`
}

type MarketView struct {
	Symbol         string `json:"symbol"`
	ContractSize   string `json:"contract_size"`
	RefPriceCents  int64  `json:"ref_price_cents"`
	MarkPriceCents int64  `json:"mark_price_cents"`
	BestBidCents   int64  `json:"best_bid_cents"`
	BestAskCents   int64  `json:"best_ask_cents"`
	SpreadCents    int64  `json:"spread_cents"`
	PriceShockBps  int32  `json:"price_shock_bps"`
	ManualHalt     bool   `json:"manual_halt"`
	CircuitState   int32  `json:"circuit_state"`
	LastFundingBps int32  `json:"last_funding_bps"`
}

type StatsView struct {
	TotalOrders       uint64 `json:"total_orders"`
	TotalFills        uint64 `json:"total_fills"`
	TotalRejects      uint64 `json:"total_rejects"`
	TotalCancels      uint64 `json:"total_cancels"`
	TotalLiquidations uint64 `json:"total_liquidations"`
	TotalVolumeCents  int64  `json:"total_volume_cents"`
	WalSeq            uint64 `json:"wal_seq"`
}

type ReconcileReport struct {
	Ok                    bool   `json:"ok"`
	StateSeq              uint64 `json:"state_seq"`
	InitialSystemCents    int64  `json:"initial_system_cents"`
	AccountsCashCents     int64  `json:"accounts_cash_cents"`
	ClearingPoolCents     int64  `json:"clearing_pool_cents"`
	ProtocolTreasuryCents int64  `json:"protocol_treasury_cents"`
	ReferrerPoolCents     int64  `json:"referrer_pool_cents"`
	InsuranceFundCents    int64  `json:"insurance_fund_cents"`
	CurrentSystemCents    int64  `json:"current_system_cents"`
	DriftCents            int64  `json:"drift_cents"`
	NetOpenInterest       int64  `json:"net_open_interest"`
	GrossLongQty          int64  `json:"gross_long_qty"`
	GrossShortQty         int64  `json:"gross_short_qty"`
	InsuranceSolvent      bool   `json:"insurance_solvent"`
	WalSeq                uint64 `json:"wal_seq"`
}

type StateSnapshot struct {
	StateSeq           uint64             `json:"state_seq"`
	TsMs               int64              `json:"ts_ms"`
	Market             MarketView         `json:"market"`
	Pools              PoolsView          `json:"pools"`
	Accounts           []AccountView      `json:"accounts"`
	Book               BookView           `json:"book"`
	RecentTrades       []Trade            `json:"recent_trades"`
	RecentLiquidations []LiquidationEvent `json:"recent_liquidations"`
	Stats              StatsView          `json:"stats"`
	Reconcile          ReconcileReport    `json:"reconcile"`
}

// HTTP Request & Response structs.

type SubmitOrderRequest struct {
	AccountID       string `json:"account_id"`
	Side            int32  `json:"side"`
	OrderType       int32  `json:"order_type"`
	Tif             int32  `json:"tif"`
	Qty             int32  `json:"qty"`
	LimitPriceCents int64  `json:"limit_price_cents"`
	Leverage        *int32 `json:"leverage"`
	IsReduceOnly    bool   `json:"is_reduce_only"`
	TtlMs           *int64 `json:"ttl_ms"`
	NowMs           *int64 `json:"now_ms"`
	ExpiresAtMs     *int64 `json:"expires_at_ms"`
}

type SubmitOrderResponse struct {
	Ok         bool              `json:"ok"`
	OrderID    string            `json:"order_id"`
	Code       int               `json:"code"`
	Status     int               `json:"status"`
	Risk       WalRiskAssessment `json:"risk"`
	MatchSteps []WalMatchStep    `json:"match_steps"`
	FillsCount int               `json:"fills_count"`
	StateSeq   uint64            `json:"state_seq"`
}

type CancelOrderRequest struct {
	AccountID string `json:"account_id"`
}

type CancelOrderResponse struct {
	Ok           bool             `json:"ok"`
	OrderID      string           `json:"order_id"`
	Code         int              `json:"code"`
	Status       int              `json:"status"`
	RemainingQty int32            `json:"remaining_qty"`
	TransOut     WalOrderTransOut `json:"trans_out"`
	StateSeq     uint64           `json:"state_seq"`
}

type MarketTickRequest struct {
	MarkPriceCents *int64 `json:"mark_price_cents"`
	PriceShockBps  *int32 `json:"price_shock_bps"`
	ShockBps       *int32 `json:"shock_bps"`
	ManualHalt     *bool  `json:"manual_halt"`
}

type MarketCircuitRequest struct {
	ManualHalt bool `json:"manual_halt"`
	ResetShock bool `json:"reset_shock"`
}

type FundingSettleRequest struct {
	FundingRateBps int32 `json:"funding_rate_bps"`
}

// WAL exact snake_case schema matching Cairn kernel structs 1-to-1.

type WalRecord struct {
	Seq     uint64          `json:"seq"`
	TsMs    int64           `json:"ts_ms"`
	Kind    string          `json:"kind"`
	Payload json.RawMessage `json:"payload"`
	Kernel  json.RawMessage `json:"kernel"`
}

type WalFeeInput struct {
	GrossCents  int64 `json:"gross_cents"`
	Vip         int32 `json:"vip"`
	IsMaker     bool  `json:"is_maker"`
	HasReferrer bool  `json:"has_referrer"`
}

type WalFeeSplit struct {
	Code             int32 `json:"code"`
	TotalFeeCents    int64 `json:"total_fee_cents"`
	ProtocolFeeCents int64 `json:"protocol_fee_cents"`
	ReferrerFeeCents int64 `json:"referrer_fee_cents"`
	NetCents         int64 `json:"net_cents"`
}

type WalFundingInput struct {
	PositionNotionalCents int64 `json:"position_notional_cents"`
	FundingRateBps        int32 `json:"funding_rate_bps"`
	IsLong                bool  `json:"is_long"`
}

type WalRiskCheckInput struct {
	NowMs              int64 `json:"now_ms"`
	ExpiresAtMs        int64 `json:"expires_at_ms"`
	EquityCents        int64 `json:"equity_cents"`
	UsedMarginCents    int64 `json:"used_margin_cents"`
	OrderNotionalCents int64 `json:"order_notional_cents"`
	RequestedLeverage  int32 `json:"requested_leverage"`
	Vip                int32 `json:"vip"`
	IsMaker            bool  `json:"is_maker"`
	Circuit            int32 `json:"circuit"`
	IsReduceOnly       bool  `json:"is_reduce_only"`
}

type WalRiskAssessment struct {
	Code                 int32 `json:"code"`
	InitMarginCents      int64 `json:"init_margin_cents"`
	MaintMarginCents     int64 `json:"maint_margin_cents"`
	EstFeeCents          int64 `json:"est_fee_cents"`
	FreeMarginAfterCents int64 `json:"free_margin_after_cents"`
}

type WalMatchStepInput struct {
	Side              int32 `json:"side"`
	OrderType         int32 `json:"order_type"`
	Tif               int32 `json:"tif"`
	OrderQty          int32 `json:"order_qty"`
	AvailableQty      int32 `json:"available_qty"`
	LimitPriceCents   int64 `json:"limit_price_cents"`
	BestOppositeCents int64 `json:"best_opposite_cents"`
	SameOwner         bool  `json:"same_owner"`
	Vip               int32 `json:"vip"`
	HasReferrer       bool  `json:"has_referrer"`
	Circuit           int32 `json:"circuit"`
}

type WalMatchStepOut struct {
	Code               int32 `json:"code"`
	Status             int32 `json:"status"`
	FilledQty          int32 `json:"filled_qty"`
	RemainingQty       int32 `json:"remaining_qty"`
	ExecPriceCents     int64 `json:"exec_price_cents"`
	GrossNotionalCents int64 `json:"gross_notional_cents"`
	FeeCents           int64 `json:"fee_cents"`
}

type WalMatchStep struct {
	In             WalMatchStepInput `json:"in"`
	Out            WalMatchStepOut   `json:"out"`
	MakerOrderID   string            `json:"maker_order_id"`
	MakerAccountID string            `json:"maker_account_id"`
	TakerFeeIn     *WalFeeInput      `json:"taker_fee_in"`
	TakerFeeOut    *WalFeeSplit      `json:"taker_fee_out"`
	MakerFeeIn     *WalFeeInput      `json:"maker_fee_in"`
	MakerFeeOut    *WalFeeSplit      `json:"maker_fee_out"`
}

type WalOrderSubmitPayload struct {
	OrderID         string `json:"order_id"`
	AccountID       string `json:"account_id"`
	Side            int32  `json:"side"`
	OrderType       int32  `json:"order_type"`
	Tif             int32  `json:"tif"`
	Qty             int32  `json:"qty"`
	LimitPriceCents int64  `json:"limit_price_cents"`
	Leverage        int32  `json:"leverage"`
	IsReduceOnly    bool   `json:"is_reduce_only"`
	NowMs           int64  `json:"now_ms"`
	ExpiresAtMs     int64  `json:"expires_at_ms"`
}

type WalOrderSubmitKernel struct {
	RiskIn      WalRiskCheckInput `json:"risk_in"`
	RiskOut     WalRiskAssessment `json:"risk_out"`
	MatchSteps  []WalMatchStep    `json:"match_steps"`
	FinalStatus int32             `json:"final_status"`
}

type WalOrderTransIn struct {
	Current            int32 `json:"current"`
	CancelRequested    bool  `json:"cancel_requested"`
	LiquidateRequested bool  `json:"liquidate_requested"`
	RemainingQty       int32 `json:"remaining_qty"`
}

type WalOrderTransOut struct {
	Code         int32 `json:"code"`
	NextStatus   int32 `json:"next_status"`
	RemainingQty int32 `json:"remaining_qty"`
}

type WalOrderCancelPayload struct {
	OrderID   string `json:"order_id"`
	AccountID string `json:"account_id"`
}

type WalOrderCancelKernel struct {
	TransIn  WalOrderTransIn  `json:"trans_in"`
	TransOut WalOrderTransOut `json:"trans_out"`
}

type WalMarketTickPayload struct {
	NewMarkPriceCents int64 `json:"new_mark_price_cents"`
	PriceShockBps     int32 `json:"price_shock_bps"`
	ManualHalt        bool  `json:"manual_halt"`
}

type WalMarketTickKernel struct {
	PriceShockBps int32 `json:"price_shock_bps"`
	ManualHalt    bool  `json:"manual_halt"`
	CircuitState  int32 `json:"circuit_state"`
}

type WalFundingEntry struct {
	AccountID    string          `json:"account_id"`
	In           WalFundingInput `json:"in"`
	PaymentCents int64           `json:"payment_cents"`
}

type WalFundingSettlePayload struct {
	FundingRateBps int32 `json:"funding_rate_bps"`
}

type WalFundingSettleKernel struct {
	Entries []WalFundingEntry `json:"entries"`
}

type WalLiquidationInput struct {
	EquityCents           int64 `json:"equity_cents"`
	PositionNotionalCents int64 `json:"position_notional_cents"`
	InsuranceFundCents    int64 `json:"insurance_fund_cents"`
	MarkPriceCents        int64 `json:"mark_price_cents"`
}

type WalLiquidationPlan struct {
	Stage               int32 `json:"stage"`
	MaintMarginCents    int64 `json:"maint_margin_cents"`
	ClosePct            int32 `json:"close_pct"`
	InsuranceDrawCents  int64 `json:"insurance_draw_cents"`
	InsuranceAfterCents int64 `json:"insurance_after_cents"`
	AdlRequired         bool  `json:"adl_required"`
}

type WalLiquidationEntry struct {
	AccountID string              `json:"account_id"`
	In        WalLiquidationInput `json:"in"`
	Out       WalLiquidationPlan  `json:"out"`
}

type WalLiquidationSweepPayload struct {
	MarkPriceCents int64 `json:"mark_price_cents"`
}

type WalLiquidationSweepKernel struct {
	Plans []WalLiquidationEntry `json:"plans"`
}

// Kernel <-> WAL conversion helpers.

func toWalRiskIn(r cairnxkernel.CairnxTypesRiskCheckInput) WalRiskCheckInput {
	return WalRiskCheckInput{
		NowMs:              r.NowMs,
		ExpiresAtMs:        r.ExpiresAtMs,
		EquityCents:        r.EquityCents,
		UsedMarginCents:    r.UsedMarginCents,
		OrderNotionalCents: r.OrderNotionalCents,
		RequestedLeverage:  r.RequestedLeverage,
		Vip:                int32(r.Vip),
		IsMaker:            r.IsMaker,
		Circuit:            int32(r.Circuit),
		IsReduceOnly:       r.IsReduceOnly,
	}
}

func toWalRiskOut(r cairnxkernel.CairnxTypesRiskAssessment) WalRiskAssessment {
	return WalRiskAssessment{
		Code:                 int32(r.Code),
		InitMarginCents:      r.InitMarginCents,
		MaintMarginCents:     r.MaintMarginCents,
		EstFeeCents:          r.EstFeeCents,
		FreeMarginAfterCents: r.FreeMarginAfterCents,
	}
}

func toWalMatchIn(r cairnxkernel.CairnxTypesMatchStepInput) WalMatchStepInput {
	return WalMatchStepInput{
		Side:              int32(r.Side),
		OrderType:         int32(r.OrderType),
		Tif:               int32(r.Tif),
		OrderQty:          r.OrderQty,
		AvailableQty:      r.AvailableQty,
		LimitPriceCents:   r.LimitPriceCents,
		BestOppositeCents: r.BestOppositeCents,
		SameOwner:         r.SameOwner,
		Vip:               int32(r.Vip),
		HasReferrer:       r.HasReferrer,
		Circuit:           int32(r.Circuit),
	}
}

func toWalMatchOut(r cairnxkernel.CairnxTypesMatchStepOut) WalMatchStepOut {
	return WalMatchStepOut{
		Code:               int32(r.Code),
		Status:             int32(r.Status),
		FilledQty:          r.FilledQty,
		RemainingQty:       r.RemainingQty,
		ExecPriceCents:     r.ExecPriceCents,
		GrossNotionalCents: r.GrossNotionalCents,
		FeeCents:           r.FeeCents,
	}
}

func toWalFeeIn(r cairnxkernel.CairnxTypesFeeInput) *WalFeeInput {
	return &WalFeeInput{
		GrossCents:  r.GrossCents,
		Vip:         int32(r.Vip),
		IsMaker:     r.IsMaker,
		HasReferrer: r.HasReferrer,
	}
}

func toWalFeeOut(r cairnxkernel.CairnxTypesFeeSplit) *WalFeeSplit {
	return &WalFeeSplit{
		Code:             int32(r.Code),
		TotalFeeCents:    r.TotalFeeCents,
		ProtocolFeeCents: r.ProtocolFeeCents,
		ReferrerFeeCents: r.ReferrerFeeCents,
		NetCents:         r.NetCents,
	}
}
