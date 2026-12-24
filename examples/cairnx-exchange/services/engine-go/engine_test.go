package main

import (
	"bytes"
	"cairnxkernel"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"path/filepath"
	"reflect"
	"testing"
)

func i32p(v int32) *int32 { return &v }
func i64p(v int64) *int64 { return &v }

func newTestEngine(t *testing.T) (*Engine, string) {
	t.Helper()
	walPath := filepath.Join(t.TempDir(), "cairnx.wal.jsonl")
	eng, err := NewEngine(walPath, "../../cairn-out")
	if err != nil {
		t.Fatalf("NewEngine: %v", err)
	}
	t.Cleanup(func() { _ = eng.Close() })
	return eng, walPath
}

func assertConserved(t *testing.T, eng *Engine) {
	t.Helper()
	rec := eng.Reconcile()
	if !rec.Ok || rec.DriftCents != 0 || rec.NetOpenInterest != 0 || !rec.InsuranceSolvent {
		t.Fatalf("conservation violated: %+v", rec)
	}
}

func TestMatchingAndRiskGuards(t *testing.T) {
	eng, _ := newTestEngine(t)

	// 1. GTC crossing buy sweeps two ask levels (25 @ 68050 + 15 @ 68100).
	res, err := eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "retail_alice",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForceGtc),
		Qty:             40,
		LimitPriceCents: 68150,
		Leverage:        i32p(5),
		NowMs:           i64p(1000),
		ExpiresAtMs:     i64p(60000),
	})
	if err != nil {
		t.Fatalf("GTC buy: %v", err)
	}
	if !res.Ok || res.Status != int(cairnxkernel.CairnxTypesOrderStatusFilled) || res.FillsCount != 2 {
		t.Fatalf("unexpected GTC result: %+v", res)
	}
	assertConserved(t, eng)

	// 2. PostOnly crossing ask (owned by alpha_fund) is rejected with PostOnlyCross.
	res, err = eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "retail_alice",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForcePostOnly),
		Qty:             5,
		LimitPriceCents: 68200,
		Leverage:        i32p(2),
		NowMs:           i64p(2000),
		ExpiresAtMs:     i64p(60000),
	})
	if err != nil {
		t.Fatalf("PostOnly cross: %v", err)
	}
	if res.Ok || res.Code != int(cairnxkernel.CairnxTypesRejectCodePostOnlyCross) {
		t.Fatalf("expected PostOnlyCross, got %+v", res)
	}

	// 3. PostOnly non-crossing rests open on book.
	res, err = eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "retail_alice",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForcePostOnly),
		Qty:             5,
		LimitPriceCents: 67980,
		Leverage:        i32p(2),
		NowMs:           i64p(2100),
		ExpiresAtMs:     i64p(60000),
	})
	if err != nil {
		t.Fatalf("PostOnly rest: %v", err)
	}
	if !res.Ok || res.Status != int(cairnxkernel.CairnxTypesOrderStatusOpen) {
		t.Fatalf("expected Open, got %+v", res)
	}
	restOrderID := res.OrderID

	// 4. IOC partial fill against remaining 25 @ 68100 (asks: 25 @ 68100, 55 @ 68200) -> Cancelled remainder.
	res, err = eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "hedger_carol",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForceIoc),
		Qty:             40,
		LimitPriceCents: 68100,
		Leverage:        i32p(2),
		NowMs:           i64p(2200),
		ExpiresAtMs:     i64p(60000),
	})
	if err != nil {
		t.Fatalf("IOC buy: %v", err)
	}
	if !res.Ok || res.FillsCount != 1 || res.Status != int(cairnxkernel.CairnxTypesOrderStatusCancelled) {
		t.Fatalf("expected IOC 1 fill + Cancelled, got %+v", res)
	}

	// 5. FOK unfilled (top ask 55 @ 68200 < 80) -> FokUnfilled.
	res, err = eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "hedger_carol",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForceFok),
		Qty:             80,
		LimitPriceCents: 68500,
		Leverage:        i32p(2),
		NowMs:           i64p(2300),
		ExpiresAtMs:     i64p(60000),
	})
	if err != nil {
		t.Fatalf("FOK unfilled: %v", err)
	}
	if res.Ok || res.Code != int(cairnxkernel.CairnxTypesRejectCodeFokUnfilled) {
		t.Fatalf("expected FokUnfilled, got %+v", res)
	}

	// 6. FOK filled (top ask 55 @ 68200 >= 20).
	res, err = eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "hedger_carol",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForceFok),
		Qty:             20,
		LimitPriceCents: 68200,
		Leverage:        i32p(2),
		NowMs:           i64p(2400),
		ExpiresAtMs:     i64p(60000),
	})
	if err != nil {
		t.Fatalf("FOK filled: %v", err)
	}
	if !res.Ok || res.Status != int(cairnxkernel.CairnxTypesOrderStatusFilled) {
		t.Fatalf("expected FOK Filled, got %+v", res)
	}

	// 7. Self-trade prevention: retail_alice sells into her own resting bid @ 67980.
	res, err = eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "retail_alice",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideSell),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForceGtc),
		Qty:             1,
		LimitPriceCents: 67980,
		Leverage:        i32p(2),
		NowMs:           i64p(2500),
		ExpiresAtMs:     i64p(60000),
	})
	if err != nil {
		t.Fatalf("STP sell: %v", err)
	}
	if res.Ok || res.Code != int(cairnxkernel.CairnxTypesRejectCodeSelfTrade) {
		t.Fatalf("expected SelfTrade, got %+v", res)
	}

	// 8. Expired TTL quote rejected.
	res, err = eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "retail_alice",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForceGtc),
		Qty:             1,
		LimitPriceCents: 67500,
		Leverage:        i32p(2),
		NowMs:           i64p(5000),
		ExpiresAtMs:     i64p(5000),
	})
	if err != nil {
		t.Fatalf("expired quote: %v", err)
	}
	if res.Ok || res.Code != int(cairnxkernel.CairnxTypesRejectCodeQuoteExpired) {
		t.Fatalf("expected QuoteExpired, got %+v", res)
	}

	// 9. Leverage exceeded rejected.
	res, err = eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "retail_alice",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForceGtc),
		Qty:             10,
		LimitPriceCents: 67500,
		Leverage:        i32p(25),
		NowMs:           i64p(5100),
		ExpiresAtMs:     i64p(60000),
	})
	if err != nil {
		t.Fatalf("leverage exceeded: %v", err)
	}
	if res.Ok || res.Code != int(cairnxkernel.CairnxTypesRejectCodeLeverageExceeded) {
		t.Fatalf("expected LeverageExceeded, got %+v", res)
	}

	// 10. Insufficient margin rejected.
	res, err = eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "retail_alice",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForceGtc),
		Qty:             500,
		LimitPriceCents: 67500,
		Leverage:        i32p(5),
		NowMs:           i64p(5200),
		ExpiresAtMs:     i64p(60000),
	})
	if err != nil {
		t.Fatalf("insufficient margin: %v", err)
	}
	if res.Ok || res.Code != int(cairnxkernel.CairnxTypesRejectCodeInsufficientMargin) {
		t.Fatalf("expected InsufficientMargin, got %+v", res)
	}

	// 11. Cancel + double-cancel absorbing state.
	c1, err := eng.CancelOrder(restOrderID, "retail_alice")
	if err != nil {
		t.Fatalf("cancel 1: %v", err)
	}
	if !c1.Ok || c1.Status != int(cairnxkernel.CairnxTypesOrderStatusCancelled) {
		t.Fatalf("expected Cancelled, got %+v", c1)
	}
	c2, err := eng.CancelOrder(restOrderID, "retail_alice")
	if err != nil {
		t.Fatalf("cancel 2: %v", err)
	}
	if c2.Ok || c2.Code != int(cairnxkernel.CairnxTypesRejectCodeInvalidTransition) {
		t.Fatalf("expected InvalidTransition on double-cancel, got %+v", c2)
	}
	assertConserved(t, eng)
}

func TestCrashLiquidationFundingAndWALReplay(t *testing.T) {
	eng, walPath := newTestEngine(t)

	// Place a trade before crash so fees and positions are active.
	_, err := eng.SubmitOrder(SubmitOrderRequest{
		AccountID:       "retail_alice",
		Side:            int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:       int32(cairnxkernel.CairnxTypesOrderTypeLimit),
		Tif:             int32(cairnxkernel.CairnxTypesTimeInForceGtc),
		Qty:             10,
		LimitPriceCents: 68100,
		Leverage:        i32p(5),
		NowMs:           i64p(10000),
		ExpiresAtMs:     i64p(70000),
	})
	if err != nil {
		t.Fatalf("pre-crash order: %v", err)
	}

	// -12% flash crash triggers HardHalt.
	snap, err := eng.MarketTick(MarketTickRequest{ShockBps: i32p(-1200)})
	if err != nil {
		t.Fatalf("market tick crash: %v", err)
	}
	if snap.Market.CircuitState != int32(cairnxkernel.CairnxTypesCircuitStateHardHalt) {
		t.Fatalf("expected HardHalt, got %d", snap.Market.CircuitState)
	}
	if snap.Market.MarkPriceCents != 59840 {
		t.Fatalf("expected mark 59840, got %d", snap.Market.MarkPriceCents)
	}

	// Order during HardHalt must be rejected.
	halted, err := eng.SubmitOrder(SubmitOrderRequest{
		AccountID:   "alpha_fund",
		Side:        int32(cairnxkernel.CairnxTypesOrderSideBuy),
		OrderType:   int32(cairnxkernel.CairnxTypesOrderTypeMarket),
		Tif:         int32(cairnxkernel.CairnxTypesTimeInForceIoc),
		Qty:         1,
		Leverage:    i32p(1),
		NowMs:       i64p(11000),
		ExpiresAtMs: i64p(70000),
	})
	if err != nil {
		t.Fatalf("order during halt: %v", err)
	}
	if halted.Ok || halted.Code != int(cairnxkernel.CairnxTypesRejectCodeCircuitHalted) {
		t.Fatalf("expected CircuitHalted, got %+v", halted)
	}

	// Liquidation sweep must deleverage whale_bob.
	liqK, _, err := eng.SweepLiquidations()
	if err != nil {
		t.Fatalf("sweep liquidations: %v", err)
	}
	var bobPlan *WalLiquidationEntry
	for i := range liqK.Plans {
		if liqK.Plans[i].AccountID == "whale_bob" {
			bobPlan = &liqK.Plans[i]
		}
	}
	if bobPlan == nil || bobPlan.Out.ClosePct <= 0 {
		t.Fatalf("expected whale_bob liquidation, got %+v", bobPlan)
	}
	assertConserved(t, eng)

	// Funding settlement preserves penny conservation.
	fundK, _, err := eng.SettleFunding(15)
	if err != nil {
		t.Fatalf("settle funding: %v", err)
	}
	if len(fundK.Entries) == 0 {
		t.Fatalf("expected funding entries")
	}
	assertConserved(t, eng)

	// Reset circuit at new price level.
	afterReset, err := eng.MarketCircuit(MarketCircuitRequest{ManualHalt: false, ResetShock: true})
	if err != nil {
		t.Fatalf("market circuit reset: %v", err)
	}
	if afterReset.Market.CircuitState != int32(cairnxkernel.CairnxTypesCircuitStateNormal) {
		t.Fatalf("expected Normal after reset, got %d", afterReset.Market.CircuitState)
	}

	origSnap := eng.Snapshot()
	if err := eng.Close(); err != nil {
		t.Fatalf("close orig: %v", err)
	}

	// Replay from WAL into a brand-new Engine and assert 100% identical state.
	replayed, err := NewEngine(walPath, "../../cairn-out")
	if err != nil {
		t.Fatalf("replay NewEngine: %v", err)
	}
	defer func() { _ = replayed.Close() }()
	repSnap := replayed.Snapshot()

	if !reflect.DeepEqual(origSnap.Accounts, repSnap.Accounts) {
		t.Fatalf("accounts mismatch after WAL replay:\norig=%+v\nrep=%+v", origSnap.Accounts, repSnap.Accounts)
	}
	if origSnap.Pools != repSnap.Pools {
		t.Fatalf("pools mismatch: orig=%+v rep=%+v", origSnap.Pools, repSnap.Pools)
	}
	if !reflect.DeepEqual(origSnap.Book, repSnap.Book) {
		t.Fatalf("book mismatch: orig=%+v rep=%+v", origSnap.Book, repSnap.Book)
	}
	if origSnap.Market != repSnap.Market {
		t.Fatalf("market mismatch: orig=%+v rep=%+v", origSnap.Market, repSnap.Market)
	}
	if origSnap.Reconcile != repSnap.Reconcile {
		t.Fatalf("reconcile mismatch: orig=%+v rep=%+v", origSnap.Reconcile, repSnap.Reconcile)
	}

	// Deep -25% crash exercises InsuranceTakeover with exact penny conservation.
	if _, err := replayed.MarketTick(MarketTickRequest{ShockBps: i32p(-2500)}); err != nil {
		t.Fatalf("deep crash: %v", err)
	}
	insK, insSnap, err := replayed.SweepLiquidations()
	if err != nil {
		t.Fatalf("deep sweep: %v", err)
	}
	if insSnap.Pools.InsuranceFundCents >= 10_000_000 {
		t.Fatalf("expected insurance draw on deep crash, plans=%+v pools=%+v", insK.Plans, insSnap.Pools)
	}
	assertConserved(t, replayed)
}

func TestHTTPEndpoints(t *testing.T) {
	eng, _ := newTestEngine(t)
	srv := NewServer(eng, "../../web", "../../cairn-out")
	ts := httptest.NewServer(srv.Handler())
	defer ts.Close()

	for _, path := range []string{"/api/health", "/api/state", "/api/proof", "/api/audit/reconcile", "/kernel/cairn_verified.js"} {
		resp, err := http.Get(ts.URL + path)
		if err != nil {
			t.Fatalf("GET %s: %v", path, err)
		}
		_ = resp.Body.Close()
		if resp.StatusCode != http.StatusOK {
			t.Fatalf("GET %s status=%d", path, resp.StatusCode)
		}
	}

	body, _ := json.Marshal(map[string]any{
		"account_id":        "retail_alice",
		"side":              0,
		"order_type":        0,
		"tif":               0,
		"qty":               5,
		"limit_price_cents": 68050,
		"leverage":          3,
		"ttl_ms":            60000,
	})
	resp, err := http.Post(ts.URL+"/api/orders", "application/json", bytes.NewReader(body))
	if err != nil {
		t.Fatalf("POST /api/orders: %v", err)
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		t.Fatalf("POST /api/orders status=%d", resp.StatusCode)
	}
	var out SubmitOrderResponse
	if err := json.NewDecoder(resp.Body).Decode(&out); err != nil {
		t.Fatalf("decode order resp: %v", err)
	}
	if !out.Ok || out.FillsCount != 1 {
		t.Fatalf("unexpected HTTP order response: %+v", out)
	}
}
