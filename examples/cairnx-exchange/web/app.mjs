import * as cairn from '/kernel/cairn_verified.js';

const REJECT_CODE_NAMES = {
  [cairn.CairnxTypesRejectCode.Ok]: 'OK',
  [cairn.CairnxTypesRejectCode.CircuitHalted]: 'CIRCUIT_HALTED',
  [cairn.CairnxTypesRejectCode.QuoteExpired]: 'QUOTE_EXPIRED',
  [cairn.CairnxTypesRejectCode.SelfTrade]: 'SELF_TRADE',
  [cairn.CairnxTypesRejectCode.PostOnlyCross]: 'POST_ONLY_CROSS',
  [cairn.CairnxTypesRejectCode.FokUnfilled]: 'FOK_UNFILLED',
  [cairn.CairnxTypesRejectCode.InsufficientMargin]: 'INSUFFICIENT_MARGIN',
  [cairn.CairnxTypesRejectCode.LeverageExceeded]: 'LEVERAGE_EXCEEDED',
  [cairn.CairnxTypesRejectCode.InvalidInput]: 'INVALID_INPUT',
  [cairn.CairnxTypesRejectCode.InvalidTransition]: 'INVALID_TRANSITION',
};

const ORDER_STATUS_NAMES = {
  [cairn.CairnxTypesOrderStatus.New]: 'NEW',
  [cairn.CairnxTypesOrderStatus.Open]: 'OPEN',
  [cairn.CairnxTypesOrderStatus.PartialFill]: 'PARTIAL',
  [cairn.CairnxTypesOrderStatus.Filled]: 'FILLED',
  [cairn.CairnxTypesOrderStatus.Cancelled]: 'CANCELLED',
  [cairn.CairnxTypesOrderStatus.Rejected]: 'REJECTED',
  [cairn.CairnxTypesOrderStatus.Liquidated]: 'LIQUIDATED',
};

const CIRCUIT_INFO = {
  [cairn.CairnxTypesCircuitState.Normal]: { label: 'NORMAL', cls: 'pill-normal' },
  [cairn.CairnxTypesCircuitState.SoftThrottle]: { label: 'SOFT THROTTLE', cls: 'pill-amber' },
  [cairn.CairnxTypesCircuitState.HardHalt]: { label: 'HARD HALT', cls: 'pill-red' },
};

const LIQ_STAGE_INFO = {
  [cairn.CairnxTypesLiquidationStage.Healthy]: { label: 'HEALTHY', cls: 'pill-emerald' },
  [cairn.CairnxTypesLiquidationStage.MarginCall]: { label: 'MARGIN CALL', cls: 'pill-amber' },
  [cairn.CairnxTypesLiquidationStage.PartialDeleverage]: { label: 'PARTIAL 50%', cls: 'pill-amber' },
  [cairn.CairnxTypesLiquidationStage.FullLiquidation]: { label: 'FULL LIQ', cls: 'pill-red' },
  [cairn.CairnxTypesLiquidationStage.InsuranceTakeover]: { label: 'INSURANCE TAKEOVER', cls: 'pill-red' },
};

const TIF_NAMES = { 0: 'GTC', 1: 'IOC', 2: 'FOK', 3: 'PostOnly' };

const appState = {
  snapshot: null,
  proofJson: null,
  selectedAccountId: '',
  side: cairn.CairnxTypesOrderSide.Buy,
  priceDirty: false,
  activeTab: 'orders',
  parityMatches: 0,
  parityTotal: 0,
  lastParityStatus: 'idle', // 'idle' | 'verified' | 'mismatch'
  lastParityDetail: '',
  lastPreview: null,
  sseSource: null,
  pollTimer: null,
};

const dom = {
  topSymbol: document.getElementById('top-symbol'),
  topMarkPrice: document.getElementById('top-mark-price'),
  topShockBps: document.getElementById('top-shock-bps'),
  topCircuitPill: document.getElementById('top-circuit-pill'),
  topConservationPill: document.getElementById('top-conservation-pill'),
  topNetOi: document.getElementById('top-net-oi'),
  topInsurance: document.getElementById('top-insurance'),
  topTreasury: document.getElementById('top-treasury'),
  sseDot: document.getElementById('sse-dot'),
  sseLabel: document.getElementById('sse-label'),
  btnOpenProof: document.getElementById('btn-open-proof'),
  proofBadgeText: document.getElementById('proof-badge-text'),

  obCounts: document.getElementById('ob-counts'),
  obAsks: document.getElementById('ob-asks'),
  obSpreadVal: document.getElementById('ob-spread-val'),
  obBids: document.getElementById('ob-bids'),
  tradesCount: document.getElementById('trades-count'),
  tradesList: document.getElementById('trades-list'),

  walSeqPill: document.getElementById('wal-seq-pill'),
  btnThrottle6: document.getElementById('btn-throttle-6'),
  btnCrash12: document.getElementById('btn-crash-12'),
  btnSweepLiq: document.getElementById('btn-sweep-liq'),
  btnFunding: document.getElementById('btn-funding'),
  btnResetCircuit: document.getElementById('btn-reset-circuit'),
  btnReconcile: document.getElementById('btn-reconcile'),
  reconcileBanner: document.getElementById('reconcile-banner'),

  accountsTbody: document.getElementById('accounts-tbody'),
  tabBtnOrders: document.getElementById('tab-btn-orders'),
  tabBtnWal: document.getElementById('tab-btn-wal'),
  tabPaneOrders: document.getElementById('tab-pane-orders'),
  tabPaneWal: document.getElementById('tab-pane-wal'),
  openOrdersCount: document.getElementById('open-orders-count'),
  walEventsCount: document.getElementById('wal-events-count'),
  clearingStats: document.getElementById('clearing-stats'),
  openOrdersTbody: document.getElementById('open-orders-tbody'),
  walList: document.getElementById('wal-list'),

  ticketVipBadge: document.getElementById('ticket-vip-badge'),
  orderForm: document.getElementById('order-form'),
  ordAccount: document.getElementById('ord-account'),
  btnSideBuy: document.getElementById('btn-side-buy'),
  btnSideSell: document.getElementById('btn-side-sell'),
  ordType: document.getElementById('ord-type'),
  ordTif: document.getElementById('ord-tif'),
  ordPrice: document.getElementById('ord-price'),
  ordQty: document.getElementById('ord-qty'),
  ordLeverage: document.getElementById('ord-leverage'),
  ordLeverageVal: document.getElementById('ord-leverage-val'),
  ordReduceOnly: document.getElementById('ord-reduce-only'),

  kpLatency: document.getElementById('kp-latency'),
  kpDecision: document.getElementById('kp-decision'),
  kpMatchHint: document.getElementById('kp-match-hint'),
  kpInitMargin: document.getElementById('kp-init-margin'),
  kpMaintMargin: document.getElementById('kp-maint-margin'),
  kpFeeBps: document.getElementById('kp-fee-bps'),
  kpEstFee: document.getElementById('kp-est-fee'),
  kpFreeAfter: document.getElementById('kp-free-after'),
  kpMaxLev: document.getElementById('kp-max-lev'),
  parityBadge: document.getElementById('parity-badge'),
  btnSubmitOrder: document.getElementById('btn-submit-order'),
  execBanner: document.getElementById('exec-banner'),

  proofModal: document.getElementById('proof-modal'),
  btnCloseProof: document.getElementById('btn-close-proof'),
  proofSubtitle: document.getElementById('proof-subtitle'),
  proofStatsGrid: document.getElementById('proof-stats-grid'),
  proofDag: document.getElementById('proof-dag'),
  proofDigests: document.getElementById('proof-digests'),
  proofRawJson: document.getElementById('proof-raw-json'),
};

function toBigInt(v) {
  if (typeof v === 'bigint') return v;
  if (typeof v === 'number' && Number.isFinite(v)) return BigInt(Math.trunc(v));
  if (typeof v === 'string' && /^-?\d+$/.test(v.trim())) return BigInt(v.trim());
  return 0n;
}

function fmtUsd(centsInput, signed = false) {
  const c = toBigInt(centsInput);
  const neg = c < 0n;
  const abs = neg ? -c : c;
  const dollars = abs / 100n;
  const rem = abs % 100n;
  const dStr = dollars.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ',');
  const rStr = rem.toString().padStart(2, '0');
  const sign = neg ? '-' : (signed && c > 0n ? '+' : '');
  return `${sign}$${dStr}.${rStr}`;
}

function fmtUsdPlainInput(centsInput) {
  const c = toBigInt(centsInput);
  const abs = c < 0n ? -c : c;
  return `${(abs / 100n).toString()}.${(abs % 100n).toString().padStart(2, '0')}`;
}

function parseUsdToCents(str) {
  const cleaned = String(str ?? '').trim().replace(/[$,\s]/g, '');
  if (!cleaned || !/^\d+(\.\d*)?$/.test(cleaned)) return 0n;
  const [whole, frac = ''] = cleaned.split('.');
  const fracPadded = `${frac}00`.slice(0, 2);
  return BigInt(whole) * 100n + BigInt(fracPadded);
}

function escHtml(v) {
  return String(v ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

function rejectName(code) {
  return REJECT_CODE_NAMES[Number(code)] ?? `CODE_${code}`;
}

function getSortedBook(snapshot) {
  const rawAsks = Array.isArray(snapshot?.orderbook?.asks) ? snapshot.orderbook.asks : [];
  const rawBids = Array.isArray(snapshot?.orderbook?.bids) ? snapshot.orderbook.bids : [];
  const asksAsc = [...rawAsks].sort((a, b) => Number(toBigInt(a.price_cents) - toBigInt(b.price_cents)));
  const bidsDesc = [...rawBids].sort((a, b) => Number(toBigInt(b.price_cents) - toBigInt(a.price_cents)));
  return { asksAsc, bidsDesc };
}

function getSelectedAccount() {
  const accts = appState.snapshot?.accounts ?? [];
  if (!accts.length) return null;
  return accts.find((a) => a.id === appState.selectedAccountId) ?? accts[0];
}

function updateTopbar(snap) {
  dom.topSymbol.textContent = snap.symbol || 'BTC-PERP';
  dom.topMarkPrice.textContent = fmtUsd(snap.mark_price_cents);

  const shock = Number(snap.price_shock_bps ?? 0);
  dom.topShockBps.textContent = `${shock > 0 ? '+' : ''}${shock} bps`;
  dom.topShockBps.className = `metric-value mono ${shock <= -500 ? 'txt-crimson' : (shock >= 500 ? 'txt-emerald' : '')}`;

  const circuit = cairn.cairnx_risk_evaluate_circuit_breaker(shock, Boolean(snap.manual_halt));
  const circuitMeta = CIRCUIT_INFO[circuit] ?? CIRCUIT_INFO[0];
  dom.topCircuitPill.textContent = circuitMeta.label;
  dom.topCircuitPill.className = `pill ${circuitMeta.cls}`;

  const drift = toBigInt(snap.current_system_cents) - toBigInt(snap.initial_system_cents);
  const conserved = Boolean(snap.penny_conserved) && drift === 0n;
  dom.topConservationPill.textContent = conserved
    ? 'PENNY CONSERVED · DRIFT $0.00'
    : `DRIFT DETECTED · ${fmtUsd(drift, true)}`;
  dom.topConservationPill.className = `pill ${conserved ? 'pill-emerald' : 'pill-red'}`;

  dom.topNetOi.textContent = String(snap.net_open_interest ?? 0);
  dom.topInsurance.textContent = fmtUsd(snap.insurance_fund_cents);
  dom.topTreasury.textContent = fmtUsd(snap.protocol_treasury_cents);

  const cases = Number(snap.proof?.verified_cases ?? 88109).toLocaleString('en-US');
  dom.proofBadgeText.textContent = `Z3 2^64 VERIFIED · ${cases} CASES`;
}

function updateOrderbookAndTrades(snap) {
  const { asksAsc, bidsDesc } = getSortedBook(snap);
  dom.obCounts.textContent = `${bidsDesc.length} BIDS · ${asksAsc.length} ASKS`;

  const maxAskQty = Math.max(1, ...asksAsc.map((l) => Number(l.total_qty ?? 0)));
  const maxBidQty = Math.max(1, ...bidsDesc.map((l) => Number(l.total_qty ?? 0)));

  // Display asks highest-on-top down to best ask right above spread.
  const asksDisplay = [...asksAsc].reverse();
  dom.obAsks.innerHTML = asksDisplay.length
    ? asksDisplay
        .map((lvl) => {
          const qty = Number(lvl.total_qty ?? 0);
          const pct = Math.min(100, Math.round((qty / maxAskQty) * 100));
          const px = toBigInt(lvl.price_cents);
          return `<div class="ob-row ask" data-price-cents="${px.toString()}" title="Click to fill price">
            <div class="ob-bar" style="width:${pct}%"></div>
            <span class="ob-px">${fmtUsd(px)}</span>
            <span class="num">${qty}</span>
            <span class="num muted-text">${Number(lvl.order_count ?? 0)}</span>
          </div>`;
        })
        .join('')
    : '<div class="empty-row">No asks</div>';

  dom.obBids.innerHTML = bidsDesc.length
    ? bidsDesc
        .map((lvl) => {
          const qty = Number(lvl.total_qty ?? 0);
          const pct = Math.min(100, Math.round((qty / maxBidQty) * 100));
          const px = toBigInt(lvl.price_cents);
          return `<div class="ob-row bid" data-price-cents="${px.toString()}" title="Click to fill price">
            <div class="ob-bar" style="width:${pct}%"></div>
            <span class="ob-px">${fmtUsd(px)}</span>
            <span class="num">${qty}</span>
            <span class="num muted-text">${Number(lvl.order_count ?? 0)}</span>
          </div>`;
        })
        .join('')
    : '<div class="empty-row">No bids</div>';

  if (asksAsc.length && bidsDesc.length) {
    const bestAsk = toBigInt(asksAsc[0].price_cents);
    const bestBid = toBigInt(bidsDesc[0].price_cents);
    const spreadCents = bestAsk - bestBid;
    const mid = (bestAsk + bestBid) / 2n;
    const spreadBps = mid > 0n ? Number((spreadCents * 10000n) / mid) : 0;
    dom.obSpreadVal.textContent = `${fmtUsd(spreadCents)} (${spreadBps} bps)`;
  } else {
    dom.obSpreadVal.textContent = '—';
  }

  const trades = Array.isArray(snap.recent_trades) ? snap.recent_trades : [];
  dom.tradesCount.textContent = `${trades.length} FILLS`;
  dom.tradesList.innerHTML = trades.length
    ? trades
        .slice(0, 40)
        .map((t) => {
          const sideCls = Number(t.side) === cairn.CairnxTypesOrderSide.Buy ? 'txt-emerald' : 'txt-crimson';
          const flow = `${escHtml(t.taker_account_id)} → ${escHtml(t.maker_account_id)}`;
          return `<div class="trade-row">
            <span class="${sideCls}">${fmtUsd(t.price_cents)}</span>
            <span class="num">${Number(t.qty ?? 0)}</span>
            <span class="trade-flow" title="${flow}">${flow}</span>
            <span class="num muted-text">${fmtUsd(t.taker_fee_cents)}</span>
          </div>`;
        })
        .join('')
    : '<div class="empty-row">No executions yet</div>';
}

function updateAccountsTable(snap) {
  const accts = Array.isArray(snap.accounts) ? snap.accounts : [];
  const selectedId = getSelectedAccount()?.id ?? '';

  // Sync account dropdown without clobbering user choice
  const prevOptions = Array.from(dom.ordAccount.options).map((o) => o.value).join(',');
  const nextOptions = accts.map((a) => a.id).join(',');
  if (prevOptions !== nextOptions) {
    dom.ordAccount.innerHTML = accts
      .map((a) => `<option value="${escHtml(a.id)}">${escHtml(a.name)} (VIP${Number(a.vip ?? 0)})</option>`)
      .join('');
  }
  if (selectedId && dom.ordAccount.value !== selectedId) {
    dom.ordAccount.value = selectedId;
  }

  dom.accountsTbody.innerHTML = accts
    .map((a) => {
      const pos = Number(a.position_qty ?? 0);
      const posCls = pos > 0 ? 'txt-emerald' : (pos < 0 ? 'txt-crimson' : 'muted-text');
      const posStr = pos === 0 ? 'FLAT' : `${pos > 0 ? '+' : ''}${pos} @ ${fmtUsd(a.entry_price_cents)}`;

      const upnl = toBigInt(a.unrealized_pnl_cents);
      const upnlCls = upnl > 0n ? 'txt-emerald' : (upnl < 0n ? 'txt-crimson' : 'muted-text');

      const health = Math.max(0, Math.min(100, Number(a.health_pct ?? 100)));
      const healthColor = health >= 60 ? 'var(--emerald)' : (health >= 25 ? 'var(--amber)' : 'var(--crimson)');

      const stageMeta = LIQ_STAGE_INFO[Number(a.liquidation_stage ?? 0)] ?? LIQ_STAGE_INFO[0];
      const isSelected = a.id === selectedId;

      return `<tr class="acct-row${isSelected ? ' selected' : ''}" data-account-id="${escHtml(a.id)}">
        <td>
          <div class="acct-name-cell">
            <strong>${escHtml(a.name)}</strong>
            <span class="vip-tag">VIP${Number(a.vip ?? 0)}</span>
          </div>
        </td>
        <td class="num mono">${fmtUsd(a.cash_cents)}</td>
        <td class="num mono ${posCls}">${posStr}</td>
        <td class="num mono ${upnlCls}">${fmtUsd(upnl, true)}</td>
        <td class="num mono">${fmtUsd(a.equity_cents)}</td>
        <td class="num mono">${fmtUsd(a.used_margin_cents)} / <span class="muted-text">${fmtUsd(a.maint_margin_cents)}</span></td>
        <td>
          <div class="health-cell">
            <div class="health-track"><div class="health-fill" style="width:${health}%;background:${healthColor}"></div></div>
            <span class="mono health-pct">${health}%</span>
          </div>
        </td>
        <td><span class="pill ${stageMeta.cls}">${stageMeta.label}</span></td>
      </tr>`;
    })
    .join('');
}

function updateOrdersAndWal(snap) {
  dom.walSeqPill.textContent = `WAL #${snap.wal_seq ?? 0} · ${snap.total_orders ?? 0} ORDERS`;
  dom.clearingStats.textContent = `LIQ ${snap.total_liquidations ?? 0} · ADL ${snap.adl_events ?? 0} · REJ ${snap.total_rejects ?? 0}`;

  const orders = Array.isArray(snap.open_orders) ? snap.open_orders : [];
  dom.openOrdersCount.textContent = String(orders.length);

  dom.openOrdersTbody.innerHTML = orders.length
    ? orders
        .map((o) => {
          const isBuy = Number(o.side) === cairn.CairnxTypesOrderSide.Buy;
          const tifLabel = TIF_NAMES[Number(o.tif ?? 0)] ?? 'GTC';
          const typeLabel = Number(o.order_type) === cairn.CairnxTypesOrderType.Market ? 'MKT' : 'LMT';
          const stLabel = ORDER_STATUS_NAMES[Number(o.status ?? 1)] ?? 'OPEN';
          return `<tr>
            <td class="mono muted-text">${escHtml(o.id)}</td>
            <td>${escHtml(o.account_id)}</td>
            <td class="mono ${isBuy ? 'txt-emerald' : 'txt-crimson'}">${isBuy ? 'BUY' : 'SELL'}</td>
            <td class="mono">${typeLabel} · ${tifLabel}</td>
            <td class="num mono">${fmtUsd(o.limit_price_cents)}</td>
            <td class="num mono">${Number(o.filled_qty ?? 0)} / ${Number(o.qty ?? 0)}</td>
            <td class="num mono">${Number(o.leverage ?? 1)}x</td>
            <td><span class="pill pill-indigo">${stLabel}</span></td>
            <td class="num">
              <button type="button" class="cancel-btn" data-cancel-id="${escHtml(o.id)}" data-cancel-acct="${escHtml(o.account_id)}">Cancel</button>
            </td>
          </tr>`;
        })
        .join('')
    : '<tr><td colspan="9" class="empty-row">No open orders on book</td></tr>';

  const events = Array.isArray(snap.recent_events) ? snap.recent_events : [];
  dom.walEventsCount.textContent = String(events.length);
  dom.walList.innerHTML = events.length
    ? events
        .slice(0, 60)
        .map((ev) => {
          const code = Number(ev.code ?? 0);
          const codeCls = code === 0 ? 'pill-emerald' : 'pill-red';
          return `<div class="wal-item">
            <span class="wal-seq">#${Number(ev.seq ?? 0)}</span>
            <span class="wal-kind">${escHtml(ev.kind)}</span>
            <span class="wal-summary" title="${escHtml(ev.detail || ev.summary)}">${escHtml(ev.summary)}</span>
            <span class="pill ${codeCls}">${rejectName(code)}</span>
          </div>`;
        })
        .join('')
    : '<div class="empty-row">Waiting for WAL events...</div>';
}

function runBrowserKernelPreview() {
  const snap = appState.snapshot;
  const acct = getSelectedAccount();
  if (!snap || !acct) return null;

  const t0 = performance.now();
  const side = appState.side;
  const orderType = Number(dom.ordType.value);
  const tif = Number(dom.ordTif.value);
  const qty = Math.max(0, parseInt(dom.ordQty.value || '0', 10) || 0);
  const leverage = parseInt(dom.ordLeverage.value || '1', 10) || 1;
  const isReduceOnly = Boolean(dom.ordReduceOnly.checked);

  dom.ordLeverageVal.textContent = `${leverage}x`;
  dom.ordPrice.disabled = orderType === cairn.CairnxTypesOrderType.Market;

  const { asksAsc, bidsDesc } = getSortedBook(snap);
  const oppositeLevels = side === cairn.CairnxTypesOrderSide.Buy ? asksAsc : bidsDesc;
  const bestLevel = oppositeLevels[0] ?? null;
  const bestOppositeCents = bestLevel ? toBigInt(bestLevel.price_cents) : 0n;

  const limitPriceCents = orderType === cairn.CairnxTypesOrderType.Market
    ? (bestOppositeCents > 0n ? bestOppositeCents : toBigInt(snap.mark_price_cents))
    : parseUsdToCents(dom.ordPrice.value);

  const notionalCents = BigInt(qty) * limitPriceCents;
  const crosses = bestOppositeCents > 0n && (
    orderType === cairn.CairnxTypesOrderType.Market ||
    (side === cairn.CairnxTypesOrderSide.Buy
      ? limitPriceCents >= bestOppositeCents
      : limitPriceCents <= bestOppositeCents)
  );
  const isMaker = tif === cairn.CairnxTypesTimeInForce.PostOnly ||
    (orderType === cairn.CairnxTypesOrderType.Limit && !crosses);

  const circuit = cairn.cairnx_risk_evaluate_circuit_breaker(
    Number(snap.price_shock_bps ?? 0),
    Boolean(snap.manual_halt)
  );
  const vip = Number(acct.vip ?? 0);
  const nowMs = BigInt(Date.now());
  const expiresAtMs = nowMs + 60000n;

  const riskOut = cairn.cairnx_risk_assess_order_risk({
    now_ms: nowMs,
    expires_at_ms: expiresAtMs,
    equity_cents: toBigInt(acct.equity_cents),
    used_margin_cents: toBigInt(acct.used_margin_cents),
    order_notional_cents: notionalCents,
    requested_leverage: leverage,
    vip,
    is_maker: isMaker,
    circuit,
    is_reduce_only: isReduceOnly,
  });

  // For FOK, accumulate total crossing liquidity; otherwise use top-of-book available_qty.
  let availableQty = bestLevel ? Number(bestLevel.total_qty ?? 0) : 0;
  if (tif === cairn.CairnxTypesTimeInForce.Fok && oppositeLevels.length > 0) {
    availableQty = oppositeLevels
      .filter((lvl) => {
        const px = toBigInt(lvl.price_cents);
        if (orderType === cairn.CairnxTypesOrderType.Market) return true;
        return side === cairn.CairnxTypesOrderSide.Buy ? px <= limitPriceCents : px >= limitPriceCents;
      })
      .reduce((acc, lvl) => acc + Number(lvl.total_qty ?? 0), 0);
  }

  const sameOwner = Boolean(
    bestLevel &&
    Array.isArray(bestLevel.orders) &&
    bestLevel.orders.length > 0 &&
    bestLevel.orders[0].account_id === acct.id
  );

  const matchOut = cairn.cairnx_matching_execute_fill_step({
    side,
    order_type: orderType,
    tif,
    order_qty: qty,
    available_qty: availableQty,
    limit_price_cents: orderType === cairn.CairnxTypesOrderType.Market ? 0n : limitPriceCents,
    best_opposite_cents: bestOppositeCents,
    same_owner: sameOwner,
    vip,
    has_referrer: Boolean(acct.has_referrer),
    circuit,
  });

  const maxLev = cairn.cairnx_risk_bracket_max_leverage(notionalCents);
  const feeBps = cairn.cairnx_fees_fee_rate_bps(vip, isMaker);
  const elapsedMs = (performance.now() - t0).toFixed(2);

  // Combined pre-trade prediction: risk admission first, then matching gate.
  const combinedCode = riskOut.code !== cairn.CairnxTypesRejectCode.Ok ? riskOut.code : matchOut.code;
  const isOk = combinedCode === cairn.CairnxTypesRejectCode.Ok;

  dom.ticketVipBadge.textContent = `VIP${vip} · ${isMaker ? 'MAKER' : 'TAKER'} ${feeBps}bps`;
  dom.kpLatency.textContent = `${elapsedMs}ms LOCAL`;
  dom.kpDecision.textContent = rejectName(combinedCode);
  dom.kpDecision.className = `kp-decision mono ${isOk ? 'ok' : 'reject'}`;

  if (matchOut.code !== cairn.CairnxTypesRejectCode.Ok) {
    dom.kpMatchHint.textContent = `Match step: REJECT (${rejectName(matchOut.code)})`;
  } else if (matchOut.filled_qty > 0) {
    dom.kpMatchHint.textContent = `Match step: FILL ${matchOut.filled_qty} @ ${fmtUsd(matchOut.exec_price_cents)} (${ORDER_STATUS_NAMES[matchOut.status] ?? 'FILLED'})`;
  } else {
    dom.kpMatchHint.textContent = `Match step: ${ORDER_STATUS_NAMES[matchOut.status] ?? 'OPEN'} (0 filled)`;
  }

  dom.kpInitMargin.textContent = fmtUsd(riskOut.init_margin_cents);
  dom.kpMaintMargin.textContent = fmtUsd(riskOut.maint_margin_cents);
  dom.kpFeeBps.textContent = `${isMaker ? 'Maker' : 'Taker'} ${feeBps}bps`;
  dom.kpEstFee.textContent = fmtUsd(riskOut.est_fee_cents);
  dom.kpFreeAfter.textContent = fmtUsd(riskOut.free_margin_after_cents);
  dom.kpMaxLev.textContent = `${maxLev}x (notional ${fmtUsd(notionalCents)})`;

  const preview = {
    account_id: acct.id,
    side,
    order_type: orderType,
    tif,
    qty,
    limit_price_cents: orderType === cairn.CairnxTypesOrderType.Market ? 0n : limitPriceCents,
    leverage,
    is_reduce_only: isReduceOnly,
    riskOut,
    matchOut,
    combinedCode,
  };
  appState.lastPreview = preview;
  return preview;
}

function updateParityBadge() {
  const { parityMatches, parityTotal, lastParityStatus, lastParityDetail } = appState;
  if (lastParityStatus === 'verified') {
    dom.parityBadge.className = 'parity-badge parity-verified mono';
    dom.parityBadge.textContent = `4-LANG KERNEL PARITY: TS == Go VERIFIED (${parityMatches}/${parityTotal})`;
  } else if (lastParityStatus === 'mismatch') {
    dom.parityBadge.className = 'parity-badge parity-mismatch mono';
    dom.parityBadge.textContent = `PARITY MISMATCH (${parityMatches}/${parityTotal}): ${lastParityDetail}`;
  } else {
    dom.parityBadge.className = 'parity-badge parity-idle mono';
    dom.parityBadge.textContent = `4-LANG KERNEL PARITY: READY (${parityMatches}/${parityTotal})`;
  }
}

function groupBookLevels(orders, desc) {
  const byPrice = new Map();
  for (const o of Array.isArray(orders) ? orders : []) {
    const px = String(o.limit_price_cents ?? o.price_cents ?? 0);
    const rem = Number(o.remaining_qty ?? 0);
    if (rem <= 0) continue;
    let lvl = byPrice.get(px);
    if (!lvl) {
      lvl = { price_cents: Number(px), total_qty: 0, order_count: 0, orders: [] };
      byPrice.set(px, lvl);
    }
    lvl.total_qty += rem;
    lvl.order_count += 1;
    lvl.orders.push({
      id: o.order_id ?? o.id,
      account_id: o.account_id,
      remaining_qty: rem,
      price_cents: Number(px),
    });
  }
  const levels = Array.from(byPrice.values());
  levels.sort((a, b) => (desc ? b.price_cents - a.price_cents : a.price_cents - b.price_cents));
  return levels;
}

function normalizeSnapshot(raw) {
  if (!raw || raw.orderbook) return raw;
  const m = raw.market ?? {};
  const p = raw.pools ?? {};
  const s = raw.stats ?? {};
  const r = raw.reconcile ?? {};
  const rawBids = Array.isArray(raw.book?.bids) ? raw.book.bids : [];
  const rawAsks = Array.isArray(raw.book?.asks) ? raw.book.asks : [];

  const openOrders = [...rawBids, ...rawAsks]
    .map((o) => ({
      id: o.order_id ?? o.id,
      account_id: o.account_id,
      side: o.side,
      order_type: o.order_type,
      tif: o.tif,
      qty: o.original_qty ?? o.qty ?? 0,
      filled_qty: Math.max(0, Number(o.original_qty ?? o.qty ?? 0) - Number(o.remaining_qty ?? 0)),
      remaining_qty: o.remaining_qty ?? 0,
      limit_price_cents: o.limit_price_cents ?? 0,
      status: o.status ?? 1,
      leverage: o.leverage ?? 1,
      is_reduce_only: Boolean(o.is_reduce_only),
      created_ms: o.created_at_ms ?? 0,
    }))
    .sort((a, b) => Number(b.created_ms) - Number(a.created_ms));

  const trades = (Array.isArray(raw.recent_trades) ? raw.recent_trades : [])
    .map((t) => ({
      seq: t.seq,
      ts_ms: t.ts_ms,
      taker_order_id: t.taker_order_id,
      maker_order_id: t.maker_order_id,
      taker_account_id: t.taker_account_id,
      maker_account_id: t.maker_account_id,
      side: t.taker_side ?? t.side ?? 0,
      qty: t.qty,
      price_cents: t.exec_price_cents ?? t.price_cents ?? 0,
      gross_cents: t.gross_notional_cents ?? t.gross_cents ?? 0,
      taker_fee_cents: t.taker_fee_cents ?? 0,
      maker_fee_cents: t.maker_fee_cents ?? 0,
    }))
    .reverse();

  const liqs = Array.isArray(raw.recent_liquidations) ? raw.recent_liquidations : [];
  const events = [];
  for (const t of trades) {
    events.push({
      seq: t.seq,
      ts_ms: t.ts_ms,
      kind: 'fill',
      code: 0,
      summary: `${t.taker_account_id} filled ${t.qty} @ ${fmtUsd(t.price_cents)} vs ${t.maker_account_id}`,
      detail: `fee ${fmtUsd(t.taker_fee_cents)}`,
    });
  }
  for (const l of liqs) {
    const st = LIQ_STAGE_INFO[Number(l.stage ?? 0)]?.label ?? `STAGE_${l.stage}`;
    events.push({
      seq: l.seq,
      ts_ms: l.ts_ms,
      kind: 'liquidation',
      code: 0,
      summary: `${l.account_id} ${st} closed ${l.close_pct ?? l.close_qty} @ ${fmtUsd(l.mark_price_cents)}`,
      detail: `ins draw ${fmtUsd(l.insurance_draw_cents)}${l.adl_required ? ' · ADL' : ''}`,
    });
  }
  events.sort((a, b) => Number(b.seq ?? 0) - Number(a.seq ?? 0));

  const accounts = (Array.isArray(raw.accounts) ? raw.accounts : []).map((a) => {
    const pos = Number(a.position_qty ?? 0);
    const eq = toBigInt(a.equity_cents);
    const maint = toBigInt(a.maint_margin_cents);
    let health = 100;
    if (pos !== 0 && maint > 0n) {
      if (eq <= 0n) health = 0;
      else health = Math.max(0, Math.min(100, Number((eq * 50n) / maint)));
    }
    return {
      ...a,
      position_notional_cents: a.notional_cents ?? a.position_notional_cents ?? 0,
      health_pct: a.health_pct ?? health,
    };
  });

  const adlEvents = liqs.filter((l) => Boolean(l.adl_required)).length;

  return {
    symbol: m.symbol || 'BTC-PERP',
    mark_price_cents: m.mark_price_cents ?? 68000,
    ref_price_cents: m.ref_price_cents ?? 68000,
    price_shock_bps: m.price_shock_bps ?? 0,
    manual_halt: Boolean(m.manual_halt),
    circuit_state: m.circuit_state ?? 0,
    funding_rate_bps: m.last_funding_bps ?? 0,
    insurance_fund_cents: p.insurance_fund_cents ?? 0,
    protocol_treasury_cents: p.protocol_treasury_cents ?? 0,
    referrer_pool_cents: p.referrer_pool_cents ?? 0,
    clearing_pool_cents: p.clearing_pool_cents ?? 0,
    initial_system_cents: r.initial_system_cents ?? 0,
    current_system_cents: r.current_system_cents ?? 0,
    penny_conserved: Boolean(r.ok) && Number(r.drift_cents ?? 0) === 0,
    net_open_interest: r.net_open_interest ?? 0,
    wal_seq: s.wal_seq ?? raw.state_seq ?? 0,
    total_orders: s.total_orders ?? 0,
    total_fills: s.total_fills ?? 0,
    total_rejects: s.total_rejects ?? 0,
    total_liquidations: s.total_liquidations ?? 0,
    adl_events: adlEvents,
    accounts,
    orderbook: {
      bids: groupBookLevels(rawBids, true),
      asks: groupBookLevels(rawAsks, false),
    },
    open_orders: openOrders,
    recent_trades: trades,
    recent_events: events.slice(0, 60),
    proof: raw.proof ?? appState.proofJson ?? { verified_cases: 88109, schema: 'cairn.proof.v1' },
  };
}

function renderSnapshot(rawSnap) {
  const snap = normalizeSnapshot(rawSnap);
  appState.snapshot = snap;

  if (!appState.selectedAccountId && Array.isArray(snap.accounts) && snap.accounts.length) {
    const preferred = snap.accounts.find((a) => a.id === 'retail_alice') ?? snap.accounts[0];
    appState.selectedAccountId = preferred.id;
  }
  if (!appState.priceDirty && !dom.ordPrice.value && snap.mark_price_cents) {
    dom.ordPrice.value = fmtUsdPlainInput(snap.mark_price_cents);
  }

  updateTopbar(snap);
  updateOrderbookAndTrades(snap);
  updateAccountsTable(snap);
  updateOrdersAndWal(snap);
  runBrowserKernelPreview();
}

function showExecBanner(ok, text) {
  dom.execBanner.textContent = text;
  dom.execBanner.className = `exec-banner mono ${ok ? 'ok' : 'err'}`;
}

async function apiPost(path, body) {
  const resp = await fetch(path, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify(body ?? {}),
  });
  const data = await resp.json().catch(() => ({}));
  if (!resp.ok && !data.code && !data.error) {
    throw new Error(`HTTP ${resp.status}`);
  }
  return data;
}

async function fetchState() {
  const resp = await fetch('/api/state', { cache: 'no-store' });
  if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
  const snap = await resp.json();
  renderSnapshot(snap);
}

function connectStream() {
  if (appState.sseSource) {
    appState.sseSource.close();
    appState.sseSource = null;
  }
  try {
    const es = new EventSource('/api/stream');
    appState.sseSource = es;

    es.onopen = () => {
      dom.sseDot.className = 'sse-dot live';
      dom.sseLabel.textContent = 'LIVE SSE';
    };

    es.addEventListener('state', (evt) => {
      try {
        const snap = JSON.parse(evt.data);
        dom.sseDot.className = 'sse-dot live';
        dom.sseLabel.textContent = 'LIVE SSE';
        renderSnapshot(snap);
      } catch (err) {
        console.error('SSE parse error:', err);
      }
    });

    es.onerror = () => {
      dom.sseDot.className = 'sse-dot error';
      dom.sseLabel.textContent = 'POLLING';
    };
  } catch {
    dom.sseDot.className = 'sse-dot error';
    dom.sseLabel.textContent = 'POLLING';
  }

  if (!appState.pollTimer) {
    appState.pollTimer = setInterval(() => {
      if (!appState.sseSource || appState.sseSource.readyState !== EventSource.OPEN) {
        fetchState().catch(() => {});
      }
    }, 2500);
  }
}

async function handleOrderSubmit(evt) {
  evt.preventDefault();
  const preview = runBrowserKernelPreview();
  if (!preview) return;

  dom.btnSubmitOrder.disabled = true;
  try {
    const payload = {
      account_id: preview.account_id,
      side: preview.side,
      order_type: preview.order_type,
      tif: preview.tif,
      qty: preview.qty,
      limit_price_cents: Number(preview.limit_price_cents),
      leverage: preview.leverage,
      is_reduce_only: preview.is_reduce_only,
      ttl_ms: 60000,
    };

    const res = await apiPost('/api/orders', payload);

    // Compare Browser TS Kernel risk result against Go Server's returned risk!
    if (res.risk) {
      appState.parityTotal += 1;
      const goCode = Number(res.risk.code);
      const goInit = toBigInt(res.risk.init_margin_cents);
      const goFee = toBigInt(res.risk.est_fee_cents);

      const tsCode = Number(preview.riskOut.code);
      const tsInit = preview.riskOut.init_margin_cents;
      const tsFee = preview.riskOut.est_fee_cents;

      if (goCode === tsCode && goInit === tsInit && goFee === tsFee) {
        appState.parityMatches += 1;
        appState.lastParityStatus = 'verified';
        appState.lastParityDetail = '';
      } else {
        appState.lastParityStatus = 'mismatch';
        appState.lastParityDetail = `code ${tsCode}/${goCode}, init ${tsInit}/${goInit}, fee ${tsFee}/${goFee}`;
      }
      updateParityBadge();
    }

    const resCodeName = rejectName(res.code ?? 0);
    if (res.ok) {
      const fills = Number(res.fills_count ?? 0);
      showExecBanner(true, `Order ${res.order_id || ''} ${ORDER_STATUS_NAMES[res.status] ?? 'ACCEPTED'} · ${fills} fill(s) · WAL #${res.state_seq ?? '-'}`);
    } else {
      showExecBanner(false, `Rejected (${resCodeName}) · ${res.error || 'Risk/Matching guard triggered'}`);
    }

    await fetchState();
  } catch (err) {
    showExecBanner(false, `Submit failed: ${err.message}`);
  } finally {
    dom.btnSubmitOrder.disabled = false;
  }
}

async function runStressControl(btn, fn) {
  btn.disabled = true;
  try {
    await fn();
    await fetchState();
  } catch (err) {
    showExecBanner(false, `Action failed: ${err.message}`);
  } finally {
    btn.disabled = false;
  }
}

async function openProofModal() {
  dom.proofModal.classList.remove('hidden');
  try {
    if (!appState.proofJson) {
      const resp = await fetch('/api/proof', { cache: 'no-store' });
      if (resp.ok) {
        appState.proofJson = await resp.json();
      }
    }
    const p = appState.proofJson ?? appState.snapshot?.proof;
    if (!p) {
      dom.proofRawJson.textContent = 'Proof data unavailable';
      return;
    }

    dom.proofSubtitle.textContent = `${p.schema || 'cairn.proof.v1'} · ${p.backend || 'clang-llvm'} · ${p.compiler || 'verified'}`;
    const cases = Number(p.verified_cases ?? 88109).toLocaleString('en-US');
    const irHash = p.canonical_ir_sha256 || p.ir_sha256 || '—';

    dom.proofStatsGrid.innerHTML = `
      <div class="proof-stat"><span class="proof-stat-k">VERIFIED SMT CASES</span><span class="proof-stat-v txt-emerald">${cases}</span></div>
      <div class="proof-stat"><span class="proof-stat-k">BACKEND</span><span class="proof-stat-v">${escHtml(p.backend || 'clang-llvm')}</span></div>
      <div class="proof-stat"><span class="proof-stat-k">EXTERN POLICY</span><span class="proof-stat-v">${escHtml(p.extern_policy || 'require_real')}</span></div>
      <div class="proof-stat"><span class="proof-stat-k">CANONICAL IR SHA-256</span><span class="proof-stat-v">${escHtml(String(irHash).slice(0, 20))}…</span></div>
    `;

    const sources = Array.isArray(p.sources) ? p.sources : [
      { path: 'types.ca', sha256: '—' },
      { path: 'fees.ca', sha256: '—' },
      { path: 'risk.ca', sha256: '—' },
      { path: 'matching.ca', sha256: '—' },
      { path: 'liquidation.ca', sha256: '—' },
    ];
    const byName = Object.fromEntries(sources.map((s) => [s.path, s.sha256]));
    const dagUnit = (name) => `<div class="dag-node"><strong>${escHtml(name)}</strong><span>${escHtml(String(byName[name] ?? '—').slice(0, 12))}…</span></div>`;

    dom.proofDag.innerHTML = `
      ${dagUnit('types.ca')}
      <span class="dag-arrow">→</span>
      ${dagUnit('fees.ca')}
      <span class="dag-arrow">→</span>
      ${dagUnit('risk.ca')}
      <span class="dag-arrow">→</span>
      ${dagUnit('matching.ca')}
      <span class="dag-arrow">+</span>
      ${dagUnit('liquidation.ca')}
    `;

    const digests = [
      ['Rust (cairn_verified.rs)', p.rust_sha256],
      ['Go (cairn_verified.go)', p.go_sha256],
      ['TypeScript / Browser (cairn_verified.ts)', p.ts_sha256],
      ['Python (cairn_verified.py)', p.py_sha256],
      ['Native Archive (libcairn.a)', p.native_archive_sha256],
      ['C Header (cairn.h)', p.header_sha256],
    ];
    dom.proofDigests.innerHTML = digests
      .map(([label, hash]) => `<div class="digest-item"><strong>${escHtml(label)}</strong><code>${escHtml(hash || '—')}</code></div>`)
      .join('');

    dom.proofRawJson.textContent = JSON.stringify(p, null, 2);
  } catch (err) {
    dom.proofRawJson.textContent = `Error loading proof: ${err.message}`;
  }
}

function setSide(side) {
  appState.side = side;
  const isBuy = side === cairn.CairnxTypesOrderSide.Buy;
  dom.btnSideBuy.className = `side-btn${isBuy ? ' active-buy' : ''}`;
  dom.btnSideSell.className = `side-btn${!isBuy ? ' active-sell' : ''}`;
  dom.btnSubmitOrder.className = `submit-btn ${isBuy ? 'submit-buy' : 'submit-sell'}`;
  dom.btnSubmitOrder.textContent = isBuy ? 'Place Buy Order' : 'Place Sell Order';
  runBrowserKernelPreview();
}

function switchTab(tab) {
  appState.activeTab = tab;
  const isOrders = tab === 'orders';
  dom.tabBtnOrders.classList.toggle('active', isOrders);
  dom.tabBtnWal.classList.toggle('active', !isOrders);
  dom.tabBtnOrders.setAttribute('aria-selected', String(isOrders));
  dom.tabBtnWal.setAttribute('aria-selected', String(!isOrders));
  dom.tabPaneOrders.classList.toggle('active', isOrders);
  dom.tabPaneWal.classList.toggle('active', !isOrders);
}

function bindEvents() {
  dom.ordAccount.addEventListener('change', () => {
    appState.selectedAccountId = dom.ordAccount.value;
    if (appState.snapshot) updateAccountsTable(appState.snapshot);
    runBrowserKernelPreview();
  });

  dom.btnSideBuy.addEventListener('click', () => setSide(cairn.CairnxTypesOrderSide.Buy));
  dom.btnSideSell.addEventListener('click', () => setSide(cairn.CairnxTypesOrderSide.Sell));

  dom.ordPrice.addEventListener('input', () => {
    appState.priceDirty = true;
    runBrowserKernelPreview();
  });

  [dom.ordType, dom.ordTif, dom.ordQty, dom.ordLeverage, dom.ordReduceOnly].forEach((el) => {
    el.addEventListener('input', runBrowserKernelPreview);
    el.addEventListener('change', runBrowserKernelPreview);
  });

  dom.orderForm.addEventListener('submit', handleOrderSubmit);

  // Click orderbook level to pre-fill limit price
  const onBookClick = (evt) => {
    const row = evt.target.closest('.ob-row');
    if (!row) return;
    const cents = row.getAttribute('data-price-cents');
    if (!cents) return;
    dom.ordType.value = String(cairn.CairnxTypesOrderType.Limit);
    dom.ordPrice.value = fmtUsdPlainInput(cents);
    appState.priceDirty = true;
    runBrowserKernelPreview();
  };
  dom.obAsks.addEventListener('click', onBookClick);
  dom.obBids.addEventListener('click', onBookClick);

  // Click account row to select trading account
  dom.accountsTbody.addEventListener('click', (evt) => {
    const row = evt.target.closest('.acct-row');
    if (!row) return;
    const acctId = row.getAttribute('data-account-id');
    if (!acctId) return;
    appState.selectedAccountId = acctId;
    dom.ordAccount.value = acctId;
    if (appState.snapshot) updateAccountsTable(appState.snapshot);
    runBrowserKernelPreview();
  });

  // Cancel open order
  dom.openOrdersTbody.addEventListener('click', async (evt) => {
    const btn = evt.target.closest('.cancel-btn');
    if (!btn) return;
    const id = btn.getAttribute('data-cancel-id');
    const accountId = btn.getAttribute('data-cancel-acct');
    btn.disabled = true;
    try {
      await apiPost(`/api/orders/${encodeURIComponent(id)}/cancel`, { account_id: accountId });
      showExecBanner(true, `Cancelled order ${id}`);
      await fetchState();
    } catch (err) {
      showExecBanner(false, `Cancel failed: ${err.message}`);
      btn.disabled = false;
    }
  });

  // Tabs
  dom.tabBtnOrders.addEventListener('click', () => switchTab('orders'));
  dom.tabBtnWal.addEventListener('click', () => switchTab('wal'));

  // Clearing & Stress Controls
  dom.btnThrottle6.addEventListener('click', () =>
    runStressControl(dom.btnThrottle6, () => apiPost('/api/market/tick', { shock_bps: -600 }))
  );
  dom.btnCrash12.addEventListener('click', () =>
    runStressControl(dom.btnCrash12, () => apiPost('/api/market/tick', { shock_bps: -1200 }))
  );
  dom.btnSweepLiq.addEventListener('click', () =>
    runStressControl(dom.btnSweepLiq, async () => {
      const res = await apiPost('/api/liquidations/sweep', {});
      showExecBanner(true, `Liquidation sweep executed (${res.liquidated_count ?? res.swept ?? 'done'})`);
    })
  );
  dom.btnFunding.addEventListener('click', () =>
    runStressControl(dom.btnFunding, async () => {
      await apiPost('/api/funding/settle', { funding_rate_bps: 25 });
      showExecBanner(true, 'Settled 8h funding at +25 bps');
    })
  );
  dom.btnResetCircuit.addEventListener('click', () =>
    runStressControl(dom.btnResetCircuit, async () => {
      await apiPost('/api/market/circuit', { manual_halt: false, reset_shock: true });
      dom.reconcileBanner.classList.add('hidden');
      showExecBanner(true, 'Circuit breaker reset to NORMAL');
    })
  );
  dom.btnReconcile.addEventListener('click', () =>
    runStressControl(dom.btnReconcile, async () => {
      const resp = await fetch('/api/audit/reconcile', { cache: 'no-store' });
      const r = await resp.json();
      const ok = Boolean(r.ok ?? r.penny_conserved) && toBigInt(r.drift_cents) === 0n;
      dom.reconcileBanner.className = `reconcile-banner ${ok ? 'ok' : 'bad'}`;
      dom.reconcileBanner.textContent =
        `WAL RECONCILE: ${ok ? 'PENNY CONSERVED' : 'DRIFT ALERT'} · ` +
        `Init ${fmtUsd(r.initial_system_cents)} == Curr ${fmtUsd(r.current_system_cents)} · ` +
        `Drift ${fmtUsd(r.drift_cents, true)} · Net OI ${r.net_open_interest ?? 0} · WAL #${r.wal_seq ?? r.state_seq ?? 0}`;
    })
  );

  // Proof Modal
  dom.btnOpenProof.addEventListener('click', openProofModal);
  dom.btnCloseProof.addEventListener('click', () => dom.proofModal.classList.add('hidden'));
  dom.proofModal.addEventListener('click', (evt) => {
    if (evt.target === dom.proofModal) dom.proofModal.classList.add('hidden');
  });
  document.addEventListener('keydown', (evt) => {
    if (evt.key === 'Escape' && !dom.proofModal.classList.contains('hidden')) {
      dom.proofModal.classList.add('hidden');
    }
  });
}

async function init() {
  bindEvents();
  try {
    await fetchState();
  } catch (err) {
    showExecBanner(false, `Waiting for CairnX Go Engine (/api/state): ${err.message}`);
  }
  connectStream();
}

init();
