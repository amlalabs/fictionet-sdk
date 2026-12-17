import StackProofs.Top.Glue.PollNativeLowerDrainCache
import StackProofs.Top.Glue.PollNativeTransportSentCache
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv

/-! Native poll-clock IPv6 route-cache freshness across every transport header
read site (`tx_ip_header`, `prepare_udp_eth_unit`, and `Ip.want` after `Later`)
and every `tcp_step` / `udp_step` outcome. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)
open Machines

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-! ## Section 1: Combined poll-clock readiness and native header read sites -/

/-- Complete stack readiness at the reached cursor after a continuing lower
drain: native lower readiness, strict `< U64.max` clock bound, and fresh IPv6
route cache at the current poll clock. -/
structure IpPollClockReady (s : Stack R MB) : Prop where
  lowerReady : LowerStackReady s
  clockBound : s.last_now.val < U64.max
  cacheFresh : IpLast6FreshAtPollClock s

theorem IpPollClockReady.toLast6Fresh {s : Stack R MB} (h : IpPollClockReady s) :
    Last6Fresh (liveRoutes6 s.ip) s.ip := by
  intro hne hsome
  rcases h.cacheFresh.2 hne with hnone | hlt
  · exact (hsome hnone).elim
  · exact hlt

theorem IpPollClockReady.hostNowEq {s : Stack R MB} (h : IpPollClockReady s) :
    liveRoutes6 s.ip ≠ [] → s.ip.host.now.val = callTime s.last_now :=
  h.cacheFresh.1

theorem IpPollClockReady.hostNowVal {s : Stack R MB} (h : IpPollClockReady s)
    (hne : liveRoutes6 s.ip ≠ []) : s.ip.host.now.val = s.last_now.val := by
  rw [h.cacheFresh.1 hne, callTime_eq_val_of_lt_max h.clockBound]

theorem IpPollClockReady.withTurn {s : Stack R MB} (h : IpPollClockReady s) (t : layer.Turn) :
    IpPollClockReady { s with turn := t } where
  lowerReady := ⟨h.lowerReady.linkDue, h.lowerReady.linkClock, h.lowerReady.ipClock⟩
  clockBound := h.clockBound
  cacheFresh := h.cacheFresh

/-- Pairing `lower_drain_run_continues_last6_fresh` with `lower_drain_keeps_ready`
yields the complete reached cursor fact for any continuing `LowerDrain`. -/
theorem IpPollClockReady.of_lower_drain_run_true
    {driver : device.Device D} {now : time.Instant}
    {s out : Stack R MB} {dev outDev : D} {changed continues marked : Bool}
    (run : LowerDrain driver now s dev changed out outDev continues marked)
    (ready : LowerStackReady s) (clockBound : s.last_now.val < U64.max)
    (continuesRun : continues = true) :
    out.last_now = s.last_now ∧ IpPollClockReady out := by
  obtain ⟨hr, _⟩ := lower_drain_keeps_ready run ready
  obtain ⟨hclock, hfresh⟩ := lower_drain_run_continues_last6_fresh run ready clockBound continuesRun
  exact ⟨hclock, ⟨hr, by rw [hclock]; exact clockBound, hfresh⟩⟩

/-- Pairing `lower_drain_continues_last6_fresh` with `lower_drain_keeps_ready`
yields the complete reached cursor fact for `InterfaceOf.lower_drain = ok (true, ...)`. -/
theorem IpPollClockReady.of_lower_drain_true
    {driver : device.Device D} {now : time.Instant}
    {s out : iface.InterfaceOf R MB} {dev outDev : D} {changed marked : Bool}
    (run : iface.egress.InterfaceOf.lower_drain driver s now dev changed =
      ok (true, out, outDev, marked))
    (ready : LowerStackReady s.stack) (clockBound : s.stack.last_now.val < U64.max) :
    out.stack.last_now = s.stack.last_now ∧ IpPollClockReady out.stack := by
  obtain ⟨hr, _⟩ := lower_drain_keeps_ready (lower_drain_to_run run) ready
  obtain ⟨hclock, hfresh⟩ := lower_drain_continues_last6_fresh run ready clockBound
  exact ⟨hclock, ⟨hr, by rw [hclock]; exact clockBound, hfresh⟩⟩

/-- A lower step returning `.Nothing` establishes `IpPollClockReady` at the same
poll clock. -/
theorem IpPollClockReady.of_lower_step_nothing
    {driver : device.Device D} {now : time.Instant}
    {s next : Stack R MB} {dev nextDev : D}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Nothing, next, nextDev))
    (ready : LowerStackReady s) (clockBound : s.last_now.val < U64.max) :
    next.last_now = s.last_now ∧ IpPollClockReady next := by
  obtain ⟨hr, _⟩ := lower_step_keeps_ready step ready
  obtain ⟨hclock, hfresh⟩ := lower_step_nothing_last6_fresh
    (by rw [callTime_eq_val_of_lt_max clockBound]; exact ready.ipClock) step
  exact ⟨hclock, ⟨hr, by rw [hclock]; exact clockBound, hfresh⟩⟩

/-- Every native production call site that reads `Host.header_for` during
transport egress. -/
inductive NativeHeaderReadKind where
  | txIpHeaderTcpIp
  | txIpHeaderTcpEth
  | txIpHeaderUdpIp
  | udpEthHeader
  | ipWantAfterLater

/-- Exact record of a reached native `Host.header_for` read during egress:
the call site, the actual stack and poll clock at that call, the request and
raw `Host.header_for` answer, and `IpPollClockReady` at that stack. -/
structure NativeHeaderReadSite (R MB : Usize) where
  kind : NativeHeaderReadKind
  stack : Stack R MB
  pollClock : U64
  request : IpSend U32 Unit
  answer : layer.Sending (Frame U32) SendRefusal
  clockEq : stack.last_now = pollClock
  ready : IpPollClockReady stack
  headerEq : Host.header_for (ipMem R MB) stack.ip.host request = ok answer
  udpEthLayerEq : kind = .udpEthHeader →
    (ipLayer R MB).header stack.ip request = ok (answer, stack.ip)
  wantLaterEq : kind = .ipWantAfterLater → answer = .Later

theorem NativeHeaderReadSite.last6Fresh (site : NativeHeaderReadSite R MB) :
    Last6Fresh (liveRoutes6 site.stack.ip) site.stack.ip :=
  site.ready.toLast6Fresh

private def mkTxReadSite (kind : NativeHeaderReadKind)
    (hNotUdp : kind ≠ .udpEthHeader) (hNotWant : kind ≠ .ipWantAfterLater)
    {st : Stack R MB} (t : layer.Turn) (ready : IpPollClockReady st)
    {req : IpSend U32 Unit} {ans : layer.Sending (Frame U32) SendRefusal}
    (hHdr : Host.header_for (ipMem R MB) st.ip.host req = ok ans) :
    NativeHeaderReadSite R MB :=
  ⟨kind, { st with turn := t }, st.last_now, req, ans, rfl, ready.withTurn t, hHdr,
    fun hc => (hNotUdp hc).elim, fun hc => (hNotWant hc).elim⟩

private def mkWantReadSite {st : Stack R MB} (ready : IpPollClockReady st)
    {req : IpSend U32 Unit}
    (hHdr : Host.header_for (ipMem R MB) st.ip.host req = ok .Later) :
    NativeHeaderReadSite R MB :=
  ⟨.ipWantAfterLater, st, st.last_now, req, .Later, rfl, ready, hHdr,
    fun hc => (by cases hc), fun _ => rfl⟩

/-! ## Section 2: Helper leaf lemmas (`tx_ip_header`, `Ip.want`, Ethernet deferral) -/

private theorem ipSend_with_unit_options (req : IpSend U32 Unit) :
    { req with options := () } = req := by
  cases req with
  | mk _ _ _ _ _ _ opts => cases opts; rfl

private theorem tx_ip_header_read {s : Stack R MB} {req : IpSend U32 Unit}
    {ans : layer.Sending (Frame U32) SendRefusal}
    (h : tx.Stack.tx_ip_header s req = ok ans) :
    ∃ rawAns,
      Host.header_for (ipMem R MB) s.ip.host req = ok rawAns ∧
      (ans = .Later → rawAns = .Later) := by
  unfold tx.Stack.tx_ip_header at h
  obtain ⟨carried, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨rawAns, hHdr, h⟩ := Library.bind_ok_inv h
  rw [ipSend_with_unit_options] at hHdr
  refine ⟨rawAns, hHdr, ?_⟩
  cases carried with
  | true =>
    simp only [↓reduceIte, ok.injEq] at h
    exact fun hLater => h.trans hLater
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases rawAns with
    | Now _ => simp only [bind_ok, ↓reduceIte, ok.injEq] at h; intro hL; rw [← h] at hL; cases hL
    | Later => intro _; rfl
    | Never _ =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      intro hL; rw [← h] at hL; cases hL

/-- `Ip.want` reads `Host.header_for` at the exact incoming `ip.host` and leaves
the host clock, live IPv6 routes, and IPv6 route-cache fields unchanged. -/
theorem ip_want_keeps_cache_fields
    {ip ip' : StackDriven.IpState R MB} {now : U64} {req : IpSend U32 Unit}
    (hw : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      (ipMem R MB) ip now req = ok ip') :
    (∃ ans, Host.header_for (ipMem R MB) ip.host req = ok ans) ∧
    ip'.host.now = ip.host.now ∧ ip'.host.routes6 = ip.host.routes6 ∧
    ip'.host.routes6_len = ip.host.routes6_len ∧
    ip'.host.last6 = ip.host.last6 ∧ ip'.host.last6_until = ip.host.last6_until := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at hw
  obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw
  obtain ⟨ans, hHdr, hw⟩ := Library.bind_ok_inv hw
  refine ⟨⟨ans, hHdr⟩, ?_⟩
  pop hw
  split at hw
  · pop hw
    cases hsrc : req.source with
    | V4 _ =>
      rw [hsrc] at hw
      cases hdst : req.destination with
      | V4 _ =>
        rw [hdst] at hw; pop hw; pop hw; pop hw
        obtain ⟨⟨_, _, _⟩, -, hw⟩ := Library.bind_ok_inv hw
        simp only [Std.uncurry_apply_pair] at hw
        split at hw
        · cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · pop hw; split at hw
          · pop hw; cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | V6 _ =>
        rw [hdst] at hw; pop hw; split at hw
        · pop hw; cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | V6 _ =>
      rw [hsrc] at hw; pop hw; split at hw
      · pop hw; cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ipPollClockReady_after_want {s : Stack R MB} {ip' : StackDriven.IpState R MB}
    {now : U64} {req : IpSend U32 Unit} (t : layer.Turn)
    (ready : IpPollClockReady s)
    (hw : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      (ipMem R MB) s.ip now req = ok ip') :
    IpPollClockReady { s with ip := ip', turn := t } := by
  obtain ⟨_, hNow, hR6, hR6Len, hLast6, hLast6U⟩ := ip_want_keeps_cache_fields hw
  have hRoutes : liveRoutes6 ip' = liveRoutes6 s.ip := by
    rw [liveRoutes6, liveRoutes6, hR6, hR6Len]
  refine
    { lowerReady := ⟨ready.lowerReady.linkDue, ready.lowerReady.linkClock,
        by rw [hNow]; exact ready.lowerReady.ipClock⟩
      clockBound := ready.clockBound
      cacheFresh := ⟨fun hne => by rw [hNow]; exact ready.cacheFresh.1 (hRoutes ▸ hne),
        fun hne => by
          rcases ready.cacheFresh.2 (hRoutes ▸ hne) with hnone | hlt
          · exact Or.inl (by rw [hLast6]; exact hnone)
          · exact Or.inr (by rw [hNow, hLast6U]; exact hlt)⟩ }

private theorem ipPollClockReady_of_same_ip {s st' : Stack R MB}
    (ready : IpPollClockReady s) (hLower : LowerStackReady st')
    (hIp : st'.ip = s.ip) (hNow : st'.last_now = s.last_now) :
    IpPollClockReady st' :=
  ⟨hLower, by rw [hNow]; exact ready.clockBound,
    by unfold IpLast6FreshAtPollClock; rw [hIp, hNow]; exact ready.cacheFresh⟩

private theorem defer_tcp_eth_keeps_ip_and_clock
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {req : Frame U32}
    (h : tx.Stack.defer_tcp_eth tcpMem st t now req = ok (st', t')) :
    st'.ip = st.ip ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.defer_tcp_eth at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; cases (Library.ok_pair_inj h).1
  rw [StackEffect.sync_link_due_eq] at hsync; split at hsync <;> (cases Library.ok_inj hsync; exact ⟨rfl, rfl⟩)

private theorem prepare_udp_unresolved_eth_keeps_ip_and_clock
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64} {req : Frame U32}
    (h : tx.Stack.prepare_udp_unresolved_eth udpMem st u now req = ok (st', u')) :
    st'.ip = st.ip ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.prepare_udp_unresolved_eth at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; cases (Library.ok_pair_inj h).1
  rw [StackEffect.sync_link_due_eq] at hsync; split at hsync <;> (cases Library.ok_inj hsync; exact ⟨rfl, rfl⟩)

/-! ## Section 3: Exact read sites and clock freshness for all 4 prepares -/

/-- `tx.Stack.prepare_tcp_ip` records its exact `tx_ip_header` read site (and
the subsequent `Ip.want` read site on `Sending.Later`) at `st.last_now`, and
preserves `IpPollClockReady` and `last_now`. -/
theorem prepare_tcp_ip_header_sites
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (h : tx.Stack.prepare_tcp_ip tcpMem st t = ok (step, st', t'))
    (ready : IpPollClockReady st) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = st.last_now) ∧
      (step = .None → reads = []) ∧
      (∀ plan, step = .Emit plan → st'.ip = st.ip) ∧
      st'.last_now = st.last_now ∧
      IpPollClockReady st' := by
  unfold tx.Stack.prepare_tcp_ip at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨[], by simp, fun _ => rfl, fun _ hc => (by cases hc), rfl, ready⟩
  | some unit =>
    obtain ⟨ans, hTx, h⟩ := Library.bind_ok_inv h
    obtain ⟨rawAns, hHdr, hLater⟩ := tx_ip_header_read hTx
    let read1 := mkTxReadSite .txIpHeaderTcpIp (by intro impossible; cases impossible) (by intro impossible; cases impossible) .First ready hHdr
    cases ans with
    | Now _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨[read1], by simp [read1, mkTxReadSite], fun hc => (by cases hc),
        fun _ _ => rfl, rfl, ready.withTurn .First⟩
    | Later =>
      obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
      let read2 := mkWantReadSite ready (by rw [← hLater rfl]; exact hHdr)
      exact ⟨[read1, read2], by simp [read1, read2, mkTxReadSite, mkWantReadSite],
        fun hc => (by cases hc), fun _ hc => (by cases hc), rfl,
        ipPollClockReady_after_want .Second ready hw⟩
    | Never _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨[read1], by simp [read1, mkTxReadSite], fun hc => (by cases hc),
        fun _ hc => (by cases hc), rfl, ready.withTurn .Second⟩

/-- `tx.Stack.prepare_tcp_eth` records its exact `tx_ip_header` read site (and
the subsequent `Ip.want` read site on `Sending.Later`) at `st.last_now`, and
preserves `IpPollClockReady` and `last_now` across all `SendTo` outcomes. -/
theorem prepare_tcp_eth_header_sites
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (h : tx.Stack.prepare_tcp_eth tcpMem st t = ok (step, st', t'))
    (ready : IpPollClockReady st) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = st.last_now) ∧
      (step = .None → reads = []) ∧
      (∀ plan, step = .Emit plan → st'.ip = st.ip) ∧
      st'.last_now = st.last_now ∧
      IpPollClockReady st' := by
  have hReadyOut := prepare_tcp_eth_keeps_ready tcpMem h ready.lowerReady
  unfold tx.Stack.prepare_tcp_eth at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨[], by simp, fun _ => rfl, fun _ hc => (by cases hc), rfl, ready⟩
  | some unit =>
    obtain ⟨ans, hTx, h⟩ := Library.bind_ok_inv h
    obtain ⟨rawAns, hHdr, hLater⟩ := tx_ip_header_read hTx
    let read1 := mkTxReadSite .txIpHeaderTcpEth (by intro impossible; cases impossible) (by intro impossible; cases impossible) .First ready hHdr
    cases ans with
    | Now _ =>
      obtain ⟨⟨stTo, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases stTo with
      | Now _ =>
        iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h <;> (
          simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
          exact ⟨[read1], by simp [read1, mkTxReadSite], fun hc => (by cases hc), fun _ _ => rfl, rfl,
            ipPollClockReady_of_same_ip ready hReadyOut.1 rfl rfl⟩)
      | Later =>
        obtain ⟨⟨_, _⟩, hdef, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
        obtain ⟨hIpEq, hNowEq⟩ := defer_tcp_eth_keeps_ip_and_clock tcpMem hdef
        exact ⟨[read1], by simp [read1, mkTxReadSite], fun hc => (by cases hc),
          fun _ hc => (by cases hc), hNowEq, ipPollClockReady_of_same_ip ready hReadyOut.1 hIpEq hNowEq⟩
      | Never _ =>
        iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨[read1], by simp [read1, mkTxReadSite], fun hc => (by cases hc),
          fun _ hc => (by cases hc), rfl, ipPollClockReady_of_same_ip ready hReadyOut.1 rfl rfl⟩
    | Later =>
      obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
      let read2 := mkWantReadSite ready (by rw [← hLater rfl]; exact hHdr)
      exact ⟨[read1, read2], by simp [read1, read2, mkTxReadSite, mkWantReadSite],
        fun hc => (by cases hc), fun _ hc => (by cases hc), rfl,
        ipPollClockReady_after_want .Second ready hw⟩
    | Never _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨[read1], by simp [read1, mkTxReadSite], fun hc => (by cases hc),
        fun _ hc => (by cases hc), rfl, ready.withTurn .Second⟩

/-- `tx.Stack.prepare_udp_ip` records its exact `tx_ip_header` read site (and
the subsequent `Ip.want` read site on `Sending.Later`) at `st.last_now`, and
preserves `IpPollClockReady` and `last_now`. -/
theorem prepare_udp_ip_header_sites
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpIpStep}
    (h : tx.Stack.prepare_udp_ip udpMem st u = ok (step, st', u'))
    (ready : IpPollClockReady st) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = st.last_now) ∧
      (step = .None → reads = []) ∧
      (∀ plan, step = .Emit plan → st'.ip = st.ip) ∧
      st'.last_now = st.last_now ∧
      IpPollClockReady st' := by
  unfold tx.Stack.prepare_udp_ip at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨[], by simp, fun _ => rfl, fun _ hc => (by cases hc), rfl, ready⟩
  | some unit =>
    obtain ⟨ans, hTx, h⟩ := Library.bind_ok_inv h
    obtain ⟨rawAns, hHdr, hLater⟩ := tx_ip_header_read hTx
    let read1 := mkTxReadSite .txIpHeaderUdpIp (by intro impossible; cases impossible) (by intro impossible; cases impossible) .Second ready hHdr
    cases ans with
    | Now _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨[read1], by simp [read1, mkTxReadSite], fun hc => (by cases hc),
        fun _ _ => rfl, rfl, ready.withTurn .Second⟩
    | Later =>
      obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
      let read2 := mkWantReadSite ready (by rw [← hLater rfl]; exact hHdr)
      exact ⟨[read1, read2], by simp [read1, read2, mkTxReadSite, mkWantReadSite],
        fun hc => (by cases hc), fun _ hc => (by cases hc), rfl,
        ipPollClockReady_after_want .First ready hw⟩
    | Never _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨[read1], by simp [read1, mkTxReadSite], fun hc => (by cases hc),
        fun _ hc => (by cases hc), rfl, ready.withTurn .First⟩

/-- `tx.Stack.prepare_udp_eth_unit` directly calls `(ipLayer R MB).header` (not
`tx_ip_header`), and on `Sending.Later` calls `Ip.want` on the same IP state.
Records both exact native read sites at `st.last_now` and preserves
`IpPollClockReady` and `last_now`. -/
theorem prepare_udp_eth_unit_header_sites
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {unit : layer.Header (IpSend U32 Unit)} {step : tx.UdpEthStep}
    (h : tx.Stack.prepare_udp_eth_unit udpMem st u st.last_now unit = ok (step, st', u'))
    (ready : IpPollClockReady st) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = st.last_now) ∧
      (step ≠ .None) ∧
      (∀ plan, step = .Emit plan → st'.ip = st.ip) ∧
      st'.last_now = st.last_now ∧
      IpPollClockReady st' := by
  unfold tx.Stack.prepare_udp_eth_unit at h
  obtain ⟨⟨ans, ip0⟩, hLayerHdr, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hHdrRaw : Host.header_for (ipMem R MB) st.ip.host unit.requested = ok ans ∧ ip0 = st.ip := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at hLayerHdr
    obtain ⟨_, h0, h1⟩ := Library.bind_ok_inv hLayerHdr
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1; exact ⟨h0, rfl⟩
  obtain ⟨hHdr, rfl⟩ := hHdrRaw
  let read1 : NativeHeaderReadSite R MB :=
    ⟨.udpEthHeader, st, st.last_now, unit.requested, ans, rfl, ready, hHdr,
      fun _ => hLayerHdr, fun hc => (by cases hc)⟩
  cases ans with
  | Now _ =>
    obtain ⟨⟨stTo, l⟩, hto, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨hld, hla⟩ := send_to_keeps_due hto
    have hLowerL : LowerStackReady { st with link := l } :=
      ⟨by simpa [StackDueOk, hld, hla] using ready.lowerReady.linkDue,
       by rw [link_send_to_keeps_now hto]; exact ready.lowerReady.linkClock, ready.lowerReady.ipClock⟩
    cases stTo with
    | Now _ =>
      iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h <;> (
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨[read1], by simp [read1], (by intro impossible; cases impossible), fun _ _ => rfl, rfl,
          ipPollClockReady_of_same_ip ready hLowerL rfl rfl⟩)
    | Later =>
      obtain ⟨⟨_, _⟩, hdef, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
      obtain ⟨hLower1, _⟩ := prepare_udp_unresolved_eth_keeps_ready udpMem hdef hLowerL le_rfl
      obtain ⟨hIpEq, hNowEq⟩ := prepare_udp_unresolved_eth_keeps_ip_and_clock udpMem hdef
      exact ⟨[read1], by simp [read1], (by intro impossible; cases impossible), fun _ hc => (by cases hc), hNowEq,
        ipPollClockReady_of_same_ip ready hLower1 hIpEq hNowEq⟩
    | Never _ =>
      iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨[read1], by simp [read1], (by intro impossible; cases impossible), fun _ hc => (by cases hc), rfl,
        ipPollClockReady_of_same_ip ready ⟨hLowerL.linkDue, hLowerL.linkClock, hLowerL.ipClock⟩ rfl rfl⟩
  | Later =>
    obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
    let read2 := mkWantReadSite ready hHdr
    exact ⟨[read1, read2], by simp [read1, read2, mkWantReadSite], (by intro impossible; cases impossible),
      fun _ hc => (by cases hc), rfl, ipPollClockReady_after_want .First ready hw⟩
  | Never _ =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨[read1], by simp [read1], (by intro impossible; cases impossible), fun _ hc => (by cases hc), rfl, ready.withTurn .First⟩

/-- `tx.Stack.prepare_udp_eth` records its exact `prepare_udp_eth_unit` header
read site (and `Ip.want` after `Later`) at `st.last_now`, and preserves
`IpPollClockReady` and `last_now`. -/
theorem prepare_udp_eth_header_sites
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpEthStep}
    (h : tx.Stack.prepare_udp_eth udpMem st u = ok (step, st', u'))
    (ready : IpPollClockReady st) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = st.last_now) ∧
      (step = .None → reads = []) ∧
      (∀ plan, step = .Emit plan → st'.ip = st.ip) ∧
      st'.last_now = st.last_now ∧
      IpPollClockReady st' := by
  unfold tx.Stack.prepare_udp_eth at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨[], by simp, fun _ => rfl, fun _ hc => (by cases hc), rfl, ready⟩
  | some unit =>
    obtain ⟨reads, hClock, hNe, hEmit, hNow, hReady⟩ :=
      prepare_udp_eth_unit_header_sites udpMem (st := { st with turn := .Second })
        h (ready.withTurn .Second)
    exact ⟨reads, hClock, fun hNone => (hNe hNone).elim, hEmit, hNow, hReady⟩

/-! ## Section 4: Complete `tcp_step` and `udp_step` theorems (all 4 `Went` outcomes) -/

private theorem send_tcp_ip_false_stack {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.IpPlan} {ts : time.Instant} {dev dev' : D}
    (h : iface.egress.InterfaceOf.send_tcp_ip driver tcp udp st set plan ts dev = ok (false, st', set', dev')) :
    st' = st := by
  unfold iface.egress.InterfaceOf.send_tcp_ip at h
  obtain ⟨⟨obuf, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases obuf with
  | none => exact (Prod.mk.inj (Prod.mk.inj (Library.ok_inj h)).2).1.symm
  | some _ =>
    obtain ⟨⟨_, _, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; cases (Library.ok_pair_inj h).1

private theorem send_tcp_eth_false_stack {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {ts : time.Instant} {dev dev' : D}
    (h : iface.egress.InterfaceOf.send_tcp_eth driver tcp udp st set plan ts dev = ok (false, st', set', dev')) :
    st' = st := by
  unfold iface.egress.InterfaceOf.send_tcp_eth at h
  obtain ⟨⟨obuf, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases obuf with
  | none => exact (Prod.mk.inj (Prod.mk.inj (Library.ok_inj h)).2).1.symm
  | some _ =>
    obtain ⟨⟨_, _, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; cases (Library.ok_pair_inj h).1

private theorem send_udp_ip_false_stack {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.IpPlan} {ts : time.Instant} {dev dev' : D}
    (h : iface.egress.InterfaceOf.send_udp_ip driver tcp udp st set plan ts dev = ok (false, st', set', dev')) :
    st' = st := by
  unfold iface.egress.InterfaceOf.send_udp_ip at h
  obtain ⟨⟨obuf, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases obuf with
  | none => exact (Prod.mk.inj (Prod.mk.inj (Library.ok_inj h)).2).1.symm
  | some _ =>
    obtain ⟨⟨_, _, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; cases (Library.ok_pair_inj h).1

private theorem send_udp_eth_false_stack {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {ts : time.Instant} {dev dev' : D}
    (h : iface.egress.InterfaceOf.send_udp_eth driver tcp udp st set plan ts dev = ok (false, st', set', dev')) :
    st' = st := by
  unfold iface.egress.InterfaceOf.send_udp_eth at h
  obtain ⟨⟨obuf, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases obuf with
  | none => exact (Prod.mk.inj (Prod.mk.inj (Library.ok_inj h)).2).1.symm
  | some _ =>
    obtain ⟨⟨_, _, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; cases (Library.ok_pair_inj h).1

private theorem ipPollClockReady_of_sent {s s' : Stack R MB}
    (ready : IpPollClockReady s) (hLower : LowerStackReady s') (hNow : s'.last_now = s.last_now)
    (hClock' : liveRoutes6 s'.ip ≠ [] → callTime s'.last_now = s'.ip.host.now.val)
    (hFresh' : IpSendLast6Fresh (liveRoutes6 s'.ip) s'.ip) : IpPollClockReady s' :=
  ⟨hLower, by rw [hNow]; exact ready.clockBound, ⟨fun h => (hClock' h).symm, hFresh'⟩⟩

/-- Every `InterfaceOf.tcp_step` (on bare IP or Ethernet, across all 4 `Went`
outcomes `.Nothing`, `.Retry`, `.Full`, `.Sent`) records every reached native
header read site at `s.stack.last_now` (with `reads = []` on `.Nothing`) and
preserves `last_now` and `IpPollClockReady`. -/
theorem tcp_step_header_sites_and_clock_fresh
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set'))
    (ready : IpPollClockReady s.stack) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = s.stack.last_now) ∧
      (went = .Nothing → reads = []) ∧
      s'.stack.last_now = s.stack.last_now ∧
      IpPollClockReady s'.stack := by
  have hStep := step
  have hKeepLower := tcp_step_keeps_ready isIp driver tcp udp step ready.lowerReady
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
    obtain ⟨reads, hReads, hNone, _, hNow1, hReady1⟩ :=
      prepare_tcp_ip_header_sites tcp.fictionet_layer_tcpmemoryMemoryInst hprep ready
    cases tis with
    | None => obtain ⟨rfl, rfl, -, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨reads, hReads, fun _ => hNone rfl, hNow1, hReady1⟩
    | Retry => obtain ⟨rfl, rfl, -, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨reads, hReads, fun hc => (by cases hc), hNow1, hReady1⟩
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
      cases sent with
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step; obtain ⟨rfl, -, -, -⟩ := step
        obtain ⟨hNow, _, hClock', hFresh'⟩ := tcp_step_sent_preserves_native_last6Fresh
          (fun h => (ready.cacheFresh.1 h).symm) ready.cacheFresh.2 hStep
        exact ⟨reads, hReads, fun hc => (by cases hc), hNow, ipPollClockReady_of_sent ready hKeepLower.1 hNow hClock' hFresh'⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, -, -⟩ := step; rw [send_tcp_ip_false_stack hsend]
        exact ⟨reads, hReads, fun hc => (by cases hc), hNow1, hReady1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
    obtain ⟨reads, hReads, hNone, _, hNow1, hReady1⟩ :=
      prepare_tcp_eth_header_sites tcp.fictionet_layer_tcpmemoryMemoryInst hprep ready
    cases tes with
    | None => obtain ⟨rfl, rfl, -, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨reads, hReads, fun _ => hNone rfl, hNow1, hReady1⟩
    | Retry => obtain ⟨rfl, rfl, -, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨reads, hReads, fun hc => (by cases hc), hNow1, hReady1⟩
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
      cases sent with
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step; obtain ⟨rfl, -, -, -⟩ := step
        obtain ⟨hNow, _, hClock', hFresh'⟩ := tcp_step_sent_preserves_native_last6Fresh
          (fun h => (ready.cacheFresh.1 h).symm) ready.cacheFresh.2 hStep
        exact ⟨reads, hReads, fun hc => (by cases hc), hNow, ipPollClockReady_of_sent ready hKeepLower.1 hNow hClock' hFresh'⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, -, -⟩ := step; rw [send_tcp_eth_false_stack hsend]
        exact ⟨reads, hReads, fun hc => (by cases hc), hNow1, hReady1⟩

/-- Every `InterfaceOf.udp_step` (on bare IP or Ethernet, including
`prepare_udp_eth_unit` and `Ip.want` after `Later`, across all 4 `Went`
outcomes) records every reached native header read site at `s.stack.last_now`
(with `reads = []` on `.Nothing`) and preserves `last_now` and
`IpPollClockReady`. -/
theorem udp_step_header_sites_and_clock_fresh
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set'))
    (ready : IpPollClockReady s.stack) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = s.stack.last_now) ∧
      (went = .Nothing → reads = []) ∧
      s'.stack.last_now = s.stack.last_now ∧
      IpPollClockReady s'.stack := by
  have hStep := step
  have hKeepLower := udp_step_keeps_ready isIp driver tcp udp step ready.lowerReady
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
    obtain ⟨reads, hReads, hNone, _, hNow1, hReady1⟩ :=
      prepare_udp_ip_header_sites udp.fictionet_layer_udpmemoryMemoryInst hprep ready
    cases uis with
    | None => obtain ⟨rfl, rfl, -, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨reads, hReads, fun _ => hNone rfl, hNow1, hReady1⟩
    | Retry => obtain ⟨rfl, rfl, -, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨reads, hReads, fun hc => (by cases hc), hNow1, hReady1⟩
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
      cases sent with
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step; obtain ⟨rfl, -, -, -⟩ := step
        obtain ⟨hNow, _, hClock', hFresh'⟩ := udp_step_sent_preserves_native_last6Fresh
          (fun h => (ready.cacheFresh.1 h).symm) ready.cacheFresh.2 hStep
        exact ⟨reads, hReads, fun hc => (by cases hc), hNow, ipPollClockReady_of_sent ready hKeepLower.1 hNow hClock' hFresh'⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, -, -⟩ := step; rw [send_udp_ip_false_stack hsend]
        exact ⟨reads, hReads, fun hc => (by cases hc), hNow1, hReady1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
    obtain ⟨reads, hReads, hNone, _, hNow1, hReady1⟩ :=
      prepare_udp_eth_header_sites udp.fictionet_layer_udpmemoryMemoryInst hprep ready
    cases ues with
    | None => obtain ⟨rfl, rfl, -, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨reads, hReads, fun _ => hNone rfl, hNow1, hReady1⟩
    | Retry => obtain ⟨rfl, rfl, -, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨reads, hReads, fun hc => (by cases hc), hNow1, hReady1⟩
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
      cases sent with
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step; obtain ⟨rfl, -, -, -⟩ := step
        obtain ⟨hNow, _, hClock', hFresh'⟩ := udp_step_sent_preserves_native_last6Fresh
          (fun h => (ready.cacheFresh.1 h).symm) ready.cacheFresh.2 hStep
        exact ⟨reads, hReads, fun hc => (by cases hc), hNow, ipPollClockReady_of_sent ready hKeepLower.1 hNow hClock' hFresh'⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, -, -⟩ := step; rw [send_udp_eth_false_stack hsend]
        exact ⟨reads, hReads, fun hc => (by cases hc), hNow1, hReady1⟩

#print axioms IpPollClockReady.of_lower_drain_run_true
#print axioms IpPollClockReady.of_lower_drain_true
#print axioms IpPollClockReady.of_lower_step_nothing
#print axioms ip_want_keeps_cache_fields
#print axioms prepare_tcp_ip_header_sites
#print axioms prepare_tcp_eth_header_sites
#print axioms prepare_udp_ip_header_sites
#print axioms prepare_udp_eth_unit_header_sites
#print axioms prepare_udp_eth_header_sites
#print axioms tcp_step_header_sites_and_clock_fresh
#print axioms udp_step_header_sites_and_clock_fresh

end StackGlue.Poll
