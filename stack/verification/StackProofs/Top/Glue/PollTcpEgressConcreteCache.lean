import StackProofs.Top.Glue.PollTcpTurnLiveOutcome
import StackProofs.Top.Glue.PollEgressSocketReplay
import StackProofs.Top.Glue.PollLowerPrepare
import StackProofs.Top.Glue.PollCachedGuardsCache
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestDeferredLoop

/-! Exact lower-quiet discharge (`LowerQuietSettled`) and concrete
`PrefixSockets` / `TcpDueCacheOk` / `LiveEgressPoint` preservation across
`single_row_idle_wake`, `egress_done` (including fixed-clock deferred-mask
analysis), and quiet-pair writebacks. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (chainPrepare ipLayer linkTakes)
open StackEffect.Tx (ipMem)
open StackGlue (tcpLayer udpLayer)
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

abbrev ConcreteSocketsReady (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (state : State) : Prop :=
  PrefixSockets tcp udp state.ifaceState.stack.last_now state.sockets

/-! ## Section 1: Exact lower-quiet discharge -/

/-- Settled lower-layer idle state at `s.last_now`: `needs_link_drain` and
`needs_ip_drain` are false, `link_due` matches `min due arp_due`, and the Link
and path-MTU IP clocks are already settled at `s.last_now` so neither layer
mutates during `chainPrepare`. -/
structure LowerQuietSettled (s : Stack R MB) : Prop where
  linkDue : s.link_due.val = min s.link.due.val s.link.arp_due.val
  needsLinkFalse : tx.Stack.needs_link_drain s = ok false
  needsIpFalse : tx.Stack.needs_ip_drain s = ok false
  linkClockSettled : s.link.now = Machines.callNow s.last_now
  ipClockLe : s.ip.host.now.val ≤ s.last_now.val
  ipPmtuSettled :
    (s.ip.host.has_pmtu4 = true ∨ s.ip.host.has_pmtu6 = true) →
    (Machines.callNow s.last_now).val ≤ s.ip.host.now.val

private theorem advancedLink_eq_self (s : Stack R MB)
    (hClock : s.link.now = Machines.callNow s.last_now) :
    LinkEffect.advancedLink s.link s.last_now = s.link := by
  unfold LinkEffect.advancedLink LinkEffect.advancedNow
  have hNotGt : ¬ (Machines.callNow s.last_now > s.link.now) := by rw [hClock]; exact lt_irrefl _
  simp only [hNotGt, ↓reduceIte]

private theorem path_mtu_clock_eq_self (s : Stack R MB)
    (hPmtu : (s.ip.host.has_pmtu4 = true ∨ s.ip.host.has_pmtu6 = true) →
      (Machines.callNow s.last_now).val ≤ s.ip.host.now.val) :
    fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s.ip.host s.last_now = ok s.ip.host := by
  rw [IpLayerPmtu.path_mtu_clock_eq]
  by_cases hOr : (s.ip.host.has_pmtu4 || s.ip.host.has_pmtu6) = true
  · simp only [hOr, ↓reduceIte]
    unfold fictionet_layer_ip.Host.tick
    rw [Machines.call_time_eq, Std.bind_ok]
    have hLe := hPmtu (Bool.or_eq_true _ _ |>.mp hOr)
    have hNotGt : ¬ (Machines.callNow s.last_now > s.ip.host.now) := by
      intro hGt; have : s.ip.host.now.val < (Machines.callNow s.last_now).val := hGt; omega
    simp only [hNotGt, ↓reduceIte, Std.bind_ok]; rfl
  · simp only [hOr, Bool.false_eq_true, ↓reduceIte]

/-- A settled Link and a fixed-point IP prepare give the exact quiet lower
receipt at this scheduler point. -/
theorem exactLowerQuiet_of_settled_link {pt : Point}
    (linkDue : pt.concrete.ifaceState.stack.link_due.val =
      min pt.concrete.ifaceState.stack.link.due.val pt.concrete.ifaceState.stack.link.arp_due.val)
    (linkIdle : tx.Stack.needs_link_drain pt.concrete.ifaceState.stack = ok false)
    (linkSettled : pt.concrete.ifaceState.stack.link.now = Machines.callNow pt.concrete.ifaceState.stack.last_now)
    (ipClock : pt.concrete.ifaceState.stack.ip.host.now.val ≤ pt.concrete.ifaceState.stack.last_now.val)
    (ipIdle : (ipLayer R MB).prepare pt.concrete.ifaceState.stack.ip pt.concrete.ifaceState.stack.last_now =
      ok (none, pt.concrete.ifaceState.stack.ip)) :
    ∃ networkPending,
      chainPrepare R MB
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip,
        networkPending⟩) := by
  let s := pt.concrete.ifaceState.stack
  have hLinkClockLe : s.link.now.val ≤ s.last_now.val := by
    rw [linkSettled, Machines.callNow_val]; exact Nat.min_le_left _ _
  have hLinkIdle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, s.link) := by
    have hSkip := StackDriven.Prepare.link_prepare_when_stack_skips s linkIdle linkDue hLinkClockLe
    rwa [advancedLink_eq_self s linkSettled] at hSkip
  exact ⟨.Nothing, (prepare_lower_both_idle s s.link s.ip pt.control.networkPending
    linkDue hLinkClockLe ipClock hLinkIdle ipIdle).2⟩

/-- Discharge `TcpEgressTurnSpec.exactLowerQuiet` whenever `LowerQuietSettled` holds. -/
theorem exactLowerQuiet_of_settled {pt : Point}
    (settled : LowerQuietSettled pt.concrete.ifaceState.stack) :
    ∃ networkPending,
      chainPrepare R MB
        (joinedView pt.concrete.ifaceState pt.concrete.sockets pt.control).lower
        pt.concrete.ifaceState.stack.last_now =
      ok (none, ⟨pt.concrete.ifaceState.stack.link, pt.concrete.ifaceState.stack.ip,
        networkPending⟩) := by
  let s := pt.concrete.ifaceState.stack
  have hIpIdle : (ipLayer R MB).prepare s.ip s.last_now = ok (none, s.ip) := by
    have hSkip := ip_prepare_when_stack_skips s settled.needsIpFalse settled.ipClockLe
    rw [path_mtu_clock_eq_self s settled.ipPmtuSettled, Std.bind_ok] at hSkip; exact hSkip
  exact exactLowerQuiet_of_settled_link settled.linkDue settled.needsLinkFalse
    settled.linkClockSettled settled.ipClockLe hIpIdle

/-! ## Section 2: Concrete `PrefixSockets`, `TcpDueCacheOk`, and `LiveEgressPoint` preservation -/

private theorem clear_deferred_keeps_prefixUdp
    (udpRowsLaw : RowsLawful UdpRows) {named : Usize}
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    (ready : PrefixUdp Udp named u)
    (cleared : fictionet_layer_udp.Udp.clear_deferred Udp u = ok u') :
    PrefixUdp Udp named u' := by
  have rows : UdpLayerSim.RowsOk UdpRows := by
    obtain ⟨read, write, past, noneBack⟩ := udpRowsLaw
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨read, write⟩, past, noneBack⟩
  obtain ⟨n, counted⟩ := ready.readable
  obtain ⟨_, clear⟩ := UdpLayerSim.clear_deferred_loop_spec Udp rows n n.val 0#usize u.rows
    (by simp) (by simp) counted
  unfold fictionet_layer_udp.Udp.clear_deferred at cleared
  rw [counted, Std.bind_ok, clear.loop, Std.bind_ok] at cleared
  cases Library.ok_inj cleared
  refine ⟨⟨n, clear.row_count⟩, ?_⟩
  intro n' read noneNamed i sock hi present
  cases Library.ok_inj (clear.row_count.symm.trans read)
  have atRow := clear.after i (by simp) hi
  obtain ⟨o, _, old, _⟩ := udpRowsLaw.1 u.rows i
  cases o with
  | none => cases Library.ok_inj ((atRow.1 old).symm.trans present)
  | some prev =>
    cases Option.some.inj (Library.ok_inj ((atRow.2 prev old).symm.trans present))
    exact ready.empty _ counted noneNamed i prev hi old

/-- An idle `Udp.prepare` returning `none` can only clear deferred flags and
reset `chosen`; it preserves `PrefixUdp` unconditionally under `RowsLawful`. -/
theorem prefixUdp_of_prepare_none
    (udpRowsLaw : RowsLawful UdpRows) {named : Usize}
    {u idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {tick : U64}
    (ready : PrefixUdp Udp named u)
    (prep : (udpLayer Udp).prepare u tick = ok (none, idleUdp)) :
    PrefixUdp Udp named idleUdp := by
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    Udp u tick = ok (none, idleUdp) at prep
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    at prep
  cases hErr : u.send_error with
  | some _ =>
    simp only [hErr] at prep; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj prep)
    exact ⟨ready.readable, ready.empty⟩
  | none =>
    simp only [hErr] at prep
    obtain ⟨⟨u1, oAt⟩, hSel, hTail⟩ := Library.bind_ok_inv prep
    have hReady1 : PrefixUdp Udp named u1 := by
      split at hSel
      · obtain ⟨_, _, hEq⟩ := Library.bind_ok_inv hSel
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hEq); exact ready
      · obtain ⟨⟨_, u2⟩, hMaybe, hEq⟩ := Library.bind_ok_inv hSel
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hEq)
        unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at hMaybe
        split at hMaybe
        · obtain ⟨uClr, hClr, hMaybe⟩ := Library.bind_ok_inv hMaybe
          obtain ⟨_, _, hEq2⟩ := Library.bind_ok_inv hMaybe
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hEq2)
          exact clear_deferred_keeps_prefixUdp udpRowsLaw ready hClr
        · obtain ⟨_, _, hEq2⟩ := Library.bind_ok_inv hMaybe
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hEq2); exact ready
    cases oAt with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail); exact ⟨hReady1.readable, hReady1.empty⟩
    | some _ =>
      obtain ⟨oFirst, _, hTail⟩ := Library.bind_ok_inv hTail
      cases oFirst with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail); exact ⟨hReady1.readable, hReady1.empty⟩
      | some _ =>
        obtain ⟨bUnspec, _, hTail⟩ := Library.bind_ok_inv hTail
        cases bUnspec with
        | true =>
          simp only [↓reduceIte] at hTail; unfold fictionet_layer_udp.Udp.prepare_unspecified at hTail
          obtain ⟨bSendU, _, hTail⟩ := Library.bind_ok_inv hTail
          cases bSendU with
          | true =>
            simp only [↓reduceIte] at hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            cases (Prod.mk.inj (Library.ok_inj hTail)).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hTail
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail); exact ⟨hReady1.readable, hReady1.empty⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hTail
          obtain ⟨bSend, _, hTail⟩ := Library.bind_ok_inv hTail
          cases bSend with
          | true =>
            simp only [↓reduceIte] at hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            cases (Prod.mk.inj (Library.ok_inj hTail)).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hTail
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail); exact ⟨hReady1.readable, hReady1.empty⟩

private theorem tcpDueCacheOk_of_rowsAgree
    {ts : sockets.tcp.TcpSockets TM TE B G C O} {rows' : C} {tick : U64}
    (same : RowsAgree TcpRows ts.host.rows rows')
    (okCache : TcpDueCacheOk tcp ts tick) :
    TcpDueCacheOk tcp { ts with host := { ts.host with rows := rows' } } tick := by
  rcases okCache with hDue | ⟨hLt, hRes, hClk, hReason⟩
  · exact .inl hDue
  · refine .inr ⟨hLt, hRes, hClk, ?_⟩
    rcases hReason with
      ⟨wake, hFast, hNz, hEarly, hHostEarly⟩ | ⟨hEmpty, hOwed, hDef⟩ |
      ⟨count, hCount, hOwed, hDef, hQuiet⟩ | ⟨hDef, hClockDef, hClockLe, hOwedDef, count, hCount, hQuiet⟩
    · refine .inl ⟨wake, ?_, hNz, hEarly, hHostEarly⟩
      unfold fictionet_layer_tcp.Tcp.single_row_idle_wake at hFast ⊢
      simpa only [← same.count, ← same.row] using hFast
    · exact .inr (.inl ⟨same.count.symm.trans hEmpty, hOwed, hDef⟩)
    · refine .inr (.inr (.inl ⟨count, same.count.symm.trans hCount, hOwed, hDef, ?_⟩))
      intro i row hi hRead; exact hQuiet i row hi ((same.row i).trans hRead)
    · refine .inr (.inr (.inr ⟨hDef, hClockDef, hClockLe, hOwedDef, count,
        same.count.symm.trans hCount, ?_⟩))
      intro i row hi hRead; exact hQuiet i row hi ((same.row i).trans hRead)

/-- Writing a nonzero `single_row_idle_wake` tick into `tcp.due_at` preserves
`PrefixSockets` whenever the host has no reservation and its clock is at most `lastNow`. -/
theorem prefixSockets_of_single_row_idle_wake
    {lastNow wake : U64} {ss : Sockets}
    (live : PrefixSockets tcp udp lastNow ss)
    (fast : fictionet_layer_tcp.Tcp.single_row_idle_wake Tcp ss.tcp.host = ok wake)
    (nz : wake ≠ 0#u64) (noReservation : ss.tcp.host.prepared = .Nothing)
    (clockLe : ss.tcp.host.clock ≤ lastNow) :
    PrefixSockets tcp udp lastNow { ss with tcp := { ss.tcp with due_at := wake } } where
  cache := fun tick hTick _ =>
    tcp_due_cache_ok_of_single_row_idle_wake tcp fast nz noReservation
      (le_trans clockLe (show lastNow ≤ tick from hTick))
  ready := live.ready

/-- When `active = true`, `TcpSockets.egress_done` preserves `PrefixSockets` unconditionally. -/
theorem prefixSockets_of_egress_done_active
    {lastNow : U64} {ss : Sockets} {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (live : PrefixSockets tcp udp lastNow ss)
    (done : sockets.tcp.TcpSockets.egress_done tcp ss.tcp true = ok tcpDone) :
    PrefixSockets tcp udp lastNow { ss with tcp := tcpDone } := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  simp only [Bool.true_or, ↓reduceIte, ok.injEq] at done; subst tcpDone
  exact ⟨live.cache, live.ready⟩

private theorem u64_le_far_concrete (x : U64) : x ≤ fictionet_layer_tcp.seq.FAR := by
  have := fictionet_layer_tcp.seq.FAR_val; scalar_tac

/-- Deferred-mask `egress_done` analysis at the fixed egress clock `now`:
preserves `TcpDueCacheOk` at `now` via branch 4 of `TcpQuietReason` when
`deferred_mask ≠ 0` at `clock = deferred_at`, `clockAt now ≤ clock`,
`(deferred_mask &&& DEFERRED_ROWS) = 0`, any owed packet is marked in
`DEFERRED_OWED` below `FAR - 1`, and row `0` (if present) does not owe a
packet. (For future ticks `tick > now`, `earliest_deferred` can return
`FAR - 1` when `owed_len > 0`, so cache validity at `tick > now` genuinely
fails when `deferred_mask ≠ 0` and `owed_len > 0`.) -/
theorem tcp_due_cache_ok_of_egress_done_deferred_at_now
    {ts after : sockets.tcp.TcpSockets TM TE B G C O} {now : U64} {active : Bool}
    (prior : TcpDueCacheOk tcp ts now)
    (done : sockets.tcp.TcpSockets.egress_done tcp ts active = ok after)
    (noReservation : (active || ts.input) = false → ts.host.prepared = .Nothing)
    (clockLe : (active || ts.input) = false → ts.host.clock ≤ now)
    (deferred : (active || ts.input) = false → ts.host.deferred_mask ≠ 0#u8)
    (clockAtDef : (active || ts.input) = false → ts.host.clock = ts.host.deferred_at)
    (clockReached : (active || ts.input) = false → TcpLayerStepClock.clockAt now ≤ ts.host.clock)
    (noDeferredRows : (active || ts.input) = false →
      (ts.host.deferred_mask &&& fictionet_layer_tcp.DEFERRED_ROWS) = 0#u8)
    (owedDeferred : (active || ts.input) = false → ts.host.owed_len > 0#usize →
      (ts.host.deferred_mask &&& fictionet_layer_tcp.DEFERRED_OWED) ≠ 0#u8 ∧
      ts.host.clock.val < fictionet_layer_tcp.seq.FAR.val - 1)
    (rowQuiet : (active || ts.input) = false → ∀ row,
      (TcpRows).row ts.host.rows 0#usize = ok (some row) → row.owes = false) :
    TcpDueCacheOk tcp after now := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  by_cases hKeep : (active || ts.input) = true
  · simp only [hKeep, ↓reduceIte, ok.injEq] at done; subst after; exact prior
  · have hF : (active || ts.input) = false := by simpa using hKeep
    have hRes := noReservation hF; have hClkLe := clockLe hF
    have hDef := deferred hF; have hClkDef := clockAtDef hF
    have hClkReach := clockReached hF; have hNoDefRows := noDeferredRows hF
    have hOwedDef := owedDeferred hF; have hRowQ := rowQuiet hF
    simp only [hKeep, Bool.false_eq_true, ↓reduceIte] at done
    obtain ⟨tick, hQuiet, hRest⟩ := Library.bind_ok_inv done
    have hAfter : { ts with due_at := tick, input := false, touched := true } = after :=
      Library.ok_inj hRest
    subst hAfter
    by_cases hDue : tick ≤ now
    · exact .inl hDue
    · have hLt : now < tick := lt_of_not_ge hDue
      have hNz : tick ≠ 0#u64 := by
        intro h0; subst h0; exact (not_lt_of_ge (show (0#u64 : U64) ≤ now by scalar_tac)) hLt
      unfold sockets.tcp.TcpSockets.quiet_wake sockets.tcp.TcpSockets.rows
        fictionet_layer_tcp.Tcp.memory at hQuiet
      simp only [Std.bind_ok] at hQuiet
      obtain ⟨count, hCount, hQuiet⟩ := Library.bind_ok_inv hQuiet
      by_cases hLe1 : count ≤ 1#usize
      · simp only [hLe1, ↓reduceIte] at hQuiet
        rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq] at hQuiet
        have hNotOwedUnmarked :
            ((ts.host.owed_len > 0#usize) &&
              ((ts.host.deferred_mask &&& fictionet_layer_tcp.DEFERRED_OWED) = 0#u8)) = false := by
          cases hO : decide (ts.host.owed_len > 0#usize) with
          | false => simp
          | true => have hNe0 := (hOwedDef (by simpa using hO)).1; simp [hNe0]
        have hDefBne : (ts.host.deferred_mask != 0#u8) = true := by simpa using hDef
        simp only [lift, Std.bind_ok, hNotOwedUnmarked, Bool.false_eq_true, ↓reduceIte,
          hDefBne] at hQuiet
        rw [TcpEffect.Tcp.earliest_deferred_eq] at hQuiet
        have hClkEqBne : (ts.host.clock != ts.host.deferred_at) = false := by simp [hClkDef]
        obtain ⟨_, hSubFar, _⟩ := Library.ok_of_spec
          (U64.sub_spec (x := fictionet_layer_tcp.seq.FAR) (y := 1#u64)
            (by rw [fictionet_layer_tcp.seq.FAR_val]; decide))
        simp only [hClkEqBne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok,
          hNoDefRows, bne_self_eq_false, hSubFar] at hQuiet
        obtain ⟨_, _, hQuiet⟩ := Library.bind_ok_inv hQuiet
        obtain ⟨_, _, hQuiet⟩ := Library.bind_ok_inv hQuiet
        rw [hCount, Std.bind_ok] at hQuiet
        by_cases hZero : count = 0#usize
        · subst hZero
          refine .inr ⟨hLt, hRes, hClkLe,
            .inr (.inr (.inr ⟨hDef, hClkDef, hClkReach, hOwedDef, 0#usize, hCount, ?_⟩))⟩
          intro i _ hi _; exact (Nat.not_lt_zero i.val hi).elim
        · have hCountOne : count = 1#usize := by scalar_tac
          subst hCountOne
          rw [TcpEffect.Tcp.earliest_deferred_loop_eq] at hQuiet
          have hLt01 : (0#usize : Usize) < 1#usize := by decide
          simp only [hLt01, ↓reduceIte] at hQuiet
          obtain ⟨o, hRead0, hQuiet⟩ := Library.bind_ok_inv hQuiet
          refine .inr ⟨hLt, hRes, hClkLe,
            .inr (.inr (.inr ⟨hDef, hClkDef, hClkReach, hOwedDef, 1#usize, hCount, ?_⟩))⟩
          intro i row hi hRead
          have hi0 : i = 0#usize := by scalar_tac
          subst hi0
          have hSome : o = some row := Library.ok_inj (hRead0.symm.trans hRead); subst hSome
          have hNotOwes : row.owes = false := hRowQ row hRead
          obtain ⟨oneV, hAdd01, _⟩ := Library.ok_of_spec
            (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
          have hOneEq : oneV = 1#usize := UScalar.eq_of_val_eq (by scalar_tac); subst hOneEq
          simp only [hNotOwes, Bool.false_eq_true, ↓reduceIte] at hQuiet
          have hRowWake : (if row.incarnation.timers.wake < fictionet_layer_tcp.seq.FAR
              then ok row.incarnation.timers.wake
              else ok fictionet_layer_tcp.seq.FAR : Result U64) =
              ok row.incarnation.timers.wake := by
            by_cases hLtF : row.incarnation.timers.wake < fictionet_layer_tcp.seq.FAR
            · simp only [hLtF, ↓reduceIte]
            · simp only [hLtF, ↓reduceIte]
              have hLe := u64_le_far_concrete row.incarnation.timers.wake
              have hEq : row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR :=
                UScalar.eq_of_val_eq (by
                  have : ¬ (row.incarnation.timers.wake.val < fictionet_layer_tcp.seq.FAR.val) := hLtF
                  change row.incarnation.timers.wake.val ≤ fictionet_layer_tcp.seq.FAR.val at hLe
                  omega)
              rw [hEq]
          rw [hRowWake, Std.bind_ok, hAdd01, Std.bind_ok,
            TcpEffect.Tcp.earliest_deferred_loop_eq] at hQuiet
          have hNotLt11 : ¬ ((1#usize : Usize) < 1#usize) := lt_irrefl _
          simp only [hNotLt11, ↓reduceIte] at hQuiet
          have hTickLe : tick ≤ row.incarnation.timers.wake := by
            split at hQuiet
            · rename_i hCond
              rw [(Bool.and_eq_true _ _ |>.mp hCond |>.2 |> of_decide_eq_true)]
              exact u64_le_far_concrete tick
            · obtain ⟨_, hDiv, _⟩ := Library.ok_of_spec
                (U64.div_spec (x := fictionet_layer_tcp.seq.FAR) (y := 2#u64) (by decide))
              simp only [hDiv, Std.bind_ok] at hQuiet
              split at hQuiet
              · rename_i hCond2
                rw [(Bool.and_eq_true _ _ |>.mp hCond2 |>.1 |> of_decide_eq_true)]
                exact u64_le_far_concrete tick
              · rw [Library.ok_inj hQuiet]
          exact ⟨hNotOwes, lt_of_le_of_lt hClkLe (lt_of_lt_of_le hLt hTickLe)⟩
      · simp only [hLe1, ↓reduceIte, ok.injEq] at hQuiet; exact (hNz hQuiet.symm).elim

/-- Unified fixed-clock `TcpDueCacheOk` preservation for `TcpSockets.egress_done`,
covering both `deferred_mask = 0` and the `DEFERRED_OWED` / non-`DEFERRED_ROWS`
deferred branch at `now`. -/
theorem tcp_due_cache_ok_of_egress_done_at_now
    {ts after : sockets.tcp.TcpSockets TM TE B G C O} {now : U64} {active : Bool}
    (prior : TcpDueCacheOk tcp ts now)
    (done : sockets.tcp.TcpSockets.egress_done tcp ts active = ok after)
    (noReservation : (active || ts.input) = false → ts.host.prepared = .Nothing)
    (clockLe : (active || ts.input) = false → ts.host.clock ≤ now)
    (rowQuiet : (active || ts.input) = false → ∀ row,
      (TcpRows).row ts.host.rows 0#usize = ok (some row) → row.owes = false)
    (deferredOk : (active || ts.input) = false → ts.host.deferred_mask ≠ 0#u8 →
      ts.host.clock = ts.host.deferred_at ∧
      TcpLayerStepClock.clockAt now ≤ ts.host.clock ∧
      (ts.host.deferred_mask &&& fictionet_layer_tcp.DEFERRED_ROWS) = 0#u8 ∧
      (ts.host.owed_len > 0#usize →
        (ts.host.deferred_mask &&& fictionet_layer_tcp.DEFERRED_OWED) ≠ 0#u8 ∧
        ts.host.clock.val < fictionet_layer_tcp.seq.FAR.val - 1)) :
    TcpDueCacheOk tcp after now := by
  by_cases hKeep : (active || ts.input) = true
  · unfold sockets.tcp.TcpSockets.egress_done at done
    simp only [hKeep, ↓reduceIte, ok.injEq] at done; subst after; exact prior
  · have hF : (active || ts.input) = false := by simpa using hKeep
    by_cases hDef : ts.host.deferred_mask = 0#u8
    · exact tcp_due_cache_ok_of_egress_done tcp prior done
        (noReservation hF) (clockLe hF) (fun h => ⟨hDef, rowQuiet h⟩)
    · exact tcp_due_cache_ok_of_egress_done_deferred_at_now prior done noReservation clockLe
        (fun _ => hDef) (fun h => (deferredOk h hDef).1) (fun h => (deferredOk h hDef).2.1)
        (fun h => (deferredOk h hDef).2.2.1) (fun h => (deferredOk h hDef).2.2.2) rowQuiet

/-- `PrefixSockets` preservation across `TcpSockets.egress_done` for all `tick ≥ lastNow`. -/
theorem prefixSockets_of_egress_done
    {lastNow : U64} {ss : Sockets} {active : Bool}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (live : PrefixSockets tcp udp lastNow ss)
    (done : sockets.tcp.TcpSockets.egress_done tcp ss.tcp active = ok tcpDone)
    (noReservation : (active || ss.tcp.input) = false → ss.tcp.host.prepared = .Nothing)
    (clockLe : (active || ss.tcp.input) = false → ss.tcp.host.clock ≤ lastNow)
    (quietNonDeferred : (active || ss.tcp.input) = false →
      ss.tcp.host.deferred_mask = 0#u8 ∧
      ∀ row, (TcpRows).row ss.tcp.host.rows 0#usize = ok (some row) → row.owes = false) :
    PrefixSockets tcp udp lastNow { ss with tcp := tcpDone } where
  cache := fun tick hTick hMax => by
    by_cases hKeep : (active || ss.tcp.input) = true
    · unfold sockets.tcp.TcpSockets.egress_done at done
      simp only [hKeep, ↓reduceIte, ok.injEq] at done; subst tcpDone
      exact live.cache tick hTick hMax
    · have hF : (active || ss.tcp.input) = false := by simpa using hKeep
      exact tcp_due_cache_ok_of_egress_done tcp (live.cache tick hTick hMax) done
        (noReservation hF) (le_trans (clockLe hF) (show lastNow ≤ tick from hTick))
        quietNonDeferred
  ready := live.ready

/-- Quiet-pair writeback preservation for `PrefixSockets`: TCP cache transfers
unconditionally across `(tcpLayer Tcp).prepare ... = ok (none, idleTcp)` via
`tcp_quiet_reason_prepare_none_related`, and UDP transfers via
`prefixUdp_of_prepare_none` + `sameUdpCount`. -/
theorem prefixSockets_of_quiet_pair
    (tcpRowsLaw : RowsLawful TcpRows) (udpRowsLaw : RowsLawful UdpRows)
    {lastNow : U64} {preSocks readySocks : Sockets}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (preReady : PrefixUdp Udp preSocks.udp.count preSocks.udp.udp)
    (readyLive : PrefixSockets tcp udp lastNow readySocks)
    (sameUdpCount : readySocks.udp.count = preSocks.udp.count)
    (tcpIdle : (tcpLayer Tcp).prepare readySocks.tcp.host lastNow = ok (none, idleTcp))
    (udpIdle : (udpLayer Udp).prepare preSocks.udp.udp lastNow = ok (none, idleUdp)) :
    PrefixSockets tcp udp lastNow
      { readySocks with
        tcp := { readySocks.tcp with host := idleTcp },
        udp := { readySocks.udp with udp := idleUdp } } where
  cache := fun tick hTick hMax => by
    by_cases hDue : readySocks.tcp.due_at ≤ lastNow
    · exact .inl (le_trans hDue (show lastNow ≤ tick from hTick))
    · have hLastMax : lastNow ≤ facade.MAX_INSTANT_MS :=
        le_trans (show lastNow ≤ tick from hTick) hMax
      rcases readyLive.cache lastNow (Nat.le_refl _) hLastMax with hLe | ⟨_, hRes, _, hReason⟩
      · exact (hDue hLe).elim
      · obtain ⟨writtenRows, hPrep, hAgree⟩ := tcp_quiet_reason_prepare_none_related
          Tcp tcpRowsLaw (Machines.Storage.RowsAgree.refl TcpRows readySocks.tcp.host.rows) hRes hReason
        have hIdleEq : idleTcp = { readySocks.tcp.host with rows := writtenRows } :=
          (Prod.mk.inj (Library.ok_inj (tcpIdle.symm.trans hPrep))).2
        rw [hIdleEq]
        exact tcpDueCacheOk_of_rowsAgree hAgree (readyLive.cache tick hTick hMax)
  ready := by rw [sameUdpCount]; exact prefixUdp_of_prepare_none udpRowsLaw preReady udpIdle

/-- `LiveTcpWakeInv` lift onto `LiveEgressPoint tcp (ConcreteSocketsReady tcp udp)`. -/
theorem liveEgressPoint_wakeInv
    {pt : Point} {wake : U64}
    (live : LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt)
    (fast : fictionet_layer_tcp.Tcp.single_row_idle_wake Tcp pt.concrete.sockets.tcp.host = ok wake)
    (nz : wake ≠ 0#u64) (noReservation : pt.concrete.sockets.tcp.host.prepared = .Nothing)
    (clockLe : pt.concrete.sockets.tcp.host.clock ≤ pt.concrete.ifaceState.stack.last_now) :
    LiveEgressPoint tcp (ConcreteSocketsReady tcp udp)
      { pt with concrete := { pt.concrete with sockets := { pt.concrete.sockets with
        tcp := { pt.concrete.sockets.tcp with due_at := wake } } } } :=
  ⟨tcp_due_at_keeps_relatedByRows wake live.1,
    prefixSockets_of_single_row_idle_wake live.2 fast nz noReservation clockLe⟩

/-- `LiveTcpDoneInv` lift onto `LiveEgressPoint tcp (ConcreteSocketsReady tcp udp)`. -/
theorem liveEgressPoint_doneInv
    {pt : Point} {active : Bool} {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (live : LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt)
    (done : sockets.tcp.TcpSockets.egress_done tcp pt.concrete.sockets.tcp active = ok tcpDone)
    (noReservation : (active || pt.concrete.sockets.tcp.input) = false →
      pt.concrete.sockets.tcp.host.prepared = .Nothing)
    (clockLe : (active || pt.concrete.sockets.tcp.input) = false →
      pt.concrete.sockets.tcp.host.clock ≤ pt.concrete.ifaceState.stack.last_now)
    (quietNonDeferred : (active || pt.concrete.sockets.tcp.input) = false →
      pt.concrete.sockets.tcp.host.deferred_mask = 0#u8 ∧
      ∀ row, (TcpRows).row pt.concrete.sockets.tcp.host.rows 0#usize = ok (some row) →
        row.owes = false) :
    LiveEgressPoint tcp (ConcreteSocketsReady tcp udp)
      { pt with concrete := { pt.concrete with sockets := { pt.concrete.sockets with
        tcp := tcpDone } } } :=
  ⟨(egress_done_keeps_relatedByRows_point live.1 done).2,
    prefixSockets_of_egress_done live.2 done noReservation clockLe quietNonDeferred⟩

/-- `invQuietPair` lift onto `LiveEgressPoint tcp (ConcreteSocketsReady tcp udp)`. -/
theorem liveEgressPoint_invQuietPair
    (tcpRowsLaw : RowsLawful TcpRows) (udpRowsLaw : RowsLawful UdpRows)
    {pre readyPt : Point}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {networkPending' : layer.Pending (Frame U32)} {joined : Layers}
    (preLive : LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pre)
    (readyLive : LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) readyPt)
    (sameUdpCount : readyPt.concrete.sockets.udp.count = pre.concrete.sockets.udp.count)
    (tcpIdle : (tcpLayer Tcp).prepare readyPt.concrete.sockets.tcp.host
      readyPt.concrete.ifaceState.stack.last_now = ok (none, idleTcp))
    (udpIdle : (udpLayer Udp).prepare pre.concrete.sockets.udp.udp
      readyPt.concrete.ifaceState.stack.last_now = ok (none, idleUdp))
    (rel' : RelatedByRows TcpRows readyPt.concrete.ifaceState
      { readyPt.concrete.sockets with
        tcp := { readyPt.concrete.sockets.tcp with host := idleTcp },
        udp := { readyPt.concrete.sockets.udp with udp := idleUdp } }
      { pre.control with networkPending := networkPending', transportPending := .Nothing }
      joined) :
    LiveEgressPoint tcp (ConcreteSocketsReady tcp udp)
      ⟨{ readyPt.concrete with sockets :=
          { readyPt.concrete.sockets with
            tcp := { readyPt.concrete.sockets.tcp with host := idleTcp },
            udp := { readyPt.concrete.sockets.udp with udp := idleUdp } } },
       { pre.control with networkPending := networkPending', transportPending := .Nothing },
       joined⟩ :=
  ⟨rel', prefixSockets_of_quiet_pair tcpRowsLaw udpRowsLaw
      preLive.2.ready readyLive.2 sameUdpCount tcpIdle udpIdle⟩

/-- An active native TCP step preserves the socket facts with the existing due cache. -/
theorem PrefixSockets.tcp_step_active
    {driver : device.Device D} {now : time.Instant} {isIp : Bool} {went : iface.Went}
    {before after : State}
    (rows : RowsLawful TcpRows)
    (live : PrefixSockets tcp udp before.ifaceState.stack.last_now before.sockets)
    (legal : before.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.ifaceState now
      before.dev before.sockets = ok (went, after.toTuple)) :
    PrefixSockets tcp udp after.ifaceState.stack.last_now after.sockets := by
  have due : before.sockets.tcp.due_at ≤ before.ifaceState.stack.last_now := by
    rcases live.cache _ (Nat.le_refl _) legal with due | ⟨_, reservation, _, quiet⟩
    · exact due
    · obtain ⟨_, idle, _⟩ := tcp_quiet_reason_prepare_none_related _ rows
        (Machines.Storage.RowsAgree.refl _ _) reservation quiet
      have nothing := tcp_step_nothing_eq driver tcp udp isIp before.ifaceState before.sockets
        now before.dev _ idle
      exact (active (congrArg Prod.fst (Library.ok_inj (step.symm.trans nothing)))).elim
  obtain ⟨⟨udpSame, clock⟩, _, dueAt⟩ := tcp_step_schedule_frame isIp driver tcp udp step
  refine ⟨?_, udpSame.symm ▸ live.ready⟩
  intro tick later _
  rw [clock] at later
  exact Or.inl (dueAt.symm ▸ Nat.le_trans due later)

/-- A matched active TCP step gives both the row relation and the socket
facts at the exact point returned by the device operation. -/
theorem liveEgressPoint_of_tcp_step_active
    {driver : device.Device D} {now : time.Instant} {isIp : Bool} {went : iface.Went}
    {before : Point} {ready after : State} {control : Control} {joined : Layers} {ops : List (FrameOp D)}
    (rows : RowsLawful TcpRows)
    (live : ConcreteSocketsReady tcp udp ready)
    (legal : ready.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple))
    (matched : TurnStepJoinedByRows driver tcp udp now
      before.concrete.ifaceState before.concrete.dev before.concrete.sockets before.control before.joined
      went ops after.ifaceState after.dev after.sockets control joined) :
    LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) ⟨after, control, joined⟩ :=
  ⟨matched.post_related, PrefixSockets.tcp_step_active rows live legal active step⟩

#print axioms PrefixSockets.tcp_step_active
#print axioms liveEgressPoint_of_tcp_step_active
#print axioms exactLowerQuiet_of_settled
#print axioms exactLowerQuiet_of_settled_link
#print axioms prefixUdp_of_prepare_none
#print axioms prefixSockets_of_single_row_idle_wake
#print axioms prefixSockets_of_egress_done_active
#print axioms tcp_due_cache_ok_of_egress_done_deferred_at_now
#print axioms tcp_due_cache_ok_of_egress_done_at_now
#print axioms prefixSockets_of_egress_done
#print axioms prefixSockets_of_quiet_pair
#print axioms liveEgressPoint_wakeInv
#print axioms liveEgressPoint_doneInv
#print axioms liveEgressPoint_invQuietPair

end StackGlue.Poll
