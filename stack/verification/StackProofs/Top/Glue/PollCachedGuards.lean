import StackProofs.Top.Glue.PollCachedGuardsCache
import StackProofs.Top.Glue.PollEgressRound
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTurnLive
import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.PollWake
import StackProofs.Top.Glue.TransportIdle
import StackProofs.Effect.Stack.LastNow

/-! Scheduler-level eligibility, quiet-skip reachability, live-order cache hooks,
and closing wake invariants derived from the cached TCP/UDP guards. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ifacePrepare)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

section EgressEligibility

/-- `EgressQueueChoice` sets `tcpIdle = false` when `udpEmpty = true`, and
otherwise records `last_now < due_at`. -/
theorem egress_queue_choice_iff
    {tcp : sockets.TcpMemory TM TE B G C O}
    {start : State} {udpEmpty tcpIdle : Bool} :
    EgressQueueChoice tcp start udpEmpty tcpIdle ↔
      if udpEmpty then tcpIdle = false
      else tcpIdle = decide (start.ifaceState.stack.last_now < start.sockets.tcp.due_at) := by
  unfold EgressQueueChoice
  cases udpEmpty with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, StackEffect.last_now_eq,
      sockets.tcp.TcpSockets.egress_due]
    constructor
    · rintro ⟨tick, hTick, hDue⟩
      obtain rfl := Library.ok_inj hTick
      have hEq := Library.ok_inj hDue
      cases tcpIdle with
      | false =>
        simp only [Bool.not_false, decide_eq_true_eq] at hEq
        symm
        simp [not_lt_of_ge hEq]
      | true =>
        simp only [Bool.not_true, decide_eq_false_iff_not] at hEq
        symm
        simp [lt_of_not_ge hEq]
    · intro hIdle
      refine ⟨start.ifaceState.stack.last_now, rfl, ?_⟩
      congr 1
      cases tcpIdle with
      | false =>
        have hGe : start.ifaceState.stack.last_now ≥ start.sockets.tcp.due_at := by
          have : ¬ (start.ifaceState.stack.last_now < start.sockets.tcp.due_at) := by
            simpa using hIdle.symm
          exact le_of_not_gt this
        simp [hGe]
      | true =>
        have hLt : start.ifaceState.stack.last_now < start.sockets.tcp.due_at := by
          simpa using hIdle.symm
        simp [not_le_of_gt hLt]

/-- A `tcpIdle = true` queue choice implies UDP is active and TCP is before its
cached `due_at`. -/
theorem egress_queue_choice_tcp_idle
    {tcp : sockets.TcpMemory TM TE B G C O}
    {start : State} {udpEmpty tcpIdle : Bool}
    (choice : EgressQueueChoice tcp start udpEmpty tcpIdle)
    (idle : tcpIdle = true) :
    udpEmpty = false ∧ start.ifaceState.stack.last_now < start.sockets.tcp.due_at := by
  rw [egress_queue_choice_iff] at choice
  cases udpEmpty with
  | true =>
    simp [idle] at choice
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, idle] at choice
    exact ⟨rfl, by simpa using choice.symm⟩

/-- Exact characterization of the eligibility checks at the start of
`egressRound`. -/
theorem egress_round_eligibility_spec
    {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : State} {changed : Bool} {result : EgressAdvance State}
    (step : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok result) :
    let tick := s.ifaceState.stack.last_now
    let due : Bool := if tcpIdle then false else decide (tick ≥ s.sockets.tcp.due_at)
    let ready : State := { s with sockets := { s.sockets with tcp := { s.sockets.tcp with now := tick } } }
    ∃ waits : Bool,
      (due = false ↔ (tcpIdle = true ∨ tick < s.sockets.tcp.due_at)) ∧
      (waits = false →
        udpEmpty = true ∨ s.sockets.udp.udp.send_error.isSome = true ∨
        sockets.udp.UdpSockets.waiting udp s.sockets.udp = ok false) ∧
      (waits = true →
        udpEmpty = false ∧ s.sockets.udp.udp.send_error = none ∧
        sockets.udp.UdpSockets.waiting udp s.sockets.udp = ok true) ∧
      (due = false → waits = false → result = .stop ready (changed || StackEffect.owesNow s.ifaceState.stack)
        (.quiet (StackEffect.owesNow s.ifaceState.stack))) ∧
      ((due || waits) = true →
        ∃ went ifaceState dev socketSet marked,
          iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now ready.dev
            ready.sockets (due, waits) changed = ok (went, ifaceState, dev, socketSet, marked)) := by
  unfold egressRound egressRoundBody at step
  obtain ⟨tick, hTick, step⟩ := Library.bind_ok_inv step
  have hTickEq : tick = s.ifaceState.stack.last_now := (Library.ok_inj hTick).symm
  subst hTickEq
  obtain ⟨due', hDue, step⟩ := Library.bind_ok_inv step
  have hDueEq : due' = if tcpIdle then false else decide (s.ifaceState.stack.last_now ≥ s.sockets.tcp.due_at) := by
    cases tcpIdle with
    | true =>
      simp only [↓reduceIte, ok.injEq] at hDue
      exact hDue.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, sockets.tcp.TcpSockets.egress_due, ok.injEq] at hDue
      exact hDue.symm
  subst hDueEq
  obtain ⟨⟨udpState, waits⟩, hUdp, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  have hUdpFacts :
      udpState = s.sockets.udp ∧
      (waits = false →
        udpEmpty = true ∨ s.sockets.udp.udp.send_error.isSome = true ∨
        sockets.udp.UdpSockets.waiting udp s.sockets.udp = ok false) ∧
      (waits = true →
        udpEmpty = false ∧ s.sockets.udp.udp.send_error = none ∧
        sockets.udp.UdpSockets.waiting udp s.sockets.udp = ok true) := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hUdp
      obtain ⟨rfl, rfl⟩ := hUdp
      exact ⟨rfl, fun _ => .inl rfl, fun h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hUdp
      obtain ⟨waiting, hWait, hPair⟩ := Library.bind_ok_inv hUdp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPair)
      refine ⟨rfl, ?_, ?_⟩
      · intro hFalse
        cases hErr : s.sockets.udp.udp.send_error with
        | some _ => exact .inr (.inl (by simp))
        | none =>
          simp only [hErr, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hWait
          rw [hFalse] at hWait
          exact .inr (.inr hWait)
      · intro hTrue
        cases hErr : s.sockets.udp.udp.send_error with
        | some _ =>
          simp only [hErr, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte, ok.injEq] at hWait
          rw [← hWait] at hTrue
          cases hTrue
        | none =>
          simp only [hErr, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hWait
          rw [hTrue] at hWait
          exact ⟨rfl, rfl, hWait⟩
  obtain ⟨hUdpEq, hWaitsFalse, hWaitsTrue⟩ := hUdpFacts
  subst hUdpEq
  refine ⟨waits, ?_, hWaitsFalse, hWaitsTrue, ?_, ?_⟩
  · cases tcpIdle with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, false_or]
      exact ⟨fun h => lt_of_not_ge h, fun h => not_le_of_gt h⟩
  · intro hDueF hWaitsF
    simp only [hDueF, hWaitsF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ok.injEq] at step
    exact step.symm
  · intro hEn
    simp only [hEn, ↓reduceIte] at step
    obtain ⟨⟨went, ifaceState, dev, socketSet, marked⟩, hTurn, _⟩ := Library.bind_ok_inv step
    exact ⟨went, ifaceState, dev, socketSet, marked, hTurn⟩

/-- When both TCP and UDP are ineligible, `egressRound` stops without calling
`InterfaceOf.turn` and preserves `RelatedByRows`. -/
theorem egress_round_stop_both_skipped
    {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : State} {changed : Bool} {control : Control} {joined : Layers}
    (tcpNotDue : tcpIdle = true ∨ s.ifaceState.stack.last_now < s.sockets.tcp.due_at)
    (udpNotWaits : udpEmpty = true ∨ s.sockets.udp.udp.send_error.isSome = true ∨
      sockets.udp.UdpSockets.waiting udp s.sockets.udp = ok false)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s.ifaceState s.sockets control joined) :
    let ready : State :=
      { s with sockets := { s.sockets with tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } } }
    egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed =
      ok (.stop ready (changed || StackEffect.owesNow s.ifaceState.stack) (.quiet (StackEffect.owesNow s.ifaceState.stack))) ∧
    RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      ready.ifaceState ready.sockets control joined := by
  refine ⟨?_, related⟩
  unfold egressRound egressRoundBody
  have hDue : (if tcpIdle then ok false
      else sockets.tcp.TcpSockets.egress_due tcp
        { s.sockets.tcp with now := s.ifaceState.stack.last_now } s.ifaceState.stack.last_now) =
      ok false := by
    cases tcpIdle with
    | true => rfl
    | false =>
      rcases tcpNotDue with hImp | hLt
      · cases hImp
      · simp [sockets.tcp.TcpSockets.egress_due, not_le_of_gt hLt]
  have hUdp : (if udpEmpty then ok (s.sockets.udp, false)
      else do
        let waiting ← if core.option.Option.is_none s.sockets.udp.udp.send_error
          then sockets.udp.UdpSockets.waiting udp s.sockets.udp else ok false
        ok (s.sockets.udp, waiting)) = ok (s.sockets.udp, false) := by
    cases udpEmpty with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases udpNotWaits with hImp | hErr | hNotWait
      · cases hImp
      · cases hE : s.sockets.udp.udp.send_error with
        | none => simp [hE] at hErr
        | some _ => simp [core.option.Option.is_none]
      · cases hE : s.sockets.udp.udp.send_error with
        | none => simp [core.option.Option.is_none, hNotWait]
        | some _ => simp [core.option.Option.is_none]
  simp only [StackEffect.last_now_eq, Std.bind_ok, hDue, hUdp, uncurry_apply_pair, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]

/-- Row-seam version of `turn_both_skipped_eq`: when neither transport is
eligible, `InterfaceOf.turn` returns `Nothing` and preserves `RelatedByRows`. -/
theorem turn_both_skipped_by_rows
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ts : time.Instant} {dev : D}
    {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {joined : Layers} {changed : Bool}
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s set control joined) :
    iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev set (false, false) changed =
      ok (.Nothing, s, dev, set, changed) ∧
    RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s set control joined := by
  refine ⟨?_, related⟩
  have hDummy : Related s set control (joinedView s set control) := rfl
  exact (turn_both_skipped_eq isIp driver tcp udp s ts dev set control
    (joinedView s set control) changed hDummy).1

end EgressEligibility

section SkippedPrepareReachability

/-- Generalization of `prepare_after_skipped_tcp` from `single_row_idle_wake`
to any `TcpQuietReason`. -/
theorem prepare_after_quiet_tcp
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : iface.InterfaceOf R MB}
    {sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {joined : Layers}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {networkPending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (rowsLaw : RowsLawful tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (related : RelatedByRows tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before sockets control joined)
    (lowerIdle : chainPrepare R MB joined.lower before.stack.last_now =
      ok (none, ⟨after.stack.link, after.stack.ip, networkPending⟩))
    (turn : after.stack.turn = before.stack.turn)
    (noReservation : sockets.tcp.host.prepared = .Nothing)
    (reason : TcpQuietReason tcp sockets.tcp.host before.stack.last_now)
    (udpIdle : (udpLayer udp).prepare sockets.udp.udp before.stack.last_now = ok (none, nextUdp)) :
    ∃ next, ifacePrepare tcp udp R MB joined before.stack.last_now = ok (none, next) ∧
      RelatedByRows tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst after
        { sockets with udp := { sockets.udp with udp := nextUdp } }
        { control with networkPending, transportPending := .Nothing } next := by
  obtain ⟨writtenRows, tcpIdle, same⟩ :=
    tcp_quiet_reason_prepare_none_related tcp rowsLaw related.1 noReservation reason
  have lowerState : joined.lower = ⟨before.stack.link, before.stack.ip, control.networkPending⟩ :=
    congrArg (fun state : Layers => state.lower) related.2
  rw [lowerState] at lowerIdle
  have idle := (prepare_idle_transports_eq tcp udp before.stack
    { sockets.tcp.host with rows := joined.upper.first.rows }
    { sockets.tcp.host with rows := writtenRows }
    sockets.udp.udp nextUdp control.holder control.networkPending control.transportPending _
    lowerIdle tcpIdle udpIdle).2.2.2.2
  let next : Layers := ⟨⟨after.stack.link, after.stack.ip, networkPending⟩,
    ⟨{ sockets.tcp.host with rows := writtenRows }, fictionet_layer_tcp.PROTOCOL,
      nextUdp, fictionet_layer_udp.PROTOCOL, before.stack.turn, control.holder⟩, .Nothing⟩
  refine ⟨next, ?_, ⟨same, ?_⟩⟩
  · exact (congrArg (fun state => ifacePrepare tcp udp R MB state before.stack.last_now) related.2).trans idle
  · simp only [next, withTcpRows, joinedView, turn]

/-- Discharge `PollReach.skipped_tcp_prepare_reaches` directly from the cached
single-row TCP wake, clock/reservation invariants, and UDP quiet guard. -/
theorem skipped_tcp_prepare_reaches_of_cached_wake
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : Point} {initial : Layers}
    {Q A : Type} {api : Api Layers Q A} {udpCount : Usize}
    (rowsLaw : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRowsLaw : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (run : PollReach tcp udp api initial before.joined)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (lower : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before .Nothing none after)
    (afterRelated : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      after.concrete.ifaceState after.concrete.sockets after.control after.joined)
    (cachedWake : fictionet_layer_tcp.Tcp.single_row_idle_wake
      tcp.fictionet_layer_tcpmemoryMemoryInst before.concrete.sockets.tcp.host =
        ok before.concrete.sockets.tcp.due_at)
    (nonzero : before.concrete.sockets.tcp.due_at ≠ 0#u64)
    (early : before.concrete.ifaceState.stack.last_now < before.concrete.sockets.tcp.due_at)
    (clockLe : before.concrete.sockets.tcp.host.clock ≤ before.concrete.ifaceState.stack.last_now)
    (noReservation : before.concrete.sockets.tcp.host.prepared = .Nothing)
    (udpCountRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      before.concrete.sockets.udp.udp.rows = ok udpCount)
    (udpNoNamed : UdpNoNamedEmpty udp before.concrete.sockets.udp)
    (udpNoClear : before.concrete.sockets.udp.udp.deferred_at = core.num.U64.MAX ∨
      before.concrete.sockets.udp.udp.deferred_at = before.concrete.ifaceState.stack.last_now)
    (udpNotMay : before.concrete.sockets.udp.udp.send_error.isSome = true ∨
      sockets.udp.UdpSockets.waiting udp before.concrete.sockets.udp = ok false) :
    ∃ joined, PollReach tcp udp api initial joined ∧
      RelatedByRows
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        after.concrete.ifaceState
        { before.concrete.sockets with udp :=
          { before.concrete.sockets.udp with udp :=
            { before.concrete.sockets.udp.udp with chosen := core.num.Usize.MAX } } }
        { before.control with networkPending := after.control.networkPending, transportPending := .Nothing }
        joined :=
  skipped_tcp_prepare_reaches rowsLaw run related lower afterRelated cachedWake nonzero early
    (lt_of_le_of_lt clockLe early) noReservation
    (udp_prepare_none_of_not_waits udp udpRowsLaw udpCountRead udpNoNamed udpNoClear udpNotMay)

/-- General skipped-TCP reachability covering every `TcpDueCacheOk` source
(`single_row_idle_wake`, `egress_done`/`quiet_wake`, empty/all-quiet tables, and
deferred quiet tables) paired with any UDP quiet guard (including cached
`udp_quiet = true`). -/
theorem skipped_tcp_general_prepare_reaches
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : Point} {initial : Layers}
    {Q A : Type} {api : Api Layers Q A} {udpCount : Usize}
    (rowsLaw : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRowsLaw : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (run : PollReach tcp udp api initial before.joined)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (lower : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before .Nothing none after)
    (afterRelated : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      after.concrete.ifaceState after.concrete.sockets after.control after.joined)
    (tcpCache : TcpDueCacheOk tcp before.concrete.sockets.tcp before.concrete.ifaceState.stack.last_now)
    (early : before.concrete.ifaceState.stack.last_now < before.concrete.sockets.tcp.due_at)
    (udpCountRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      before.concrete.sockets.udp.udp.rows = ok udpCount)
    (udpNoNamed : UdpNoNamedEmpty udp before.concrete.sockets.udp)
    (udpNoClear : before.concrete.sockets.udp.udp.deferred_at = core.num.U64.MAX ∨
      before.concrete.sockets.udp.udp.deferred_at = before.concrete.ifaceState.stack.last_now)
    (udpQuiet : (before.concrete.sockets.udp_quiet = true ∧ UdpQuietCacheOk udp before.concrete.sockets) ∨
      before.concrete.sockets.udp.udp.send_error.isSome = true ∨
      sockets.udp.UdpSockets.waiting udp before.concrete.sockets.udp = ok false) :
    ∃ joined, PollReach tcp udp api initial joined ∧
      RelatedByRows
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        after.concrete.ifaceState
        { before.concrete.sockets with udp :=
          { before.concrete.sockets.udp with udp :=
            { before.concrete.sockets.udp.udp with chosen := core.num.Usize.MAX } } }
        { before.control with networkPending := after.control.networkPending, transportPending := .Nothing }
        joined := by
  rcases tcpCache with hDue | ⟨_, hNoRes, _, hReason⟩
  · exact (not_lt_of_ge hDue early).elim
  · have udpNotMay : before.concrete.sockets.udp.udp.send_error.isSome = true ∨
        sockets.udp.UdpSockets.waiting udp before.concrete.sockets.udp = ok false := by
      rcases udpQuiet with ⟨hFlag, hOk⟩ | hErr | hNotWait
      · exact .inr (hOk hFlag).2
      · exact .inl hErr
      · exact .inr hNotWait
    have udpIdle := udp_prepare_none_of_not_waits udp udpRowsLaw udpCountRead udpNoNamed
      udpNoClear udpNotMay
    cases lower with
    | idle _ prepare upper _ _ =>
      have nextLower : after.joined.lower = ⟨after.concrete.ifaceState.stack.link,
          after.concrete.ifaceState.stack.ip, after.control.networkPending⟩ :=
        congrArg (fun state : Layers => state.lower) afterRelated.2
      rw [nextLower] at prepare
      have firstTurn : before.joined.upper.turn = before.concrete.ifaceState.stack.turn :=
        congrArg (fun state : Layers => state.upper.turn) related.2
      have lastTurn : after.joined.upper.turn = after.concrete.ifaceState.stack.turn :=
        congrArg (fun state : Layers => state.upper.turn) afterRelated.2
      have turn := lastTurn.symm.trans
        ((congrArg (fun pair => pair.turn) upper).trans firstTurn)
      obtain ⟨joined, prepared, kept⟩ := prepare_after_quiet_tcp rowsLaw related prepare turn
        hNoRes hReason udpIdle
      exact ⟨joined, Machines.Calls.Reach.prepare run prepared, kept⟩

end SkippedPrepareReachability

section LiveOrderAndClosingWake

/-- Wrapper around `PollTurnLive.turn_to_live_order` that automatically
discharges the `wake` (`single_row_idle_wake`) and `done` (`egress_done`)
obligations for any base invariant independent of TCP cache metadata paired
with `TcpDueCacheRaw`. -/
theorem turn_to_live_order_with_cached_guards
    {isIp : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (baseInv : Point → Prop)
    (baseCacheIndep : ∀ (point : Point) (dueAt : U64) (input touched : Bool), baseInv point →
      baseInv { point with concrete := { point.concrete with sockets := { point.concrete.sockets with
        tcp := { point.concrete.sockets.tcp with due_at := dueAt, input := input, touched := touched } } } })
    (tcpStep : LiveTurnStep driver now tcp udp
      (fun p => baseInv p ∧ TcpDueCacheRaw tcp p.concrete.sockets.tcp p.concrete.ifaceState.stack.last_now)
      (fun s => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s.ifaceState now s.dev s.sockets))
    (udpStep : LiveTurnStep driver now tcp udp
      (fun p => baseInv p ∧ TcpDueCacheRaw tcp p.concrete.sockets.tcp p.concrete.ifaceState.stack.last_now)
      (fun s => iface.egress.InterfaceOf.udp_step isIp driver tcp udp s.ifaceState now s.dev s.sockets))
    {before : Point} {after : State} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (related : before.related)
    (live : baseInv before)
    (cache : TcpDueCacheRaw tcp before.concrete.sockets.tcp before.concrete.ifaceState.stack.last_now)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp before.concrete.ifaceState now
      before.concrete.dev before.concrete.sockets (tcpDue, udpMay) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    ∃ control joined ops,
      let out : Point := ⟨after, control, joined⟩
      TurnOrder driver now tcp udp isIp tcpDue udpMay before went ops out ∧
      out.related ∧ baseInv out ∧
      TcpDueCacheRaw tcp out.concrete.sockets.tcp out.concrete.ifaceState.stack.last_now ∧
      TxDeviceTrace driver now before.concrete.dev ops after.dev := by
  let inv : Point → Prop := fun p =>
    baseInv p ∧ TcpDueCacheRaw tcp p.concrete.sockets.tcp p.concrete.ifaceState.stack.last_now
  have wakeHook : ∀ (point : Point) tick, inv point →
      fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst
        point.concrete.sockets.tcp.host = ok tick → tick ≠ 0#u64 →
      inv { point with concrete := { point.concrete with sockets := { point.concrete.sockets with
        tcp := { point.concrete.sockets.tcp with due_at := tick } } } } := by
    intro point tick ⟨hBase, _⟩ hFast hNz
    refine ⟨?_, tcp_due_cache_raw_of_single_row_idle_wake tcp hFast hNz⟩
    exact baseCacheIndep point tick point.concrete.sockets.tcp.input
      point.concrete.sockets.tcp.touched hBase
  have doneHook : ∀ (point : Point) sent nextTcp, inv point →
      sockets.tcp.TcpSockets.egress_done tcp point.concrete.sockets.tcp sent = ok nextTcp →
      inv { point with concrete := { point.concrete with
        sockets := { point.concrete.sockets with tcp := nextTcp } } } := by
    intro point sent nextTcp ⟨hBase, hRaw⟩ hDone
    refine ⟨?_, tcp_due_cache_raw_of_egress_done tcp hRaw hDone⟩
    unfold sockets.tcp.TcpSockets.egress_done at hDone
    by_cases hKeep : (sent || point.concrete.sockets.tcp.input) = true
    · simp only [hKeep, ↓reduceIte, ok.injEq] at hDone
      subst nextTcp
      exact baseCacheIndep point point.concrete.sockets.tcp.due_at false true hBase
    · simp only [hKeep, Bool.false_eq_true, ↓reduceIte] at hDone
      obtain ⟨tick, _, hRest⟩ := Library.bind_ok_inv hDone
      have hEq := Library.ok_inj hRest
      subst nextTcp
      exact baseCacheIndep point tick false true hBase
  obtain ⟨control, joined, ops, order, outRel, ⟨outBase, outCache⟩, trace⟩ :=
    turn_to_live_order inv tcpStep udpStep wakeHook doneHook related ⟨live, cache⟩ returned
  exact ⟨control, joined, ops, order, outRel, outBase, outCache, trace⟩

/-- Wrapper around `PollReach.public_poll_no_wake` discharging both `tcpIdle`
and `udpIdle` from the closing `finish_egress_poll` sweep and `UdpNoNamedEmpty`. -/
theorem public_poll_no_wake_of_closing_invariants
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start mid out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    {swept : Bool} {control : Control} {joined : Layers} {udpCount : Usize}
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple))
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      out.ifaceState out.sockets control joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (preTcpIdle : (mid.sockets.tcp.touched = false ∨ mid.sockets.tcp.pending = false) →
      mid.sockets.tcp.count = 0#usize → mid.sockets.tcp.pending = false →
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host = ok core.num.U64.MAX)
    (udpRowsLaw : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCountRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      out.sockets.udp.udp.rows = ok udpCount)
    (udpNoNamed : UdpNoNamedEmpty udp out.sockets.udp)
    (wake : ifaceWake tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB joined = ok core.num.U64.MAX) :
    iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple) ∧
    iface.InterfaceOf.poll_at tcp udp out.ifaceState timestamp out.sockets = ok (none, out.ifaceState) ∧
    iface.InterfaceOf.poll_delay tcp udp out.ifaceState timestamp out.sockets = ok (none, out.ifaceState) :=
  public_poll_no_wake returned related
    (tcp_finish_egress_poll_idle_wake tcp udp sweep preTcpIdle)
    (udp_idle_wake_of_no_named_empty udp udpRowsLaw udpCountRead udpNoNamed)
    wake

end LiveOrderAndClosingWake

#print axioms egress_queue_choice_iff
#print axioms egress_queue_choice_tcp_idle
#print axioms egress_round_eligibility_spec
#print axioms egress_round_stop_both_skipped
#print axioms turn_both_skipped_by_rows
#print axioms prepare_after_quiet_tcp
#print axioms skipped_tcp_prepare_reaches_of_cached_wake
#print axioms skipped_tcp_general_prepare_reaches
#print axioms turn_to_live_order_with_cached_guards
#print axioms public_poll_no_wake_of_closing_invariants

end StackGlue.Poll
