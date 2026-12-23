import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsPhases
import StackProofs.Top.Glue.PollPublicTcpSplitSendExpiry
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicTcpSplitSendClockedFrame

/-! # The three poll calls and a room that stands

`poll` and `poll_egress` always end with `finish_egress_poll`, and `poll_ingress_single`
with `finish_poll` when the device had a frame. The room stood, so both marks are set when
that step runs, and it moves the poll count past the room's. With no frame
`poll_ingress_single` ends before that step, and the room stands after it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The end of a poll, over a table whose marks are those of a room that stood. -/
theorem TcpRoomStands.over_by_finish {laws : TcpStorageLaws TcpMem} (law : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {start : TcpSocks} {before after : Socks} {moment : U64} {changed : Bool}
    (stands : TcpRoomStands tcp laws loan start) (marks : TcpSlotMarks tcp loan.slot start before.tcp)
    (ran : sockets.upper.SocketSet.finish_poll tcp udp before moment = ok (changed, after)) :
    TcpRoomOver tcp loan after.tcp := by
  obtain ⟨entry, selected, _, _, count⟩ := stands.entry
  obtain ⟨entries, read, at_⟩ := selected.read
  obtain ⟨entries', entry', read', at', _, count', tag, _⟩ := marks.entry entries entry read at_
  have selected' : TcpEntryAt tcp before.tcp loan.handle loan.slot entry' :=
    ⟨tcpSockets_row_of_ok_iff.mpr ⟨entries', entry', read',
      UScalar.eq_of_val_eq (selected.row.trans (u32_cast_usize_val _).symm), at', tag.trans selected.tag⟩,
      selected.row, ⟨entries', read', at'⟩, tag.trans selected.tag⟩
  obtain ⟨epoch, rooms, _⟩ := socketSet_finish_poll_rooms law ran
  obtain ⟨_, last, _, same⟩ := rooms.selects selected'
  refine .pollEnded last (same.trans (count'.trans count)) ?_
  rw [epoch]
  unfold tcpEpochAfterPoll
  rw [marks.touched stands.touched, marks.given stands.given, marks.epoch, stands.epoch]
  rfl

theorem TcpRoomStands.over_by_egress_finish {laws : TcpStorageLaws TcpMem}
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {start : TcpSocks} {before after : Socks}
    {changed : Bool} (stands : TcpRoomStands tcp laws loan start)
    (marks : TcpSlotMarks tcp loan.slot start before.tcp)
    (ran : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (changed, after)) :
    TcpRoomOver tcp loan after.tcp :=
  stands.over_by_finish law (before := before) (moment := before.tcp.now) marks ran

/-! ### The egress loop -/

private theorem egress_round_marks {isIp udpEmpty tcpIdle : Bool} {now : time.Instant} {s : State} {changed : Bool}
    {out : EgressAdvance State} (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok out) :
    match out with
    | .next out _ => TcpRoomMarksSame s.sockets.tcp out.sockets.tcp
    | .stop out _ _ => TcpRoomMarksSame s.sockets.tcp out.sockets.tcp := by
  unfold egressRound egressRoundBody at run
  obtain ⟨tick, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases cond : (due || waits) with
  | false =>
    simp only [cond, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl, id⟩
  | true =>
    simp only [cond, ↓reduceIte] at run
    obtain ⟨⟨went, ifaceS, dev1, sock1, marked⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have last := turn_marks turned
    have first : TcpRoomMarksSame s.sockets.tcp sock1.tcp := by
      refine TcpRoomMarksSame.trans ?_ last
      exact ⟨rfl, rfl, rfl, id⟩
    cases went with
    | Sent | Nothing | Full => cases Library.ok_inj run; exact first
    | Retry =>
      obtain ⟨⟨low, st1, dev2⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      cases low with
      | Retry | Nothing | Full => cases Library.ok_inj run; exact first
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          cases Library.ok_inj run; exact first
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            cases Library.ok_inj run; exact first
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            exact first

private theorem until_blocked_marks {isIp udpEmpty tcpIdle : Bool} {now : time.Instant} {s out : State}
    {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed resume) :
    TcpRoomMarksSame s.sockets.tcp out.sockets.tcp := by
  have rounds : ∀ {s out : State} {before changed resume : Bool},
      UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before out changed resume →
      TcpRoomMarksSame s.sockets.tcp out.sockets.tcp := by
    intro s out before changed resume walk
    induction walk with
    | stop done => exact egress_round_marks done
    | next round _ ih => exact (egress_round_marks round).trans ih
  cases run with
  | full _ => exact .refl _
  | ready _ turns =>
    have last := rounds turns
    exact last

private theorem resume_marks {isIp udpEmpty tcpIdle : Bool} {now : time.Instant} {s out : State}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle s out) :
    TcpRoomMarksSame s.sockets.tcp out.sockets.tcp := by
  have pulled : ∀ {s : State} {ready : Socks}, pullAfterRetry udp s = ok ready → ready.tcp = s.sockets.tcp := by
    intro s ready pull
    unfold pullAfterRetry at pull
    obtain ⟨b, _, pull⟩ := Library.bind_ok_inv pull
    cases b with
    | false => cases Library.ok_inj pull; rfl
    | true =>
      simp only [↓reduceIte] at pull
      obtain ⟨_, _, pull⟩ := Library.bind_ok_inv pull
      obtain ⟨_, _, pull⟩ := Library.bind_ok_inv pull
      cases Library.ok_inj pull
      rfl
  induction run with
  | @stop start finish ready changed pull phase =>
    have one := until_blocked_marks (egress_phase_to_run (start := { start with sockets := ready }) phase)
    rw [← pulled pull]
    exact one
  | @again start mid finish ready changed pull phase _ ih =>
    have one := until_blocked_marks (egress_phase_to_run (start := { start with sockets := ready }) phase)
    rw [← pulled pull]
    exact one.trans ih

theorem egress_loop_marks {isIp udpEmpty : Bool} {now : time.Instant} {s out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed) :
    TcpRoomMarksSame s.sockets.tcp out.sockets.tcp := by
  obtain ⟨_, _, resume, _, phase, rest⟩ := run
  have one := until_blocked_marks phase
  cases resume with
  | false => rw [rest]; exact one
  | true => exact one.trans (resume_marks rest)

/-! ### The three calls -/

private theorem first_sync_marks (laws : TcpStorageLaws TcpMem) (slot : Usize) {cfg : iface.InterfaceOf R MB}
    {before after : Socks} (run : FirstSocketSync tcp udp cfg before after) :
    TcpSlotFrame tcp slot before.tcp after.tcp := by
  cases run with
  | matched _ => exact .refl slot _
  | regular _ _ sync => exact sync_sockets_slow_frame laws slot sync
  | @bootstrap _ needs _ _ _ sync =>
    cases needs with
    | true => exact sync_sockets_slow_frame laws slot sync
    | false => obtain rfl := Library.ok_inj sync; exact .refl slot _

/-- A whole poll ends the room. -/
theorem TcpRoomStands.over_by_poll {laws : TcpStorageLaws TcpMem} (law : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (stands : TcpRoomStands tcp laws loan before.sockets.tcp)
    (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : TcpRoomOver tcp loan after.sockets.tcp := by
  obtain ⟨input, mid, _, _, prepared, loop, sweep, _, _, _⟩ :=
    (public_poll_run_iff driver tcp udp before after timestamp answer).mp ran
  obtain ⟨_, _, _, synced, _, _, first, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp prepared
  have one := ((TcpSlotFrame.clocked loan.slot before.sockets _).trans
    (first_sync_marks laws loan.slot first)).toTcpSlotMarks
  have two : TcpSlotMarks tcp loan.slot synced.tcp input.state.sockets.tcp := by
    cases rest with
    | regular firstPull rx pull =>
      exact ((pull_phase_frame laws law loan.slot firstPull).toTcpSlotMarks.trans
        (receive_frames_marks rx).marks).trans (pull_phase_frame laws law loan.slot pull).toTcpSlotMarks
    | bootstrap refresh firstPull prepare _ rx _ lastPull _ =>
      have refreshed := refresh_ipv4_bootstrap_tcp refresh
      have pulled := (pull_phase_frame laws law loan.slot firstPull).toTcpSlotMarks
      rw [refreshed] at pulled
      exact (((pulled.trans (prepare_sockets_bootstrap_frame laws loan.slot prepare).toTcpSlotMarks).trans
        (receive_frames_marks rx).marks).trans (pull_phase_frame laws law loan.slot lastPull).toTcpSlotMarks)
  exact stands.over_by_egress_finish law ((one.trans two).trans (egress_loop_marks loop).marks) sweep

/-- `poll_egress` ends the room. -/
theorem TcpRoomStands.over_by_poll_egress {laws : TcpStorageLaws TcpMem}
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : State}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (stands : TcpRoomStands tcp laws loan before.sockets.tcp)
    (ran : iface.egress.InterfaceOf.poll_egress driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpRoomOver tcp loan after.sockets.tcp := by
  obtain ⟨_, _, _, synced, _, entry, mid, _, _, run⟩ := (standalone_egress_run_iff driver tcp udp).mp ran
  have entered : TcpSlotMarks tcp loan.slot before.sockets.tcp entry.sockets.tcp := by
    obtain ⟨_, _, entered, _, _, _, _, _, _⟩ := run
    generalize entry.sockets = last at entered ⊢
    generalize entry.ifaceState = final at entered
    cases entered with
    | matched _ pull =>
      exact ((TcpSlotFrame.clocked loan.slot before.sockets _).trans
        (pull_phase_frame laws law loan.slot pull)).toTcpSlotMarks
    | regular _ _ sync pull =>
      exact (((TcpSlotFrame.clocked loan.slot before.sockets _).trans
        (sync_sockets_slow_frame laws loan.slot sync)).trans
        (pull_phase_frame laws law loan.slot pull)).toTcpSlotMarks
    | @acquiring _ needs _ _ _ _ _ _ _ _ _ _ sync refresh pull prepare =>
      have one : TcpSlotFrame tcp loan.slot before.sockets.tcp synced.tcp := by
        cases needs with
        | true =>
          exact (TcpSlotFrame.clocked loan.slot before.sockets _).trans
            (sync_sockets_slow_frame laws loan.slot sync)
        | false => obtain rfl := Library.ok_inj sync; exact TcpSlotFrame.clocked loan.slot before.sockets _
      have pulled := pull_phase_frame laws law loan.slot pull
      rw [refresh_ipv4_bootstrap_tcp refresh] at pulled
      exact ((one.trans pulled).trans (prepare_sockets_bootstrap_frame laws loan.slot prepare)).toTcpSlotMarks
  exact stands.over_by_egress_finish law (entered.trans (egress_loop_marks run.loop).marks) run.sweep

/-- `poll_ingress_single` with no frame keeps the room. With one it ends it. -/
theorem TcpRoomStands.after_poll_ingress_single {laws : TcpStorageLaws TcpMem}
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : State}
    {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    (stands : TcpRoomStands tcp laws loan before.sockets.tcp)
    (ran : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    (answer = .None ∧ TcpRoomStands tcp laws loan after.sockets.tcp) ∨
      (answer ≠ .None ∧ TcpRoomOver tcp loan after.sockets.tcp) := by
  obtain ⟨_, _, _, acquiring, active, ready, frame, run⟩ := ingress_single_run_iff.mp ran
  obtain ⟨_, _, entered, _, received⟩ := run
  have kept : TcpSlotFrame tcp loan.slot before.sockets.tcp ready.sockets.tcp := by
    generalize ready.sockets = last at entered ⊢
    generalize ready.ifaceState = final at entered
    cases entered with
    | matched _ pull =>
      exact (TcpSlotFrame.clocked loan.slot before.sockets _).trans (pull_phase_frame laws law loan.slot pull)
    | regular _ _ sync pull =>
      exact ((TcpSlotFrame.clocked loan.slot before.sockets _).trans
        (sync_sockets_slow_frame laws loan.slot sync)).trans (pull_phase_frame laws law loan.slot pull)
    | acquiring _ _ prepare pull again =>
      exact (((TcpSlotFrame.clocked loan.slot before.sockets _).trans
        (prepare_sockets_bootstrap_frame laws loan.slot prepare)).trans
        (pull_phase_frame laws law loan.slot pull)).trans (prepare_sockets_bootstrap_frame laws loan.slot again)
  cases received with
  | empty _ => exact .inl ⟨rfl, stands.of_frame kept⟩
  | frame _ _ _ deliver _ _ pull finish _ =>
    refine .inr ⟨by split <;> simp, ?_⟩
    have arrived : TcpSlotMarks tcp loan.slot ready.sockets.tcp _ := (deliver_frame_marks deliver).marks
    exact stands.over_by_finish law ((kept.toTcpSlotMarks.trans arrived).trans
      (pull_phase_frame laws law loan.slot pull).toTcpSlotMarks) finish

end StackGlue.Poll
