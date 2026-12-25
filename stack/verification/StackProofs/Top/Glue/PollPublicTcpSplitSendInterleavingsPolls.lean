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

/-- A finished poll, seen from one place: until its last step the entry there, the poll count and the
marks stay. -/
def TcpSlotPolled (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (slot : Usize) (before : TcpSocks) (after : Socks) : Prop :=
  ∃ (last : Socks) (moment : U64) (changed : Bool), TcpSlotMarks tcp slot before last.tcp ∧
    sockets.upper.SocketSet.finish_poll tcp udp last moment = ok (changed, after)

theorem TcpRoomStands.over_by_polled {laws : TcpStorageLaws TcpMem} (law : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {before : TcpSocks} {after : Socks} (stands : TcpRoomStands tcp laws loan before)
    (polled : TcpSlotPolled tcp udp loan.slot before after) : TcpRoomOver tcp loan after.tcp :=
  let ⟨_, _, _, marks, ran⟩ := polled
  stands.over_by_finish law marks ran

/-- After a finished poll the room at the place is older than the poll count. -/
theorem TcpSlotPolled.old (law : SliceLawful EntriesRef EntriesMut) {slot : Usize} {before : TcpSocks} {after : Socks}
    (polled : TcpSlotPolled tcp udp slot before after) {entries : Slice sockets.TcpEntry} {entry : sockets.TcpEntry}
    (read : (EntriesRef).as_ref before.entries = ok entries) (at_ : entries[slot]? = some entry)
    (dated : entry.room ≠ 0#usize → entry.room_epoch.val ≤ before.epoch.val)
    (marked : entry.room ≠ 0#usize → entry.room_epoch = before.epoch →
      before.touched = true ∧ before.room_given = true) :
    ∃ entries' entry', (EntriesRef).as_ref after.tcp.entries = ok entries' ∧ entries'[slot]? = some entry' ∧
      (entry'.room ≠ 0#usize → entry'.room_epoch.val < after.tcp.epoch.val) := by
  obtain ⟨last, _, _, marks, ran⟩ := polled
  obtain ⟨entries₁, entry₁, read₁, at₁, room₁, count₁, -, -⟩ := marks.entry entries entry read at_
  obtain ⟨epoch, rooms, -⟩ := socketSet_finish_poll_rooms law ran
  obtain ⟨entries', read', length, same⟩ := rooms entries₁ read₁
  have inside : slot.val < entries'.val.length :=
    Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp at₁).1 length.symm
  obtain ⟨room, count, -⟩ := same slot entry₁ _ at₁ (List.getElem?_eq_getElem inside)
  refine ⟨entries', _, read', List.getElem?_eq_getElem inside, ?_⟩
  rw [room, count, epoch]
  refine tcpRoomAfterPoll_old ?_ ?_ <;> rw [room₁, count₁, marks.epoch]
  · exact dated
  · exact fun some_ now => (marked some_ now).imp marks.touched marks.given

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
    | Sent | Full => cases Library.ok_inj run; exact first
    | Nothing =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact first
    | Retry =>
      obtain ⟨⟨low, st1, dev2⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      cases low with
      | Retry | Nothing => cases Library.ok_inj run; exact first
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          (cases Library.ok_inj run; exact first)
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          cases continues <;> (cases Library.ok_inj run; exact first)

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
  have pulled : ∀ {s : State} {ready : Socks}, udpPulled udp s = ok ready → ready.tcp = s.sockets.tcp := by
    intro s ready pull
    obtain ⟨_, _, _, _, _, rfl⟩ := udpPulled_ran pull
    exact rfl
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

theorem tcpSlotPolled_poll (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : TcpSlotPolled tcp udp slot before.sockets.tcp after.sockets := by
  obtain ⟨input, mid, _, _, prepared, loop, sweep, _, _, _⟩ :=
    (public_poll_run_iff driver tcp udp before after timestamp answer).mp ran
  obtain ⟨_, _, _, synced, _, _, first, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp prepared
  have one := ((TcpSlotFrame.clocked slot before.sockets _).trans
    (first_sync_marks laws slot first)).toTcpSlotMarks
  have two : TcpSlotMarks tcp slot synced.tcp input.state.sockets.tcp := by
    cases rest with
    | regular firstPull rx pull =>
      exact ((pull_phase_frame laws law slot firstPull).toTcpSlotMarks.trans
        (receive_frames_marks rx).marks).trans (pull_phase_frame laws law slot pull).toTcpSlotMarks
    | bootstrap refresh firstPull prepare _ rx _ lastPull _ =>
      have refreshed := refresh_ipv4_bootstrap_tcp refresh
      have pulled := (pull_phase_frame laws law slot firstPull).toTcpSlotMarks
      rw [refreshed] at pulled
      exact (((pulled.trans (prepare_sockets_bootstrap_frame laws slot prepare).toTcpSlotMarks).trans
        (receive_frames_marks rx).marks).trans (pull_phase_frame laws law slot lastPull).toTcpSlotMarks)
  exact ⟨_, mid.sockets.tcp.now, _, (one.trans two).trans (egress_loop_marks loop).marks, sweep⟩

/-- A whole poll ends the room. -/
theorem TcpRoomStands.over_by_poll {laws : TcpStorageLaws TcpMem} (law : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (stands : TcpRoomStands tcp laws loan before.sockets.tcp)
    (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : TcpRoomOver tcp loan after.sockets.tcp :=
  stands.over_by_polled law (tcpSlotPolled_poll laws law loan.slot ran)

theorem tcpSlotPolled_poll_egress (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpSlotPolled tcp udp slot before.sockets.tcp after.sockets := by
  obtain ⟨_, _, _, synced, _, entry, mid, _, _, run⟩ := (standalone_egress_run_iff driver tcp udp).mp ran
  have entered : TcpSlotMarks tcp slot before.sockets.tcp entry.sockets.tcp := by
    obtain ⟨_, _, entered, _, _, _, _, _, _⟩ := run
    generalize entry.sockets = last at entered ⊢
    generalize entry.ifaceState = final at entered
    cases entered with
    | matched _ pull =>
      exact ((TcpSlotFrame.clocked slot before.sockets _).trans
        (pull_phase_frame laws law slot pull)).toTcpSlotMarks
    | regular _ _ sync pull =>
      exact (((TcpSlotFrame.clocked slot before.sockets _).trans
        (sync_sockets_slow_frame laws slot sync)).trans
        (pull_phase_frame laws law slot pull)).toTcpSlotMarks
    | @acquiring _ needs _ _ _ _ _ _ _ _ _ _ sync refresh pull prepare =>
      have one : TcpSlotFrame tcp slot before.sockets.tcp synced.tcp := by
        cases needs with
        | true =>
          exact (TcpSlotFrame.clocked slot before.sockets _).trans
            (sync_sockets_slow_frame laws slot sync)
        | false => obtain rfl := Library.ok_inj sync; exact TcpSlotFrame.clocked slot before.sockets _
      have pulled := pull_phase_frame laws law slot pull
      rw [refresh_ipv4_bootstrap_tcp refresh] at pulled
      exact ((one.trans pulled).trans (prepare_sockets_bootstrap_frame laws slot prepare)).toTcpSlotMarks
  exact ⟨_, mid.sockets.tcp.now, _, entered.trans (egress_loop_marks run.loop).marks, run.sweep⟩

/-- `poll_egress` ends the room. -/
theorem TcpRoomStands.over_by_poll_egress {laws : TcpStorageLaws TcpMem}
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : State}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (stands : TcpRoomStands tcp laws loan before.sockets.tcp)
    (ran : iface.egress.InterfaceOf.poll_egress driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpRoomOver tcp loan after.sockets.tcp :=
  stands.over_by_polled law (tcpSlotPolled_poll_egress laws law loan.slot ran)

/-- `poll_ingress_single` with no frame ends before the last step of a poll. -/
theorem tcpSlotPolled_poll_ingress_single (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {before after : State} {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    (answer = .None ∧ TcpSlotFrame tcp slot before.sockets.tcp after.sockets.tcp) ∨
      (answer ≠ .None ∧ TcpSlotPolled tcp udp slot before.sockets.tcp after.sockets) := by
  obtain ⟨_, _, _, acquiring, active, ready, frame, run⟩ := ingress_single_run_iff.mp ran
  obtain ⟨_, _, entered, _, received⟩ := run
  have kept : TcpSlotFrame tcp slot before.sockets.tcp ready.sockets.tcp := by
    generalize ready.sockets = last at entered ⊢
    generalize ready.ifaceState = final at entered
    cases entered with
    | matched _ pull =>
      exact (TcpSlotFrame.clocked slot before.sockets _).trans (pull_phase_frame laws law slot pull)
    | regular _ _ sync pull =>
      exact ((TcpSlotFrame.clocked slot before.sockets _).trans
        (sync_sockets_slow_frame laws slot sync)).trans (pull_phase_frame laws law slot pull)
    | acquiring _ _ prepare pull again =>
      exact (((TcpSlotFrame.clocked slot before.sockets _).trans
        (prepare_sockets_bootstrap_frame laws slot prepare)).trans
        (pull_phase_frame laws law slot pull)).trans (prepare_sockets_bootstrap_frame laws slot again)
  cases received with
  | empty _ => exact .inl ⟨rfl, kept⟩
  | frame _ _ _ deliver _ _ pull finish _ =>
    refine .inr ⟨by split <;> simp, ?_⟩
    have arrived : TcpSlotMarks tcp slot ready.sockets.tcp _ := (deliver_frame_marks deliver).marks
    exact ⟨_, _, _, (kept.toTcpSlotMarks.trans arrived).trans
      (pull_phase_frame laws law slot pull).toTcpSlotMarks, finish⟩

/-- `poll_ingress_single` with no frame keeps the room. With one it ends it. -/
theorem TcpRoomStands.after_poll_ingress_single {laws : TcpStorageLaws TcpMem}
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : State}
    {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    (stands : TcpRoomStands tcp laws loan before.sockets.tcp)
    (ran : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    (answer = .None ∧ TcpRoomStands tcp laws loan after.sockets.tcp) ∨
      (answer ≠ .None ∧ TcpRoomOver tcp loan after.sockets.tcp) :=
  (tcpSlotPolled_poll_ingress_single laws law loan.slot ran).imp (.imp_right stands.of_frame)
    (.imp_right (stands.over_by_polled law))

end StackGlue.Poll
