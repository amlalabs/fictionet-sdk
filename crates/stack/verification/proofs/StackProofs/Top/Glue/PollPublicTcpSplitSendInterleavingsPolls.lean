import StackProofs.Effect.Sockets.EndEgressPoll
import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsPhases
import StackProofs.Top.Glue.PollPublicTcpSplitSendExpiry
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicTcpSplitSendClockedFrame

/-! # The three poll calls and a room that stands

Each ends with the sweep `finish_egress_poll`, `poll_ingress_single` with or without a frame.
The room stood, so both marks are set when that step runs, and it moves the poll count past the room's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- `tell_ip_addrs` tells and pulls, but ends no room: the slot keeps its entry's room and its row's send buffer. -/
theorem tell_ip_addrs_frame (laws : TcpStorageLaws TcpMem) (entries : SliceLawful EntriesRef EntriesMut) (slot : Usize)
    {s s' : ifaceOn! lm im} {before after : Socks}
    (ran : iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp s before = ok (s', after)) :
    TcpSlotFrame tcp slot before.tcp after.tcp := by
  obtain ⟨_, _, told, pull⟩ := tell_ip_addrs_ran ran
  exact ((TcpSlotFrame.clocked slot before _ _).trans (sync_sockets_frame laws slot told)).trans
    (pull_phase_frame laws entries slot pull)

/-- The end of a poll, over a table whose marks are those of a room that stood. -/
theorem TcpRoomStands.over_by_finish {laws : TcpStorageLaws TcpMem} (law : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {start : TcpSocks} {before after : Socks} {changed : Bool}
    (stands : TcpRoomStands tcp laws loan start) (marks : TcpSlotMarks tcp loan.slot start before.tcp)
    (ran : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (changed, after)) :
    TcpRoomOver tcp loan after.tcp := by
  obtain ⟨entry, selected, _, _, count⟩ := stands.entry
  obtain ⟨entries, read, at_⟩ := selected.read
  obtain ⟨entries', entry', read', at', _, count', tag, _⟩ := marks.entry entries entry read at_
  have selected' : TcpEntryAt tcp before.tcp loan.handle loan.slot entry' :=
    ⟨tcpSockets_row_of_ok_iff.mpr ⟨entries', entry', read',
      UScalar.eq_of_val_eq (selected.row.trans (u32_cast_usize_val _).symm), at', tag.trans selected.tag⟩,
      selected.row, ⟨entries', read', at'⟩, tag.trans selected.tag⟩
  obtain ⟨epoch, rooms, _⟩ := socketSet_finish_egress_poll_rooms law ran
  obtain ⟨_, last, _, same⟩ := rooms.selects selected'
  refine .pollEnded last (same.trans (count'.trans count)) ?_
  rw [epoch]
  unfold tcpEpochAfterPoll
  rw [marks.touched stands.touched, marks.given stands.given, marks.epoch, stands.epoch]
  rfl

/-- A finished poll, seen from one place: until its last step the entry there, the poll count and the
marks stay. -/
def TcpSlotPolled (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (slot : Usize) (before after : TcpSocks) : Prop :=
  ∃ (last : Socks) (changed : Bool) (ended : Socks), TcpSlotMarks tcp slot before last.tcp ∧
    sockets.upper.SocketSet.finish_egress_poll tcp udp last = ok (changed, ended) ∧ ended.tcp = after

theorem TcpRoomStands.over_by_polled {laws : TcpStorageLaws TcpMem} (law : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {before after : TcpSocks} (stands : TcpRoomStands tcp laws loan before)
    (polled : TcpSlotPolled tcp udp loan.slot before after) : TcpRoomOver tcp loan after := by
  obtain ⟨_, _, _, marks, ran, rfl⟩ := polled
  exact stands.over_by_finish law marks ran

/-- After a finished poll the room at the place is older than the poll count. -/
theorem TcpSlotPolled.old (law : SliceLawful EntriesRef EntriesMut) {slot : Usize} {before after : TcpSocks}
    (polled : TcpSlotPolled tcp udp slot before after) {entries : Slice sockets.TcpEntry} {entry : sockets.TcpEntry}
    (read : (EntriesRef).as_ref before.entries = ok entries) (at_ : entries[slot]? = some entry)
    (dated : entry.room ≠ 0#usize → entry.room_epoch.val ≤ before.epoch.val)
    (marked : entry.room ≠ 0#usize → entry.room_epoch = before.epoch →
      before.touched = true ∧ before.room_given = true) :
    ∃ entries' entry', (EntriesRef).as_ref after.entries = ok entries' ∧ entries'[slot]? = some entry' ∧
      (entry'.room ≠ 0#usize → entry'.room_epoch.val < after.epoch.val) := by
  obtain ⟨last, _, _, marks, ran, rfl⟩ := polled
  obtain ⟨entries₁, entry₁, read₁, at₁, room₁, count₁, -, -⟩ := marks.entry entries entry read at_
  obtain ⟨epoch, rooms, -⟩ := socketSet_finish_egress_poll_rooms law ran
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

private theorem egress_round_marks {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time} {s : State} {changed : Bool}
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
    cases went <;> (cases Library.ok_inj run; exact first)

private theorem drain_marks {isIp : Bool} {now : fictionet_core.Time} {s out : State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp driver now tcp udp s before went out changed) : TcpRoomMarksSame s.sockets.tcp out.sockets.tcp :=
  run.keeps (Rel := fun a b => TcpRoomMarksSame a.sockets.tcp b.sockets.tcp) .trans
    (fun ran => by obtain ⟨_, _, same⟩ := Library.bind_ok_inv ran; cases Library.ok_inj same; exact .refl _)
    fun {s _ _} ran => between_keeps (Holds := fun t => TcpRoomMarksSame s.sockets.tcp t.sockets.tcp)
      (Turn := fun t => TcpRoomMarksSame s.sockets.tcp t.sockets.tcp) ran (.refl _)
      (fun clocked => by cases clocked; exact ⟨rfl, rfl, rfl, id⟩) (fun kept _ turned => kept.trans (turn_marks turned)) id id

private theorem until_blocked_marks {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time} {s out : State}
    {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed resume) :
    TcpRoomMarksSame s.sockets.tcp out.sockets.tcp := by
  have rounds : ∀ {s out : State} {before changed : Bool} {ended : EgressEnd},
      UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before out changed ended →
      TcpRoomMarksSame s.sockets.tcp out.sockets.tcp := by
    intro s out before changed ended walk
    induction walk with
    | stop done => exact egress_round_marks done
    | next round _ ih => exact (egress_round_marks round).trans ih
  have lookups {a b : State} (turn : LookupsTurn tcp udp a b) : TcpRoomMarksSame a.sockets.tcp b.sockets.tcp := by
    cases turn with
    | turn => exact .refl _
    | told _ _ _ above => exact socketSet_unblocked_marks above
  have settled {a b : State} (settles : PhaseSettles tcp udp a b) : TcpRoomMarksSame a.sockets.tcp b.sockets.tcp := by
    obtain ⟨call⟩ := settles
    exact socketSet_heard_marks (StackEffect.Tx.SettlesInside.of_due call).heard
  refine run.keeps (Holds := fun a => TcpRoomMarksSame s.sockets.tcp a.sockets.tcp) {
    place := fun _ => id
    lookups := fun turn kept => kept.trans (lookups turn)
    textWaits := fun _ kept => kept.trans ⟨rfl, rfl, rfl, id⟩
    runTimers := fun _ kept => kept.trans ⟨rfl, rfl, rfl, fun _ => rfl⟩ } fun settles run => ?_
  refine (settled settles).trans ?_
  cases run with
  | full drain | again drain => exact drain_marks drain
  | ready drain turns => exact (drain_marks drain).trans (rounds turns)

theorem egress_loop_marks (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut) (slot : Usize)
    {isIp udpEmpty : Bool} {now : fictionet_core.Time} {s out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed) :
    TcpSlotMarks tcp slot s.sockets.tcp out.sockets.tcp :=
  run.keeps (Rel := fun a b => TcpSlotMarks tcp slot a.sockets.tcp b.sockets.tcp) .trans
    (fun pulled => (pull_phase_frame laws law slot pulled).toTcpSlotMarks)
    fun ran => (until_blocked_marks ran).marks

/-! ### The three calls -/

private theorem first_sync_marks (laws : TcpStorageLaws TcpMem) (slot : Usize) {cfg : ifaceOn! lm im}
    {before after : Socks} (run : FirstSocketSync tcp udp cfg before after) :
    TcpSlotFrame tcp slot before.tcp after.tcp := by
  cases run with
  | matched _ => exact .refl slot _
  | regular _ _ sync => exact sync_sockets_slow_frame laws slot sync
  | @bootstrap _ needs _ _ _ sync =>
    cases needs with
    | true => exact sync_sockets_slow_frame laws slot sync
    | false => obtain rfl := Library.ok_inj sync; exact .refl slot _

/-- The end of a poll that sends: TCP's reports keep the marks of the place, and the sweep ends the poll. -/
private theorem TcpSlotPolled.ended (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot : Usize} {before : TcpSocks} {mid after : Socks} {now : U64} {swept : Bool}
    (marks : TcpSlotMarks tcp slot before mid.tcp)
    (run : sockets.upper.SocketSet.end_egress_poll tcp udp mid now = ok (swept, after)) :
    TcpSlotPolled tcp udp slot before after.tcp :=
  let ⟨told, kept, sweep⟩ := StackEffect.socketSet_end_egress_poll_keeps run
    (I := fun told => TcpSlotMarks tcp slot before told.tcp) marks
    fun tell => marks.trans (socketSet_pull_tcp_frame laws law slot tell).toTcpSlotMarks
  ⟨told, _, _, kept, sweep, rfl⟩

/-- The end of a poll for one frame: the walk of the rows that wait keeps the marks, and the sweep ends the poll. -/
private theorem TcpSlotPolled.finished {slot : Usize} {before : TcpSocks} {mid after : Socks} {now : U64} {swept : Bool}
    (marks : TcpSlotMarks tcp slot before mid.tcp)
    (run : sockets.upper.SocketSet.finish_poll tcp udp mid now = ok (swept, after)) :
    TcpSlotPolled tcp udp slot before after.tcp := by
  obtain ⟨_, _, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp run
  refine ⟨_, _, _, ?_, sweep, rfl⟩
  exact marks.trans (TcpRoomMarksSame.marks ⟨rfl, rfl, rfl, id⟩)

theorem tcpSlotPolled_poll (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {before after : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : TcpSlotPolled tcp udp slot before.sockets.tcp after.sockets.tcp := by
  obtain ⟨input, mid, _, _, prepared, loop, sweep, _, _, _⟩ :=
    (public_poll_run_iff driver tcp udp before after timestamp answer).mp ran
  obtain ⟨_, _, _, synced, _, _, first, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp prepared
  have one := ((TcpSlotFrame.clocked slot before.sockets _ _).trans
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
  exact .ended laws law ((one.trans two).trans (egress_loop_marks laws law slot loop)) sweep

/-- A whole poll ends the room. -/
theorem TcpRoomStands.over_by_poll {laws : TcpStorageLaws TcpMem} (law : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {before after : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (stands : TcpRoomStands tcp laws loan before.sockets.tcp)
    (ran : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : TcpRoomOver tcp loan after.sockets.tcp :=
  stands.over_by_polled law (tcpSlotPolled_poll laws law loan.slot ran)

theorem tcpSlotPolled_poll_egress (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {before after : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpSlotPolled tcp udp slot before.sockets.tcp after.sockets.tcp := by
  obtain ⟨_, _, _, synced, _, entry, mid, _, _, run⟩ := (standalone_egress_run_iff driver tcp udp).mp ran
  have entered : TcpSlotMarks tcp slot before.sockets.tcp entry.sockets.tcp := by
    obtain ⟨_, _, entered, _, _, _, _, _, _⟩ := run
    generalize entry.sockets = last at entered ⊢
    generalize entry.ifaceState = final at entered
    cases entered with
    | matched _ pull =>
      exact ((TcpSlotFrame.clocked slot before.sockets _ _).trans
        (pull_phase_frame laws law slot pull)).toTcpSlotMarks
    | regular _ _ sync pull =>
      exact (((TcpSlotFrame.clocked slot before.sockets _ _).trans
        (sync_sockets_slow_frame laws slot sync)).trans
        (pull_phase_frame laws law slot pull)).toTcpSlotMarks
    | @acquiring _ needs _ _ _ _ _ _ _ _ _ _ sync refresh pull prepare =>
      have one : TcpSlotFrame tcp slot before.sockets.tcp synced.tcp := by
        cases needs with
        | true =>
          exact (TcpSlotFrame.clocked slot before.sockets _ _).trans
            (sync_sockets_slow_frame laws slot sync)
        | false => obtain rfl := Library.ok_inj sync; exact TcpSlotFrame.clocked slot before.sockets _ _
      have pulled := pull_phase_frame laws law slot pull
      rw [refresh_ipv4_bootstrap_tcp refresh] at pulled
      exact ((one.trans pulled).trans (prepare_sockets_bootstrap_frame laws slot prepare)).toTcpSlotMarks
  exact .ended laws law (entered.trans (egress_loop_marks laws law slot run.loop)) run.sweep

/-- `poll_egress` ends the room. -/
theorem TcpRoomStands.over_by_poll_egress {laws : TcpStorageLaws TcpMem}
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : State}
    {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (stands : TcpRoomStands tcp laws loan before.sockets.tcp)
    (ran : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpRoomOver tcp loan after.sockets.tcp :=
  stands.over_by_polled law (tcpSlotPolled_poll_egress laws law loan.slot ran)

theorem tcpSlotPolled_poll_ingress_single (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {before after : State} {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpSlotPolled tcp udp slot before.sockets.tcp after.sockets.tcp := by
  obtain ⟨_, _, _, acquiring, active, ready, frame, run⟩ := ingress_single_run_iff.mp ran
  obtain ⟨_, _, entered, _, received⟩ := run
  have kept : TcpSlotFrame tcp slot before.sockets.tcp ready.sockets.tcp := by
    generalize ready.sockets = last at entered ⊢
    generalize ready.ifaceState = final at entered
    cases entered with
    | matched _ pull =>
      exact (TcpSlotFrame.clocked slot before.sockets _ _).trans (pull_phase_frame laws law slot pull)
    | regular _ _ sync pull =>
      exact ((TcpSlotFrame.clocked slot before.sockets _ _).trans
        (sync_sockets_slow_frame laws slot sync)).trans (pull_phase_frame laws law slot pull)
    | acquiring _ _ prepare pull again =>
      exact (((TcpSlotFrame.clocked slot before.sockets _ _).trans
        (prepare_sockets_bootstrap_frame laws slot prepare)).trans
        (pull_phase_frame laws law slot pull)).trans (prepare_sockets_bootstrap_frame laws slot again)
  cases received with
  | empty _ _ finish _ =>
    have ended := TcpSlotPolled.finished kept.toTcpSlotMarks finish
    exact ended
  | frame _ _ _ deliver _ _ pull finish _ =>
    have arrived : TcpSlotMarks tcp slot ready.sockets.tcp _ := (deliver_frame_marks deliver).marks
    have ended := TcpSlotPolled.finished ((kept.toTcpSlotMarks.trans arrived).trans
      (pull_phase_frame laws law slot pull).toTcpSlotMarks) finish
    exact ended

/-- `poll_ingress_single` ends the room, with or without a frame. -/
theorem TcpRoomStands.over_by_poll_ingress_single {laws : TcpStorageLaws TcpMem}
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : State}
    {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    (stands : TcpRoomStands tcp laws loan before.sockets.tcp)
    (ran : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpRoomOver tcp loan after.sockets.tcp :=
  stands.over_by_polled law (tcpSlotPolled_poll_ingress_single laws law loan.slot ran)

end StackGlue.Poll
