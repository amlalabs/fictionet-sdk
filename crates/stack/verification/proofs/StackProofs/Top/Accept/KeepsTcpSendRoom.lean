import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TcpReportsWritten
import StackProofs.Top.Glue.PollNetTraceStepTcpSendRoom

/-! # The step law for `send_room`

`KeepsProgram` for `send_room`, whatever it answers. No host call is made, so the records stay. An accepted call
writes the length of the room and the poll count in the entry, and the ledger has the octets the caller left there.
A refused call takes the room from the ledger and leaves the entry: the ledger had no octets there, since a room that
is lent is not refused (`RoomsLent`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- A call that made no host call and changed the ledger's room of one handle alone keeps `ProgramOf`, once
every entry of the new table holds what that ledger says of its socket. -/
private theorem keeps_room {n : Nat} {m : PublicModel p} {g : Program} {r : Records} {step : Step}
    {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)}
    (stands : StandsWith o s n before m g r) (shown : StepOf call step)
    {handle : sockets.TcpHandle} {lent : core.result.Result (List U8) sockets.tcp.SendError}
    (said : step.call = .tcpRoom handle lent) (device : step.read = []) {held : List U8}
    (rows : SameTcpRows before.sockets (before.withTcp next).sockets)
    (kept : TcpLayerTopJoin.RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host next.host)
    (places : TcpPlaces s next)
    (clock : next.now = before.sockets.tcp.now)
    (tcp : ∀ h e, TcpNamed (before.withTcp next).sockets h e →
      TcpSocketOf (before.withTcp next).sockets { g with room := put g.room handle held } h e) :
    ProgramOf o s (before.withTcp next)
      (({ g with room := put g.room handle held } : Program).after o s step (r.and {}) {} g.tcpNow) (r.and {}) := by
  obtain ⟨now, ran, at_, -⟩ := shown.device
  have noPoll : step.noPoll := by simp [Step.noPoll, said]
  have nothing : step.givesNothing := by simp [Step.givesNothing, said]
  rw [Records.and_nothing]
  have same := Program.after_sockets o s { g with room := put g.room handle held } step r {} g.tcpNow noPoll
    device rfl rfl
  refine stands.program.frame_tcp rfl rows kept places
    ⟨same.tcps, same.nm, same.shown, same.udps, same.port, same.bound, same.draft, same.drafted, same.next,
      same.udpOptions, same.leaving, same.tcpRows, same.udpRows, same.over, same.udpError, same.permitted, same.options⟩
    (fun h e named => ?_)
    ((by simp [Program.after, said] : _ = g.limit).trans stands.program.limit)
    ((by simp [Program.after, said] : _ = g.anyIp).trans stands.program.anyIp)
    ⟨now, ran, at_⟩ ⟨_, shown.addressing, rfl⟩
    ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState
      ({ g with room := put g.room handle held } : Program)).after o s step r {} g.tcpNow nothing)
    (stands.program.tcpNow.trans (congrArg (·.val) clock.symm))
    (fun polled last => by simp [Program.after, said] at last)
  have is := tcp h e named
  exact
    { named := is.named
      nm := by rw [same.nm]; exact is.nm
      listens := by rw [same.listens]; exact is.listens
      icmp := by rw [same.icmp]; exact is.icmp
      abandoned := by rw [same.abandoned]; exact is.abandoned
      options := by rw [same.options]; exact is.options
      room := by rw [same.room]; exact is.room
      dated := is.dated }

/-- What an accepted `send_room` wrote in the entries, and what it left. -/
private theorem room_written {after : p.TcpTable} {handle : sockets.TcpHandle} {written lent : Slice U8}
    (call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Ok lent) after) :
    ∃ slot entry, StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp handle slot entry ∧
      TcpEntryWritten p.tcp before.sockets.tcp { before.sockets.tcp with entries := after.entries } slot entry
        (tcpEntryRoom entry (Slice.len lent) before.sockets.tcp.epoch) ∧
      after.epoch = before.sockets.tcp.epoch ∧ after.now = before.sockets.tcp.now := by
  cases call with
  | room selected _ _ _ _ left kept =>
    exact ⟨_, _, selected, kept, congrArg (·.epoch) left, congrArg (·.now) left⟩

private theorem room_refused {after : p.TcpTable} {handle : sockets.TcpHandle} {written : Slice U8}
    {why : sockets.tcp.SendError} (call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Err why) after) :
    after.entries = before.sockets.tcp.entries ∧ after.epoch = before.sockets.tcp.epoch ∧
      after.now = before.sockets.tcp.now := by
  cases call <;> exact ⟨rfl, rfl, rfl⟩

theorem keepsProgram_tcpSendRoom_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (lent : Slice U8)
    (back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable) (written : Slice U8)
    (ran : sockets.calls.TcpCallsMutATcpSockets.send_room p.tcp before.sockets.tcp handle = ok (.Ok lent, back))
    (length : ∀ first, (.Ok lent : core.result.Result (Slice U8) sockets.tcp.SendError) = .Ok first →
      written.length = first.length) :
    KeepsProgram o s
      (PublicCall.tcpSendRoom (p := p) (before := before) handle minted (.Ok lent) back written ran length) := by
  rw [StackEffect.tcp_view_send_room] at ran
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call (by exact rfl)
  obtain rfl := no_items read rfl
  have said := shown.said
  have told_ := tells.1
  rw [said] at told_
  obtain rfl : told = { g with room := put g.room handle written.val } := told_.2.2.2.2
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, setsTcpClock, said, shownBy, polls] using clock
  have call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Ok lent) (back (.Ok written)) :=
    .of_run p.storage.tcpEntries ran
  obtain ⟨_, _, _, _, _, _, _, _, rowsHeld⟩ := call.filled p.storage.tcpLayer
    (fun _ _ found => (open_resolution_rows_ringWf stands.reached.tcp.1 found).1) (length lent rfl)
  obtain ⟨slot, entry, selected, wrote, epoch, now⟩ := room_written call
  have rows := sameTcpRows_of_written (before := before) wrote rfl rfl rfl le_rfl
  obtain ⟨⟨count, places, isCount⟩, entries, small⟩ := stands.program.tcpPlaces.written wrote
  refine keeps_room stands shown said shown.device.choose_spec.2.2.1 ⟨rows.back, rows.forth⟩
    ((TcpLayerTopJoin.RowsKept.of_rowsHeld rowsHeld).fronts.trans (.of_rows rfl))
    ⟨⟨count, ?_, isCount⟩, entries, small⟩ now ?_
  · unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory at places ⊢
    simp only [Std.bind_ok] at places ⊢
    exact rowsHeld.count.trans places
  rintro h e' ⟨minted', ⟨es, found, here⟩, tag'⟩
  obtain ⟨old, new, ro, rn, at_, value⟩ := wrote.table
  obtain rfl := Library.ok_inj (rn.symm.trans found)
  rw [value, List.getElem?_set] at here
  by_cases row : slot.val = h.row.val
  · rw [ite_eq_left row] at here
    split at here
    · cases here
      obtain rfl : h = handle := by
        have t : h.tag = handle.tag := tag'.symm.trans selected.tag
        have w : h.row = handle.row := UScalar.eq_of_val_eq (row.symm.trans selected.row)
        cases h; cases handle; cases t; cases w; rfl
      have was := stands.program.tcp h entry (tcpNamed_of_selected minted selected)
      exact
        { named := was.named, nm := was.nm, listens := was.listens, icmp := was.icmp, abandoned := was.abandoned
          options := was.options
          room := by
            show (put g.room h written.val h).length =
              if before.sockets.tcp.epoch = (back (.Ok written)).epoch then (Slice.len lent).val else 0
            rw [epoch, ite_eq_left rfl, Slice.len_val]
            simpa [put] using length lent rfl
          dated := fun _ => Nat.le_of_eq (congrArg (·.val) epoch.symm) }
    · cases here
  · rw [ite_eq_right row] at here
    have ne : h ≠ handle := by rintro rfl; exact row selected.row
    have was := stands.program.tcp h e' ⟨minted', ⟨old, ro, here⟩, tag'⟩
    exact
      { named := was.named, nm := was.nm, listens := was.listens, icmp := was.icmp, abandoned := was.abandoned
        options := was.options
        room := by
          show (put g.room handle written.val h).length =
            if e'.room_epoch = (back (.Ok written)).epoch then e'.room.val else 0
          rw [epoch]; simpa [put, ne] using was.room
        dated := fun some_ => (was.dated some_).trans_eq (congrArg (·.val) epoch.symm) }

theorem keepsProgram_tcpSendRoom_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (why : sockets.tcp.SendError) (back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable)
    (written : Slice U8)
    (ran : sockets.calls.TcpCallsMutATcpSockets.send_room p.tcp before.sockets.tcp handle = ok (.Err why, back))
    (length : ∀ first, (.Err why : core.result.Result (Slice U8) sockets.tcp.SendError) = .Ok first →
      written.length = first.length) :
    KeepsProgram o s
      (PublicCall.tcpSendRoom (p := p) (before := before) handle minted (.Err why) back written ran length) := by
  rw [StackEffect.tcp_view_send_room] at ran
  intro n m nx seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call (by exact rfl)
  obtain rfl := no_items read rfl
  have said := shown.said
  have told_ := tells.1
  rw [said] at told_
  obtain rfl : told = { g with room := put g.room handle [] } := told_.2.1
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, setsTcpClock, said, shownBy, polls] using clock
  have call := TcpSendRoomCall.of_run p.storage.tcpEntries (written := written) ran
  have none_ : g.room handle = [] := by
    by_contra some_
    obtain ⟨-, _, rfl, -, lent⟩ := stands.lent handle some_
    exact lent.room_not_refused call
  obtain ⟨entries, epoch, now⟩ := room_refused call
  obtain ⟨-, agree⟩ := tcp_send_room_refused_rows_agree p.storage.tcpLayer p.storage.tcpBuffers
    (fun _ _ found => (open_resolution_rows_ringWf stands.reached.tcp.1 found).1) ran (.Err why)
  have made := stands.reached.tcp_send_room_calls (opens := fun _ => False) ran length
  refine keeps_room stands shown said shown.device.choose_spec.2.2.1
    ⟨fun _ e ⟨es, found, here⟩ => ⟨e, ⟨es, entries ▸ found, here⟩, rfl, rfl, rfl, le_rfl⟩,
      fun _ e ⟨es, found, here⟩ => ⟨e, ⟨es, entries.symm ▸ found, here⟩, rfl, rfl, rfl⟩⟩
    (TcpLayerTopJoin.RowsKept.of_reads agree.count fun i => .inl (agree.row i)).fronts
    (stands.program.tcpPlaces.ran made (entries.symm ▸ stands.program.tcpPlaces.2.1)) now ?_
  rintro h e ⟨minted', ⟨es, found, here⟩, tag⟩
  have was := stands.program.tcp h e ⟨minted', ⟨es, entries ▸ found, here⟩, tag⟩
  rw [show put g.room handle [] = g.room from funext fun k => by unfold put; split <;> simp_all]
  exact
    { was with
      room := by rw [was.room]; exact congrArg (if e.room_epoch = · then _ else _) epoch.symm
      dated := fun some_ => (was.dated some_).trans_eq (congrArg (·.val) epoch.symm) }

#print axioms keepsProgram_tcpSendRoom_ok
#print axioms keepsProgram_tcpSendRoom_refused

end StackAccept
