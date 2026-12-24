import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TcpReportsWritten
import StackProofs.Top.Glue.PollNetTraceStepTcpSendRoom

/-! # The step law for `send_room`

`KeepsProgram` for `send_room` answering `Ok` and answering `Err .InvalidHandle`. No host call is made, so the
records stay. An accepted call writes the length of the room and the poll count in the entry, and the ledger
has the octets the caller left there.

NOT PROVED here: `Err .InvalidState` and `Err .WouldBlock`. The text then takes the room from the ledger, but
the code leaves the entry as it was. `ProgramOf.room` holds after it only if no room of this poll count was
given on the entry, and `ProgramOf` does not say that a connection with such a room takes data and has it free.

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
    (held_ : TcpLayerTopJoin.HoldersKept p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host next.host)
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
  refine stands.program.frame_tcp rfl rows held_ places
    ⟨same.tcps, same.nm, same.shown, same.udps, same.port, same.bound, same.draft, same.drafted, same.next,
      same.udpOptions, same.leaving, same.tcpRows, same.udpRows, same.over, same.udpError, same.permitted, same.options⟩
    (fun h e named => ?_)
    ((by simp [Program.after, said] : _ = g.limit).trans stands.program.limit)
    ((by simp [Program.after, said] : _ = g.anyIp).trans stands.program.anyIp)
    ⟨now, ran, at_⟩ ⟨_, shown.addressing, rfl⟩
    ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState
      ({ g with room := put g.room handle held } : Program)).after o s step r {} g.tcpNow nothing)
    (stands.program.tcpNow.trans (congrArg (·.val) clock.symm))
    (fun polled last => by simp [Program.after, said, polls] at last)
  have is := tcp h e named
  exact
    { named := is.named
      nm := by rw [same.nm]; exact is.nm
      listens := by rw [same.listens]; exact is.listens
      icmp := by rw [same.icmp]; exact is.icmp
      abandoned := by rw [same.abandoned]; exact is.abandoned
      options := by rw [same.options]; exact is.options
      room := by rw [same.room]; exact is.room }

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

private theorem room_refused_handle {after : p.TcpTable} {handle : sockets.TcpHandle} {written : Slice U8}
    (call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Err .InvalidHandle) after) :
    after = before.sockets.tcp ∧ sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()) := by
  cases call with
  | invalidHandle refused => exact ⟨rfl, refused⟩

theorem keepsProgram_tcpSendRoom_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (lent : Slice U8)
    (back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable) (written : Slice U8)
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok (.Ok lent, back))
    (length : ∀ first, (.Ok lent : core.result.Result (Slice U8) sockets.tcp.SendError) = .Ok first →
      written.length = first.length) :
    KeepsProgram o s
      (PublicCall.tcpSendRoom (p := p) (before := before) handle minted (.Ok lent) back written ran length) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  have told_ := tells.1
  rw [said] at told_
  obtain rfl : told = { g with room := put g.room handle written.val } := told_.2.2.2.2
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  have call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Ok lent) (back (.Ok written)) :=
    .of_run p.storage.tcpEntries ran
  obtain ⟨_, _, _, _, _, _, _, _, rowsHeld⟩ := call.filled p.storage.tcpLayer
    (fun _ _ found => (open_resolution_rows_ringWf stands.reached.tcp found).1) (length lent rfl)
  obtain ⟨slot, entry, selected, wrote, epoch, now⟩ := room_written call
  have rows := sameTcpRows_of_written (before := before) wrote rfl rfl rfl
  obtain ⟨⟨count, places, isCount⟩, entries, small⟩ := stands.program.tcpPlaces.written wrote
  refine keeps_room stands shown said shown.device.choose_spec.2.2.1 ⟨rows.back, rows.forth⟩
    ((TcpLayerTopJoin.RowsKept.of_rowsHeld rowsHeld).trans (.of_rows rfl)).holders
    ⟨⟨count, ?_, isCount⟩, entries, small⟩ now ?_
  · unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory at places ⊢
    simp only [lift, Std.bind_ok] at places ⊢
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
        cases h; cases handle; simp_all
      have was := stands.program.tcp h entry (tcpNamed_of_selected minted selected)
      exact
        { named := was.named, nm := was.nm, listens := was.listens, icmp := was.icmp, abandoned := was.abandoned
          options := was.options
          room := by
            show (put g.room h written.val h).length =
              if before.sockets.tcp.epoch = (back (.Ok written)).epoch then (Slice.len lent).val else 0
            rw [epoch, ite_eq_left rfl, Slice.len_val]
            simpa [put] using length lent rfl }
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
          rw [epoch]; simpa [put, ne] using was.room }

theorem keepsProgram_tcpSendRoom_refused_handle (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable) (written : Slice U8)
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok (.Err .InvalidHandle, back))
    (length : ∀ first, (.Err .InvalidHandle : core.result.Result (Slice U8) sockets.tcp.SendError) = .Ok first →
      written.length = first.length) :
    KeepsProgram o s (PublicCall.tcpSendRoom (p := p) (before := before) handle minted (.Err .InvalidHandle) back
      written ran length) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  have told_ := tells.1
  rw [said] at told_
  obtain rfl : told = { g with room := put g.room handle [] } := told_.2.1
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  have call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Err .InvalidHandle)
      (back (.Err .InvalidHandle)) := .of_run p.storage.tcpEntries ran
  obtain ⟨same, refused⟩ := room_refused_handle call
  refine keeps_room stands shown said shown.device.choose_spec.2.2.1 ?_ (.of_rows (congrArg (·.host.rows) same))
    (same ▸ stands.program.tcpPlaces)
    (congrArg (·.now) same) ?_
  · constructor <;> rintro row e ⟨es, found, here⟩ <;> refine ⟨e, ⟨es, ?_, here⟩, rfl, rfl, rfl⟩
    · exact same ▸ found
    · exact same ▸ found
  · rintro h e ⟨minted', ⟨es, found, here⟩, tag⟩
    have named : TcpNamed before.sockets h e := ⟨minted', ⟨es, same ▸ found, here⟩, tag⟩
    have ne : h ≠ handle := by
      rintro rfl
      exact stands.program.tcp_not_refused ((stands.program.tcps h).mpr ⟨e, named⟩) refused
    have was := stands.program.tcp h e named
    exact
      { named := was.named, nm := was.nm, listens := was.listens, icmp := was.icmp, abandoned := was.abandoned
        options := was.options
        room := by
          show (put g.room handle [] h).length =
            if e.room_epoch = (back (.Err .InvalidHandle)).epoch then e.room.val else 0
          rw [same]; simpa [put, ne] using was.room }

#print axioms keepsProgram_tcpSendRoom_ok
#print axioms keepsProgram_tcpSendRoom_refused_handle

end StackAccept
