import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollTcpDataCases
import TcpLayer.Top.Calls.SendAnyMtu
import TcpLayer.Top.Calls.UnnamedRow

/-! # `TellsCall`: `send_slice` and `send_room`

What the two calls told their caller is true of the records, for every answer but one.

One premise is an OPEN FACT, not proved of a run: `sized`, that every send buffer is as long as the settings ask
(`send_slice` answering `Err .InvalidState`). TCP's relation gives only that it is no shorter.

NOT PROVED here:
* `send_written`, whatever it answers.
* `send_room` answering `Err .InvalidState` in `SynSent` or `SynReceived`, which `notOpening` leaves out. The clause
  is false of the code there: `row_may_send` gives `false` while `takesData` holds. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m m' : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r r' : Records}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- `send_slice` took octets: all, or as many as filled the buffer. The host made one SEND of them, or none for none. -/
private theorem tellsTcp_sendSlice_taken (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {data : Slice U8} {count at_ : Usize}
    {next : p.TcpTable} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (wrote : fictionet_layer_tcp.stream.Tcp.write_send_at TcpMem before.sockets.tcp.host at_ data =
      ok (.Ok count, next.host))
    (named : tcpWriteCalls TcpMem before.sockets.tcp.host at_ data = ok calls)
    (reached' : PublicReached p (before.withTcp next) m') (records' : RecordsOf n m' r') (base' : BaseAsAsked s m')
    (step : Step) :
    ∃ told, TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g told
      (.tcpSend handle data.val (.Ok count)) := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  have wrote' := TcpTop.write_send_at_any_mtu wrote s.mtu
  rcases stands.found minted row with ⟨-, unnamed⟩ | ⟨nm, has, rfl, owns⟩
  · exact (TcpTop.write_send_at_unnamed rel unnamed wrote').elim
  · obtain ⟨fits, going, full⟩ := TcpTop.write_send_at_ok_log rel owns wrote'
    obtain ⟨-, held, there, number, -⟩ := owns
    have made := tcpWriteCalls_taken wrote there
    rw [number] at made
    obtain rfl := Library.ok_inj (named.symm.trans made)
    refine ⟨_, g_over_none_of_not_ended stands.program has going, fits, rfl, ?_, nm, has, ?_⟩
    · by_cases all : count.val = data.length
      · exact .inl all
      · exact .inr ⟨nm, has, connectionNow_of_log
          (full (tcpRel_of_reached reached' records' base') (Nat.lt_of_le_of_ne fits all))⟩
    · split
      next zero => exact ⟨[], rfl, by simp [zero]⟩
      next =>
        exact ⟨[data.val.take count.val], congrArg (fun octets => [UserCall.sent nm octets]) (Slice.from_val _ _),
          by simp⟩

/-- `send_slice` took nothing: the connection takes no data, or its sequence numbers are used up. -/
private theorem tellsTcp_sendSlice_refused (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {data : Slice U8} {at_ : Usize} {why : TcpError}
    {next : p.TcpTable}
    (sized : ∀ slot, TcpTop.RowSendSized TcpMem before.sockets.tcp.host slot s.tcp.send_bytes)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (wrote : fictionet_layer_tcp.stream.Tcp.write_send_at TcpMem before.sockets.tcp.host at_ data =
      ok (.Err why, next.host)) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpSend handle data.val (.Err .InvalidState)) := by
  refine ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, ?_⟩
  rcases stands.found minted row with ⟨none_, -⟩ | ⟨nm, has, rfl, owns⟩
  · exact .state fun _ is => nomatch none_.symm.trans is
  · rcases TcpTop.write_send_at_err_refused (tcpRel_of_reached stands.reached stands.records base) owns (sized nm.row)
      (TcpTop.write_send_at_any_mtu wrote s.mtu) with takesNone | used
    · refine .state fun _ is => ?_
      obtain rfl := Option.some.inj (has.symm.trans is)
      exact connectionNow_of_log takesNone
    · exact .positions ⟨nm, has, connectionNow_of_log used⟩

theorem tellsCall_tcpSendSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.SendError) (next : p.TcpTable)
    (ran : sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next))
    (sized : answer = .Err .InvalidState →
      ∀ slot, TcpTop.RowSendSized TcpMem before.sockets.tcp.host slot s.tcp.send_bytes) :
    TellsCall codeOffsets s
      (PublicCall.tcpSendSlice (p := p) (before := before) handle minted data answer next ran) := by
  obtain ⟨calls, made, case_⟩ := tcp_send_slice_cases p.storage.tcpLayer ran
  refine tellsCall_tcp made fun steps step stands base _ silent reached records => ?_
  cases case_ with
  | unknown row =>
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .handle fun held => stands.program.tcp_not_refused held row⟩
  | taken row wrote named =>
    exact tellsTcp_sendSlice_taken stands base minted row wrote named reached records (base.same rfl) step
  | refused row wrote =>
    rw [Records.and_silent _ silent rfl]
    exact tellsTcp_sendSlice_refused stands base minted (sized rfl) row wrote step

/-- `send_name` reads the connection the program knows for the handle. -/
private theorem send_name_says (program : ProgramOf codeOffsets s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {slot : Usize} {nm : TcpName}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
    (ran : sockets.tcp_calls.TcpSockets.send_name p.tcp before.sockets.tcp slot = ok (.Ok nm)) :
    g.nm handle = some nm := by
  unfold sockets.tcp_calls.TcpSockets.send_name at ran
  rw [program.tcp_name_at minted row, Std.bind_ok] at ran
  cases has : g.nm handle with
  | none =>
    rw [has] at ran
    cases Library.ok_inj ran
  | some _ =>
    rw [has] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · rw [core.result.Result.Ok.inj (Library.ok_inj ran)]
    · cases Library.ok_inj ran

/-- `send_room` lent room: the connection takes data. -/
private theorem tellsTcp_sendRoom_ok (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {lent written : Slice U8} {after : p.TcpTable}
    (call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Ok lent) after)
    (length : written.length = lent.length) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpRoom handle (.Ok written.val)) := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  cases call with
  | room selected names state _ nonempty _ _ =>
    have has := send_name_says stands.program minted selected.selected names.ran
    obtain ⟨takes, going⟩ := TcpTop.row_may_send_takes_data rel (stands.program.row_owns stands.table has)
      (by rw [names.row]; exact state)
    exact ⟨_, rfl, g_over_none_of_not_ended stands.program has going,
      List.ne_nil_of_length_pos (Nat.lt_of_lt_of_eq nonempty length.symm),
      ⟨_, has, connectionNow_of_log takes⟩, rfl⟩

/-- `send_room` had no room: the buffer is full. -/
private theorem tellsTcp_sendRoom_full (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {written : Slice U8} {after : p.TcpTable}
    (call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Err .WouldBlock) after) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpRoom handle (.Err .WouldBlock)) := by
  cases call with
  | @full slot entry connection runs _ selected names state lends empty =>
    have has := send_name_says stands.program minted selected.selected names.ran
    have none_ : runs = none ∨ ∃ a b, runs = some (a, b) ∧ a.length = 0 := by
      cases runs with
      | none => exact .inl rfl
      | some pair => exact .inr ⟨pair.1, pair.2, rfl, empty pair.1 pair.2 rfl⟩
    obtain ⟨_, lends'⟩ := TcpTop.send_room_any_mtu lends s.mtu
    exact ⟨_, rfl, rfl, .full ⟨_, has, connectionNow_of_log (TcpTop.send_room_full_log
      (tcpRel_of_reached stands.reached stands.records base)
      (stands.program.row_owns stands.table has) (by rw [names.row]; exact state) lends' none_)⟩ rfl⟩

/-- `send_room` found a connection that takes no data. -/
private theorem tellsTcp_sendRoom_state (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {written : Slice U8} {after : p.TcpTable}
    (notOpening : ∀ at_, sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_) →
      fictionet_layer_tcp.stream.Tcp.row_state TcpMem before.sockets.tcp.host at_ ≠ ok (some .SynSent) ∧
      fictionet_layer_tcp.stream.Tcp.row_state TcpMem before.sockets.tcp.host at_ ≠ ok (some .SynReceived))
    (call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Err .InvalidState) after) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpRoom handle (.Err .InvalidState)) := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  refine ⟨_, rfl, rfl, .state fun nm has => ?_⟩
  cases call with
  | @noConnection slot entry selected unnamed =>
    unfold sockets.tcp_calls.TcpSockets.send_name at unnamed
    rw [stands.program.tcp_name_at minted selected.selected, has, Std.bind_ok] at unnamed
    obtain ⟨status, asked, unnamed⟩ := Library.bind_ok_inv unnamed
    cases status with
    | some _ => simp at unnamed
    | none =>
      obtain ⟨cs, c, log, inNames, reads, now, first, over⟩ :=
        TcpTop.status_none_closed_log rel (stands.program.row_owns stands.table has) asked
      exact connectionNow_of_log ⟨cs, c, log, inNames, reads, now, first,
        fun takes => nomatch over.symm.trans takes.2.1⟩
  | notSending selected names state =>
    obtain rfl := Option.some.inj (has.symm.trans (send_name_says stands.program minted selected.selected names.ran))
    refine connectionNow_of_log (TcpTop.row_may_send_false_takes_no_data rel
      (stands.program.row_owns stands.table has) (by rw [names.row]; exact state) ?_)
    rw [names.row]
    exact notOpening _ selected.selected

theorem tellsCall_tcpSendRoom (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8) sockets.tcp.SendError)
    (back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable) (written : Slice U8)
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok (answer, back))
    (length : ∀ lent, answer = .Ok lent → written.length = lent.length)
    (notOpening : answer = .Err .InvalidState →
      ∀ at_, sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_) →
        fictionet_layer_tcp.stream.Tcp.row_state TcpMem before.sockets.tcp.host at_ ≠ ok (some .SynSent) ∧
        fictionet_layer_tcp.stream.Tcp.row_state TcpMem before.sockets.tcp.host at_ ≠ ok (some .SynReceived)) :
    TellsCall codeOffsets s
      (PublicCall.tcpSendRoom (p := p) (before := before) handle minted answer back written ran length) := by
  refine tellsCall_tcp (calls := []) rfl fun steps step stands base _ silent _ _ => ?_
  rw [Records.and_silent _ silent rfl]
  have call := TcpSendRoomCall.of_run p.storage.tcpEntries (written := written) ran
  cases answer with
  | Ok lent => exact tellsTcp_sendRoom_ok stands base minted call (length lent rfl) step
  | Err e =>
    cases e with
    | InvalidHandle =>
      generalize back _ = after at call
      cases call with
      | invalidHandle row =>
        exact ⟨_, rfl, rfl, .handle fun held => stands.program.tcp_not_refused held row⟩
    | WouldBlock => exact tellsTcp_sendRoom_full stands base minted call step
    | InvalidState => exact tellsTcp_sendRoom_state stands base minted (notOpening rfl) call step
    | InvalidCount =>
      generalize back _ = after at call
      cases call

#print axioms tellsCall_tcpSendSlice
#print axioms tellsCall_tcpSendRoom

end StackAccept
