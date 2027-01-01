import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsCommit
import StackProofs.Top.Glue.PollTcpDataCases
import StackProofs.Top.Glue.PollTcpTableRanSendWritten
import TcpLayer.Top.Calls.SendAnyMtu
import TcpLayer.Top.Calls.UnnamedRow

/-! # `TellsCall`: `send_slice`, `send_room` and `send_written`

What the three calls told their caller is true of the records, for every answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile} {before : p.State} {m m' : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r r' : Records}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- `send_slice` took octets: all, or some, as many as filled the buffer. The host made one SEND of them, or none for
none. -/
private theorem tellsTcp_sendSlice_taken (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {data : Slice U8} {count at_ : Usize}
    {next : p.TcpTable} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (wrote : fictionet_layer_tcp.stream.Tcp.write_send_at TcpMem before.sockets.tcp.host before.sockets.tcp.now at_ data =
      ok (.Ok count, next.host))
    (named : tcpWriteCalls TcpMem before.sockets.tcp.host before.sockets.tcp.now at_ data = ok calls)
    (some_ : count = 0#usize → data.val = [])
    (reached' : PublicReached p (before.withTcp next) m') (records' : RecordsOf n m' r') (holds' : HoldsSettings s m')
    (step : Step) :
    ∃ told, TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g told
      (.tcpSend handle data.val (.Ok count)) := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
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
      · refine .inr ⟨Nat.pos_of_ne_zero fun zero => all ?_, nm, has, connectionNow_of_log
          (full (tcpRel_of_reached reached' records' holds') (Nat.lt_of_le_of_ne fits all))⟩
        rw [zero, Slice.length, some_ (UScalar.eq_of_val_eq zero)]; rfl
    · split
      next zero => exact ⟨[], rfl, by simp [zero]⟩
      next =>
        exact ⟨[data.val.take count.val], congrArg (fun octets => [UserCall.sent nm octets]) (Slice.from_val _ _),
          by simp⟩

/-- `send_slice` took none of the octets: the buffer is full. -/
private theorem tellsTcp_sendSlice_full (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {data : Slice U8} {at_ : Usize} {next : p.TcpTable}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (wrote : fictionet_layer_tcp.stream.Tcp.write_send_at TcpMem before.sockets.tcp.host before.sockets.tcp.now at_ data =
      ok (.Ok 0#usize, next.host)) (given : data.val ≠ [])
    (reached' : PublicReached p (before.withTcp next) m') (records' : RecordsOf n m' r) (holds' : HoldsSettings s m')
    (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpSend handle data.val (.Err .WouldBlock)) := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have wrote' := TcpTop.write_send_at_any_mtu wrote s.mtu
  rcases stands.found minted row with ⟨-, unnamed⟩ | ⟨nm, has, rfl, owns⟩
  · exact (TcpTop.write_send_at_unnamed rel unnamed wrote').elim
  · obtain ⟨-, -, full⟩ := TcpTop.write_send_at_ok_log rel owns wrote'
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .full ⟨nm, has, connectionNow_of_log
      (full (tcpRel_of_reached reached' records' holds') (List.length_pos_iff.mpr given))⟩ rfl⟩

/-- `send_slice` took nothing: the connection takes no data, or its sequence numbers are used up. -/
private theorem tellsTcp_sendSlice_refused (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {data : Slice U8} {at_ : Usize} {why : TcpError}
    {next : p.TcpTable}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (wrote : fictionet_layer_tcp.stream.Tcp.write_send_at TcpMem before.sockets.tcp.host before.sockets.tcp.now at_ data =
      ok (.Err why, next.host)) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpSend handle data.val (.Err .InvalidState)) := by
  refine ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, ?_⟩
  rcases stands.found minted row with ⟨none_, -⟩ | ⟨nm, has, rfl, owns⟩
  · exact .state fun _ is => nomatch none_.symm.trans is
  · have rel := tcpRel_of_reached stands.reached stands.records stands.holds
    rcases TcpTop.write_send_at_err_refused rel owns
      (TcpTop.write_send_at_any_mtu wrote s.mtu) with takesNone | used
    · refine .state fun _ is => ?_
      obtain rfl := Option.some.inj (has.symm.trans is)
      simpa only [takesData_log] using connectionNow_of_log takesNone
    · exact .positions ⟨nm, has, connectionNow_of_log used⟩

theorem tellsCall_tcpSendSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.SendError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)) :
    TellsCall codeOffsets s
      (PublicCall.tcpSendSlice (p := p) (before := before) handle minted data answer next ran) := by
  rw [StackEffect.tcp_view_send_slice] at ran
  obtain ⟨calls, made, case_⟩ := tcp_send_slice_cases p.storage.tcpLayer ran
  refine tellsCall_tcp made fun steps step stands _ silent _ reached records => ?_
  cases case_ with
  | unknown row =>
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .handle fun held => stands.program.tcp_not_refused held row⟩
  | full row wrote given =>
    rw [Records.and_silent _ silent rfl] at records ⊢
    exact tellsTcp_sendSlice_full stands minted row wrote given reached records { stands.holds with } step
  | taken row wrote named some_ =>
    exact tellsTcp_sendSlice_taken stands minted row wrote named some_ reached records { stands.holds with } step
  | refused row wrote =>
    rw [Records.and_silent _ silent rfl]
    exact tellsTcp_sendSlice_refused stands minted row wrote step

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
    dsimp only at ran
    split at ran
    · rw [core.result.Result.Ok.inj (Library.ok_inj ran)]
    · cases Library.ok_inj ran

/-- `send_room` lent room: the connection takes data. -/
private theorem tellsTcp_sendRoom_ok (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {lent written : Slice U8} {after : p.TcpTable}
    (call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Ok lent) after)
    (length : written.length = lent.length) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpRoom handle (.Ok written.val)) := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  cases call with
  | room selected names state _ nonempty _ _ =>
    have has := send_name_says stands.program minted selected.selected names.ran
    obtain ⟨takes, going⟩ := TcpTop.row_takes_send_takes_data rel (stands.program.row_owns stands.table has)
      (by rw [names.row]; exact state)
    exact ⟨_, rfl, g_over_none_of_not_ended stands.program has going,
      List.ne_nil_of_length_pos (Nat.lt_of_lt_of_eq nonempty length.symm),
      ⟨_, has, by simpa only [takesData_log] using connectionNow_of_log takes⟩, rfl⟩

/-- `send_room` had no room: the buffer is full. -/
private theorem tellsTcp_sendRoom_full (stands : StandsWith codeOffsets s n before m g r)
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
      (tcpRel_of_reached stands.reached stands.records stands.holds)
      (stands.program.row_owns stands.table has) (by rw [names.row]; exact state) lends' none_)⟩ rfl⟩

/-- `send_room` found a connection that takes no data, or one whose sequence numbers are used up. -/
private theorem tellsTcp_sendRoom_state (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {written : Slice U8} {after : p.TcpTable}
    (call : TcpSendRoomCall p.tcp before.sockets.tcp handle written (.Err .InvalidState) after) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpRoom handle (.Err .InvalidState)) := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  cases call with
  | @noConnection slot entry selected unnamed =>
    refine ⟨_, rfl, rfl, .state fun nm has => ?_⟩
    simp only [takesData_log]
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
    have has := send_name_says stands.program minted selected.selected names.ran
    rcases TcpTop.row_takes_send_false_refused rel (stands.program.row_owns stands.table has)
      (by rw [names.row]; exact state) with takesNone | used
    · refine ⟨_, rfl, rfl, .state fun _ is => ?_⟩
      obtain rfl := Option.some.inj (has.symm.trans is)
      simp only [takesData_log]
      exact connectionNow_of_log takesNone
    · exact ⟨_, rfl, rfl, .positions ⟨_, has, connectionNow_of_log used⟩⟩

theorem tellsCall_tcpSendRoom (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8) sockets.tcp.SendError)
    (back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable) (written : Slice U8)
    (ran : sockets.calls.TcpCallsMutATcpSockets.send_room p.tcp before.sockets.tcp handle = ok (answer, back))
    (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    TellsCall codeOffsets s
      (PublicCall.tcpSendRoom (p := p) (before := before) handle minted answer back written ran length) := by
  rw [StackEffect.tcp_view_send_room] at ran
  refine tellsCall_tcp (calls := []) rfl fun steps step stands _ silent _ _ _ => ?_
  rw [Records.and_silent _ silent rfl]
  have call := TcpSendRoomCall.of_run p.storage.tcpEntries (written := written) ran
  cases answer with
  | Ok lent => exact tellsTcp_sendRoom_ok stands minted call (length lent rfl) step
  | Err e =>
    cases e with
    | InvalidHandle =>
      generalize back _ = after at call
      cases call with
      | invalidHandle row =>
        exact ⟨_, rfl, rfl, .handle fun held => stands.program.tcp_not_refused held row⟩
    | WouldBlock => exact tellsTcp_sendRoom_full stands minted call step
    | InvalidState => exact tellsTcp_sendRoom_state stands minted call step
    | InvalidCount =>
      generalize back _ = after at call
      cases call

/-- A count within the room of the ledger is taken: the room stands in the code. -/
private theorem written_taken (stands : StandsWith codeOffsets s n before m g r) {handle : sockets.TcpHandle}
    {count : Usize} (positive : count ≠ 0#usize) (fits : count.val ≤ (g.room handle).length)
    {answer : core.result.Result Unit sockets.tcp.SendError} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    answer = .Ok () ∧ handle ∈ g.tcps ∧ ∃ loan : TcpRoomLoan, loan.handle = handle ∧
      loan.written.val = g.room handle ∧ TcpRoomStands p.tcp p.storage.tcpLayer loan before.sockets.tcp := by
  obtain ⟨held, loan, rfl, octets, lent⟩ := stands.lent handle fun none_ =>
    positive (UScalar.eq_of_val_eq (Nat.le_zero.mp (by simpa [none_] using fits)))
  obtain ⟨_, _, _, _, ran', -, -, -, taken, -⟩ := lent.commit p.storage.tcpLayer p.storage.tcpEntries
    (fun _ _ place owned => (TcpTop.row_wf_of_rel stands.reached.tcp.1 place owned).1) count
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (ran.symm.trans ran')
  exact ⟨taken.mpr (fits.trans_eq (congrArg List.length octets).symm), held, loan, rfl, octets, lent⟩

/-- `send_written` of a count within the room: one SEND of the octets the program left there. -/
private theorem tellsTcp_sendWritten_called (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {count slot : Usize} {entry : sockets.TcpEntry}
    {nm : TcpName} {conn : fictionet_layer_tcp.conn.Conn _ _}
    (selected : StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp handle slot entry)
    (positive : count ≠ 0#usize) (fits : count.val ≤ (g.room handle).length)
    (named : TcpSendNamed p.tcp before.sockets.tcp slot entry nm)
    (read : fictionet_core.layer.Rows.row (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.sockets.tcp.host.rows slot = ok (some conn)) {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (.Ok (), next))
    (step : Step) :
    ∃ told, TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents [(.inl (.SendWritten nm count false,
        tcpWrittenOctets (TcpLayerTopInv.bufLaw p.storage.tcpLayer) conn.send_buffer count), .inl (.Taken, []))]))
      g told (.tcpWritten handle count (.Ok ())) := by
  obtain ⟨-, held, loan, rfl, octets, lent⟩ := written_taken stands positive fits ran
  obtain ⟨_, selected', _⟩ := lent.entry
  obtain rfl : slot = loan.slot := UScalar.eq_of_val_eq (selected.row.trans selected'.row.symm)
  obtain ⟨_, read', -, -, takes, run⟩ := lent.row
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
  have has := send_name_says stands.program minted selected.selected named.ran
  obtain ⟨_, asked, yes⟩ := TcpTop.row_takes_send_iff p.storage.tcpLayer read
  obtain ⟨-, going⟩ := TcpTop.row_takes_send_takes_data
    (tcpRel_of_reached stands.reached stands.records stands.holds) (stands.program.row_owns stands.table has)
    (by rw [named.row]; exact asked.trans (congrArg ok (yes.mpr ⟨_, rfl, takes⟩)))
  have within : count.val ≤ loan.written.length := fits.trans_eq (congrArg List.length octets).symm
  have sent := (tcpWrittenOctets_val _ _ (within.trans (run.whole ▸ Nat.min_le_left _ _))).trans (run.tail within)
  rw [octets] at sent
  exact ⟨_, held, fits, rfl, .inr ⟨g_over_none_of_not_ended stands.program has going, nm, has,
    [_], congrArg (fun octets => [UserCall.sent nm octets]) sent, by simp⟩⟩

theorem tellsCall_tcpSendWritten (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.SendError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    TellsCall codeOffsets s
      (PublicCall.tcpSendWritten (p := p) (before := before) handle minted count answer next ran) := by
  rw [StackEffect.tcp_view_send_written] at ran
  obtain ⟨calls, made, case_⟩ := tcp_send_written_cases (laws := p.storage.tcpLayer) p.storage.tcpEntries ran
  refine tellsCall_tcp made @fun _ m g _ steps step stands _ _ _ _ _ => ?_
  have room {slot entry} (selected : StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp handle slot entry) :=
    (stands.program.tcp _ _ (tcpNamed_of_selected minted selected)).room
  cases case_ with
  | unknown row =>
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .handle fun held => stands.program.tcp_not_refused held row⟩
  | zero selected none_ =>
    subst none_
    exact ⟨_, (stands.program.tcps _).mpr ⟨_, tcpNamed_of_selected minted selected⟩, Nat.zero_le _, rfl,
      .inl ⟨rfl, rfl⟩⟩
  | short selected positive past =>
    refine ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .count count rfl ?_⟩
    rw [room selected]
    split
    next now => exact past.resolve_left (not_not.mpr now)
    next => exact Nat.pos_of_ne_zero fun none_ => positive (UScalar.eq_of_val_eq none_)
  | noConnection selected positive current fits =>
    cases (written_taken stands positive (by rw [room selected, ite_eq_left current]; exact fits) ran).1
  | @called _ _ _ said _ selected positive current fits named read _ =>
    have fits : count.val ≤ (g.room handle).length := by rw [room selected, ite_eq_left current]; exact fits
    obtain rfl : said = .Taken := by
      have taken := (written_taken stands positive fits ran).1
      cases said <;> simp_all [tcpWrittenAnswer]
    exact tellsTcp_sendWritten_called stands minted selected positive fits named read ran step

#print axioms tellsCall_tcpSendSlice
#print axioms tellsCall_tcpSendRoom
#print axioms tellsCall_tcpSendWritten

end StackAccept
