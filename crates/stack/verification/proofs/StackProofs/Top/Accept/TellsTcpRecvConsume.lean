import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.RunsAfter
import StackProofs.Top.Accept.TcpShownWritten
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Glue.PollTcpDataCases
import TcpLayer.Top.Calls.UnnamedRow

/-! # `TellsCall`: `recv_slice` and `consume`

What the two calls told their caller is true of the records. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r r' : Records}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-! ## `recv_slice` -/

/-- TCP read the row: the octets it gave are the next ones, and the host made one RECEIVE of them, or none for none. -/
private theorem tellsTcp_recvSlice_given (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {out filled : Slice U8} {at_ count : Usize} {owes : Bool}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (read : fictionet_layer_tcp.stream.Tcp.read_recv_at TcpMem before.sockets.tcp.host before.sockets.tcp.now at_ out =
      ok (.Ok (count, owes), host, filled))
    (named : tcpReadIntoCalls p.tcp p.storage.tcpLayer before.sockets.tcp at_ out = ok calls)
    (same : calls = [] → r' = r) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g told
      (.tcpTaken handle out.length (.Ok (filled.val.take count.val))) := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  rcases stands.found minted row with ⟨-, unnamed⟩ | ⟨nm, has, rfl, owns⟩
  · exact nomatch TcpTop.read_recv_at_unnamed (mtu := before.sockets.tcp.host.device_mtu) rel unnamed read
  · obtain ⟨first, second, runs⟩ := readable_ok stands.reached stands.records stands.holds nm
    obtain ⟨-, noOctet, octets⟩ :=
      TcpTop.read_recv_at_outcome_top (mtu := before.sockets.tcp.host.device_mtu) rel owns read
    obtain ⟨held, there, number, unread⟩ := TcpTop.readable_unread rel owns runs
    have made := tcpReadIntoCalls_given p.storage.tcpLayer read there
    rw [number, unread] at made
    obtain rfl := Library.ok_inj (named.symm.trans made)
    by_cases zero : count = 0#usize
    · subst zero
      obtain rfl := same (ite_eq_left rfl)
      rw [ite_eq_left rfl]
      refine ⟨_, by simp, nm, has, .inl (by simp), ⟨[], rfl, by simp⟩, fun _ => ?_, rfl⟩
      rcases Nat.eq_zero_or_pos out.length with noRoom | room
      · exact .inl noRoom
      · obtain ⟨quiet, empty⟩ := noOctet owes rfl room
        exact .inr (noneYet_of_read_refusal_none stands.reached stands.records stands.holds stands.program has runs
          (empty _ _ runs) quiet)
    · rw [ite_eq_right zero]
      have some_ : 0 < count.val := Nat.pos_of_ne_zero fun none_ => zero (UScalar.eq_of_val_eq none_)
      obtain ⟨fits, gives⟩ := octets count owes rfl some_
      obtain ⟨is, -⟩ := gives _ _ runs
      have size := stands.read_size minted row read
      refine ⟨_, size.trans_le fits, nm, has, agree_with_shown stands.reached stands.records stands.holds stands.program has
        owns runs (by rw [is]; exact List.take_prefix _ _), ⟨[filled.val.take count.val],
          congrArg (fun octets => [UserCall.received nm octets]) is.symm, by simp⟩, fun nil => ?_, rfl⟩
      rw [nil] at size
      exact absurd size (Nat.ne_of_lt some_)

/-- Nothing is ready and more may come. -/
private theorem tellsTcp_recvSlice_waits (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) (out : Slice U8) {at_ : Usize}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (ready : fictionet_layer_tcp.stream.Tcp.row_ready TcpMem before.sockets.tcp.host at_ = ok false)
    (may : fictionet_layer_tcp.stream.Tcp.row_may_recv TcpMem before.sockets.tcp.host at_ = ok true) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told
      (.tcpTaken handle out.length (.Ok (out.val.take (0#usize).val))) := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  rcases stands.found minted row with ⟨-, unnamed⟩ | ⟨nm, has, rfl, owns⟩
  · exact nomatch Library.ok_inj (may.symm.trans (TcpTop.row_may_recv_unnamed
      (s := tcpAtMtu before.sockets.tcp.host s.mtu) rel unnamed))
  · obtain ⟨first, second, runs⟩ := readable_ok stands.reached stands.records stands.holds nm
    obtain ⟨empty, going, log⟩ := TcpTop.row_may_recv_none_yet rel owns ready may
    have none_ := noneWaits_of_empty_readable rel owns runs (empty _ _ runs)
    exact ⟨_, by simp, nm, has, .inl (by simp), ⟨[], rfl, by simp⟩,
      fun _ => .inr ⟨shown_nil_of_noneWaits stands.program has none_ going, none_, connectionNow_of_log log⟩, rfl⟩

/-- TCP refused to read the row, or it listens. -/
private theorem receiveRefused_of_read (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {out filled : Slice U8} {at_ : Usize} {why : TcpError}
    {e : sockets.tcp.RecvError} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (read : fictionet_layer_tcp.stream.Tcp.read_recv_at TcpMem before.sockets.tcp.host before.sockets.tcp.now at_ out =
      ok (.Err why, host, filled)) (mapped : sockets.tcp_data.recv_error why = ok e) :
    ReceiveRefused codeOffsets s r g handle none e := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  rcases stands.found minted row with ⟨none_, unnamed⟩ | ⟨nm, has, rfl, owns⟩
  · obtain rfl := core.result.Result.Err.inj
      (TcpTop.read_recv_at_unnamed (mtu := before.sockets.tcp.host.device_mtu) rel unnamed read)
    unfold sockets.tcp_data.recv_error at mapped
    obtain rfl := Library.ok_inj mapped
    exact .never none_
  · obtain ⟨first, second, runs⟩ := readable_ok stands.reached stands.records stands.holds nm
    obtain ⟨refusal, empty⟩ :=
      (TcpTop.read_recv_at_outcome_top (mtu := before.sockets.tcp.host.device_mtu) rel owns read).1 why rfl
    exact receiveRefused_of_read_refusal stands.reached stands.records stands.holds has owns runs (empty _ _ runs) refusal
      mapped none

theorem tellsCall_tcpRecvSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
    (ran : sockets.calls.TcpCallsMutATcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)) :
    TellsCall codeOffsets s
      (PublicCall.tcpRecvSlice (p := p) (before := before) handle minted out answer next filled ran) := by
  rw [StackEffect.tcp_view_recv_slice] at ran
  obtain ⟨calls, made, case_⟩ := tcp_recv_slice_cases p.storage.tcpLayer ran
  refine tellsCall_tcp made fun steps step stands _ silent _ _ => ?_
  cases case_ with
  | unknown row =>
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .handle fun held => stands.program.tcp_not_refused held row⟩
  | waits row ready may =>
    rw [Records.and_silent _ silent rfl]
    exact tellsTcp_recvSlice_waits stands minted _ row ready may step
  | listens row listens =>
    rw [Records.and_silent _ silent rfl]
    refine ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, ?_⟩
    rcases stands.found minted row with ⟨none_, -⟩ | ⟨nm, has, rfl, owns⟩
    · exact .never none_
    · obtain ⟨first, second, runs⟩ := readable_ok stands.reached stands.records stands.holds nm
      exact receiveRefused_of_listen stands.reached stands.records stands.holds has owns runs listens none
  | given row read named =>
    exact tellsTcp_recvSlice_given stands minted row read named (Records.and_silent _ silent) step
  | refused row read mapped =>
    rw [Records.and_silent _ silent rfl]
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl,
      receiveRefused_of_read stands minted row read mapped⟩

/-! ## `consume` -/

/-- The host took the octets the caller had read in place, and they are what it was shown. -/
private theorem tellsTcp_consume_took (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {at_ count : Usize} {nm : TcpName}
    {first second : Slice U8} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (ofRow : sockets.tcp_data.TcpSockets.recv_name p.tcp before.sockets.tcp at_ = ok (.Ok nm)) (some_ : 0 < count.val)
    (runs : fictionet_layer_tcp.stream.Tcp.readable TcpMem before.sockets.tcp.host nm = ok (first, second))
    (fits : count.val ≤ first.val.length + second.val.length)
    (called : fictionet_layer_tcp.Tcp.host_call TcpMem before.sockets.tcp.host before.sockets.tcp.now (.ReceiveRead nm count) =
      ok (answer, host)) (r' : Records) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r' step
      (userCalls (tcpHostEvents [(.inl (.ReceiveRead nm count, tcpNoOctets), .inl (answer, first.val ++ second.val))]))
      g told (.tcpConsume handle count (.Ok ())) := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have has : g.nm handle = some nm := recv_name_says stands.program minted row ofRow
  have owns := TcpTop.readable_nonempty_owns rel runs
    (List.ne_nil_of_length_pos (by rw [List.length_append]; exact some_.trans_le fits))
  have ignores := tcp_host_call_ignores_mtu (mem := TcpMem) before.sockets.tcp.now (.ReceiveRead nm count)
    (fun _ _ _ _ _ is => nomatch is)
  obtain rfl := TcpTop.host_receive_answer_of_readable rel runs some_ fits (ignores.at called s.mtu)
  have size : ((first.val ++ second.val).take count.val).length = count.val := by
    rw [List.length_take, List.length_append]; omega
  exact ⟨_, nm, _, has, size,
    agree_with_shown stands.reached stands.records stands.holds stands.program has owns runs (List.take_prefix _ _),
    ⟨[(first.val ++ second.val).take count.val], rfl, by simp⟩, rfl⟩

/-- `consume` takes any count of octets that wait and that the program was shown: they lie in the first run, or
`peek_slice` wrote how many it showed. -/
private theorem StandsWith.shown_given (stands : StandsWith codeOffsets s n before m g r) {handle : sockets.TcpHandle}
    {at_ shown count : Usize} {nm : TcpName} {first second : Slice U8} {octets : List U8}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (runs : fictionet_layer_tcp.stream.Tcp.readable TcpMem before.sockets.tcp.host nm = ok (first, second))
    (showed : sockets.tcp_data.TcpSockets.shown_at p.tcp before.sockets.tcp at_ = ok shown) (has : g.nm handle = some nm)
    (may : Receivable codeOffsets s r nm octets) (saw : count.val ≤ (g.shown handle).length)
    (size : octets.length = count.val) : StackEffect.TcpGiven first second shown count := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have waits := (readable_prefix_of_receivable rel (stands.program.row_owns stands.table has) runs may).length_le
  rw [size, List.length_append] at waits
  by_cases none_ : first.val ++ second.val = []
  · obtain ⟨no, no'⟩ := List.append_eq_nil_iff.mp none_
    exact .inl (by simpa [no, no', Slice.length] using waits)
  obtain ⟨e, named⟩ := (stands.program.tcps handle).mp (stands.program.tcpTable.name_row has).1
  obtain rfl := Library.ok_inj (showed.symm.trans
    (named.2.1.shown_at (by rw [tcp_row_of_slot row, u32_cast_usize_val])))
  refine ((stands.program.ahead handle e nm named has).shown (stands.shown_fits has runs none_)).symm.imp
    (fun holds => ?_) fun marks => ⟨saw.trans marks, waits⟩
  exact TcpTop.RunHolds.le_first (s := tcpAtMtu before.sockets.tcp.host s.mtu) (holds.mono saw) rel runs waits

theorem tellsCall_tcpConsume (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.RecvError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    TellsCall codeOffsets s
      (PublicCall.tcpConsume (p := p) (before := before) handle minted count answer next ran) := by
  rw [StackEffect.tcp_view_consume] at ran
  obtain ⟨calls, made, case_⟩ := tcp_consume_cases ran
  refine tellsCall_tcp made fun steps step stands _ silent _ _ => ?_
  cases case_ with
  | unknown row =>
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .handle fun held => stands.program.tcp_not_refused held row⟩
  | unnamed row ofRow =>
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .never (recv_name_says stands.program minted row ofRow)⟩
  | nothing row ofRow zero =>
    subst zero
    exact ⟨_, _, [], recv_name_says stands.program minted row ofRow, rfl, .inl List.nil_prefix, ⟨[], rfl, rfl⟩,
      rfl⟩
  | past row ofRow runs showed over =>
    rw [Records.and_silent _ silent rfl]
    refine ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .count count rfl fun nm is octets size => ?_⟩
    obtain rfl := Option.some.inj ((recv_name_says stands.program minted row ofRow).symm.trans is)
    exact not_and_or.mp fun ⟨may, front⟩ =>
      over (stands.shown_given row runs showed is may (size ▸ front.length_le) size)
  | took row ofRow some_ runs fits called =>
    exact tellsTcp_consume_took stands minted row ofRow some_ runs fits called _ step

#print axioms tellsCall_tcpRecvSlice
#print axioms tellsCall_tcpConsume

end StackAccept
