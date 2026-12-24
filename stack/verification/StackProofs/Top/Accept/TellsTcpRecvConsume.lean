import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollTcpDataCases
import TcpLayer.Top.Calls.TakenOwns

/-! # `TellsCall`: `recv_slice` and `consume`

What the two calls told their caller is true of the records, for every answer but one.

Without an open premise: `recv_slice` answering `Err .InvalidHandle` or `Ok` with octets, and `consume` answering
`Ok`, `Err .InvalidHandle` or `Err .InvalidState`. For the other answers a premise stands that is an OPEN FACT, not
proved of a run: `holds` (`HoldsItsRow`).

NOT PROVED here: `consume` answering `Err .InvalidCount` where the unread octets wrap in the ring and the count is
past the first run but not past both, which `overAll` leaves out. -/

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
private theorem tellsTcp_recvSlice_given (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {out filled : Slice U8} {at_ count : Usize} {owes : Bool}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (read : fictionet_layer_tcp.stream.Tcp.read_recv_at TcpMem before.sockets.tcp.host at_ out =
      ok (.Ok (count, owes), host, filled))
    (named : tcpReadIntoCalls p.tcp p.storage.tcpLayer before.sockets.tcp at_ out = ok calls)
    (same : calls = [] → r' = r) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g told
      (.tcpTaken handle out.length (.Ok (filled.val.take count.val))) := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  rcases stands.found minted row with ⟨-, unnamed⟩ | ⟨nm, has, rfl, numbered⟩
  · exact nomatch TcpTop.read_recv_at_unnamed (mtu := before.sockets.tcp.host.device_mtu) rel unnamed read
  · have owns := TcpTop.read_recv_at_ok_owns (mtu := before.sockets.tcp.host.device_mtu) rel numbered read
    obtain ⟨first, second, runs⟩ := readable_ok stands.reached stands.records base nm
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
        exact .inr (noneYet_of_read_refusal_none stands.reached stands.records base stands.program has runs
          (empty _ _ runs) quiet)
    · rw [ite_eq_right zero]
      have some_ : 0 < count.val := Nat.pos_of_ne_zero fun none_ => zero (UScalar.eq_of_val_eq none_)
      obtain ⟨fits, gives⟩ := octets count owes rfl some_
      obtain ⟨is, held⟩ := gives _ _ runs
      have size : (filled.val.take count.val).length = count.val := by rw [is, List.length_take]; omega
      refine ⟨_, size.trans_le fits, nm, has, agree_with_shown stands.reached stands.records base stands.program has
        owns runs (by rw [is]; exact List.take_prefix _ _), ⟨[filled.val.take count.val],
          congrArg (fun octets => [UserCall.received nm octets]) is.symm, by simp⟩, fun nil => ?_, rfl⟩
      rw [nil] at size
      exact absurd size (Nat.ne_of_lt some_)

/-- Nothing is ready and more may come. -/
private theorem tellsTcp_recvSlice_waits (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) (out : Slice U8) {at_ : Usize}
    (holds : HoldsItsRow before.sockets handle)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (ready : fictionet_layer_tcp.stream.Tcp.row_ready TcpMem before.sockets.tcp.host at_ = ok false)
    (may : fictionet_layer_tcp.stream.Tcp.row_may_recv TcpMem before.sockets.tcp.host at_ = ok true) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told
      (.tcpTaken handle out.length (.Ok (out.val.take (0#usize).val))) := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  rcases stands.found minted row with ⟨-, unnamed⟩ | ⟨nm, has, rfl, -⟩
  · exact nomatch Library.ok_inj (may.symm.trans (TcpTop.row_may_recv_unnamed rel unnamed))
  · have owns := holds.owns stands.program minted row has
    obtain ⟨first, second, runs⟩ := readable_ok stands.reached stands.records base nm
    obtain ⟨empty, going⟩ := TcpTop.row_may_recv_none_yet rel owns ready may
    have none_ := noneWaits_of_empty_readable stands.reached stands.records base owns runs (empty _ _ runs)
    exact ⟨_, by simp, nm, has, .inl (by simp), ⟨[], rfl, by simp⟩,
      fun _ => .inr ⟨shown_nil_of_noneWaits stands.program has none_, none_, connectionNow_of_log going⟩, rfl⟩

/-- TCP refused to read the row, or it listens. -/
private theorem receiveRefused_of_read (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {out filled : Slice U8} {at_ : Usize} {why : TcpError}
    {e : sockets.tcp.RecvError} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (holds : HoldsItsRow before.sockets handle)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (read : fictionet_layer_tcp.stream.Tcp.read_recv_at TcpMem before.sockets.tcp.host at_ out =
      ok (.Err why, host, filled)) (mapped : sockets.tcp_data.recv_error why = ok e) :
    ReceiveRefused codeOffsets s r g handle none e := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  rcases stands.found minted row with ⟨none_, unnamed⟩ | ⟨nm, has, rfl, -⟩
  · obtain rfl := core.result.Result.Err.inj
      (TcpTop.read_recv_at_unnamed (mtu := before.sockets.tcp.host.device_mtu) rel unnamed read)
    unfold sockets.tcp_data.recv_error at mapped
    obtain rfl := Library.ok_inj mapped
    exact .never none_
  · have owns := holds.owns stands.program minted row has
    obtain ⟨first, second, runs⟩ := readable_ok stands.reached stands.records base nm
    obtain ⟨refusal, empty⟩ :=
      (TcpTop.read_recv_at_outcome_top (mtu := before.sockets.tcp.host.device_mtu) rel owns read).1 why rfl
    exact receiveRefused_of_read_refusal stands.reached stands.records base has owns runs (empty _ _ runs) refusal
      mapped none

theorem tellsCall_tcpRecvSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
    (ran : sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled))
    (holds : answer = .Ok 0#usize ∨ (∃ e, answer = .Err e ∧ e ≠ .InvalidHandle) → HoldsItsRow before.sockets handle) :
    TellsCall codeOffsets s
      (PublicCall.tcpRecvSlice (p := p) (before := before) handle minted out answer next filled ran) := by
  obtain ⟨calls, made, case_⟩ := tcp_recv_slice_cases p.storage.tcpLayer ran
  refine tellsCall_tcp made fun steps step stands base _ silent _ _ => ?_
  cases case_ with
  | unknown row =>
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .handle fun held => stands.program.tcp_not_refused held row⟩
  | waits row ready may =>
    rw [Records.and_silent _ silent rfl]
    exact tellsTcp_recvSlice_waits stands base minted _ (holds (.inl rfl)) row ready may step
  | listens row listens =>
    rw [Records.and_silent _ silent rfl]
    refine ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, ?_⟩
    rcases stands.found minted row with ⟨none_, -⟩ | ⟨nm, has, rfl, -⟩
    · exact .never none_
    · obtain ⟨first, second, runs⟩ := readable_ok stands.reached stands.records base nm
      exact receiveRefused_of_listen stands.reached stands.records base has
        ((holds (.inr ⟨_, rfl, nofun⟩)).owns stands.program minted row has) runs listens none
  | given row read named =>
    exact tellsTcp_recvSlice_given stands base minted row read named (Records.and_silent _ silent) step
  | @refused _ _ e _ _ row read mapped =>
    rw [Records.and_silent _ silent rfl]
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl,
      receiveRefused_of_read stands base minted (holds (.inr ⟨e, rfl, (recv_error_ends mapped).1⟩)) row read mapped⟩

/-! ## `consume` -/

/-- The host took the octets the caller had read in place, and they are what it was shown. -/
private theorem tellsTcp_consume_took (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {at_ count : Usize} {nm : TcpName}
    {first second : Slice U8} {now : U64} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_))
    (name : sockets.tcp_data.TcpSockets.recv_name p.tcp before.sockets.tcp at_ = ok (.Ok nm)) (some_ : 0 < count.val)
    (runs : fictionet_layer_tcp.stream.Tcp.readable TcpMem before.sockets.tcp.host nm = ok (first, second))
    (fits : count.val ≤ first.val.length)
    (called : fictionet_layer_tcp.Tcp.host_call TcpMem before.sockets.tcp.host now (.ReceiveRead nm count) =
      ok (answer, host)) (r' : Records) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r' step
      (userCalls (tcpHostEvents [(.inl (.ReceiveRead nm count, tcpNoOctets), .inl (answer, first.val ++ second.val))]))
      g told (.tcpConsume handle count (.Ok ())) := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  have has : g.nm handle = some nm := recv_name_says stands.program minted row name
  have owns := TcpTop.readable_nonempty_owns rel runs (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le some_ fits))
  have ignores := tcp_host_call_ignores_mtu (mem := TcpMem) now (.ReceiveRead nm count) (fun _ _ _ _ _ is => nomatch is)
  obtain rfl := TcpTop.host_receive_answer_of_readable rel runs some_ fits (ignores.at called s.mtu)
  have size : ((first.val ++ second.val).take count.val).length = count.val := by
    rw [List.length_take, List.length_append]; omega
  exact ⟨_, nm, _, has, size,
    agree_with_shown stands.reached stands.records base stands.program has owns runs (List.take_prefix _ _),
    ⟨[(first.val ++ second.val).take count.val], rfl, by simp⟩, rfl⟩

theorem tellsCall_tcpConsume (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.RecvError) (next : p.TcpTable)
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next))
    (holds : answer = .Err .InvalidCount → HoldsItsRow before.sockets handle)
    (overAll : answer = .Err .InvalidCount → ∀ at_ nm first second,
      sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_) →
      sockets.tcp_data.TcpSockets.recv_name p.tcp before.sockets.tcp at_ = ok (.Ok nm) →
      fictionet_layer_tcp.stream.Tcp.readable TcpMem before.sockets.tcp.host nm = ok (first, second) →
      (first.val ++ second.val).length < count.val) :
    TellsCall codeOffsets s
      (PublicCall.tcpConsume (p := p) (before := before) handle minted count answer next ran) := by
  obtain ⟨calls, made, case_⟩ := tcp_consume_cases ran
  refine tellsCall_tcp made fun steps step stands base _ silent _ _ => ?_
  cases case_ with
  | unknown row =>
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .handle fun held => stands.program.tcp_not_refused held row⟩
  | unnamed row name =>
    exact ⟨_, fun _ no => absurd no List.not_mem_nil, rfl, .never (recv_name_says stands.program minted row name)⟩
  | nothing row name zero =>
    subst zero
    exact ⟨_, _, [], recv_name_says stands.program minted row name, rfl, .inl List.nil_prefix, ⟨[], rfl, rfl⟩,
      rfl⟩
  | past row name runs =>
    rw [Records.and_silent _ silent rfl]
    have has := recv_name_says stands.program minted row name
    refine ⟨_, fun _ no => absurd no List.not_mem_nil, rfl,
      .count count rfl fun nm is octets size => .inl fun may => ?_⟩
    obtain rfl := Option.some.inj (has.symm.trans is)
    have front := readable_prefix_of_receivable stands.reached stands.records base
      ((holds rfl).owns stands.program minted row is) runs may
    exact Nat.not_lt.mpr (size ▸ front.length_le) (overAll rfl _ _ _ _ row name runs)
  | took row name some_ runs fits called =>
    exact tellsTcp_consume_took stands base minted row name some_ runs fits called _ step

#print axioms tellsCall_tcpRecvSlice
#print axioms tellsCall_tcpConsume

end StackAccept
