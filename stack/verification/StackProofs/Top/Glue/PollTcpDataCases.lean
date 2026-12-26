import StackProofs.Top.Glue.PollTcpRecvNone
import StackProofs.Top.Glue.PollTcpTableRanConsume
import StackProofs.Top.Glue.PollTcpTableRanRecvSlice
import StackProofs.Top.Glue.PollTcpTableRanSendSlice

/-! # What `send_slice`, `recv_slice` and `consume` did, case by case

One case for each way through the native code, with the answer and the host calls it made on TCP
(`tcpSendSliceCalls`, `tcpRecvSliceCalls`, `tcpConsumeCalls`). A proof about one of these calls reads its case
off here and does not unfold the code again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpName TcpError TcpHostAnswer)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)
open TcpLayerTopInv (bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRow" =>
  layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-! ## `send_slice` -/

variable (tcp) in
inductive TcpSendSliceCase (ts : TcpSocks) (h : sockets.TcpHandle) (data : Slice U8) :
    core.result.Result Usize sockets.tcp.SendError → TcpSocks → List (TcpSettleCall × TcpSettleAnswer) → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | unknown (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
      TcpSendSliceCase ts h data (.Err .InvalidHandle) ts []
  | taken {at_ count : Usize} {ts' : TcpSocks} {calls : List (TcpSettleCall × TcpSettleAnswer)}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (wrote : stream.Tcp.write_send_at TcpMem ts.host ts.now at_ data = ok (.Ok count, ts'.host))
      (named : tcpWriteCalls TcpMem ts.host ts.now at_ data = ok calls) : TcpSendSliceCase ts h data (.Ok count) ts' calls
  | refused {at_ : Usize} {why : TcpError} {ts' : TcpSocks}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (wrote : stream.Tcp.write_send_at TcpMem ts.host ts.now at_ data = ok (.Err why, ts'.host)) :
      TcpSendSliceCase ts h data (.Err .InvalidState) ts' []

/-- The host call of a SEND that took octets of the row `row`. -/
theorem tcpWriteCalls_taken {host host' : Tcp TM B G C O} {now : U64} {at_ count : Usize} {data : Slice U8} {row : conn.Conn B G}
    (wrote : stream.Tcp.write_send_at TcpMem host now at_ data = ok (.Ok count, host'))
    (there : TcpRow host.rows at_ = ok (some row)) :
    tcpWriteCalls TcpMem host now at_ data = ok (if count = 0#usize then [] else
      [(.inl (.SendWritten ⟨at_, row.generation⟩ (Slice.len (tcpTakenOctets data count)) false,
        tcpTakenOctets data count), .inl (.Taken, []))]) := by
  by_cases none_ : count = 0#usize
  · simp only [tcpWriteCalls, wrote, there, Std.bind_ok, eq_true none_, ↓reduceIte]
  · simp only [tcpWriteCalls, wrote, there, Std.bind_ok, eq_false none_, ↓reduceIte]

include laws in
theorem tcp_send_slice_cases {data : Slice U8} {answer : core.result.Result Usize sockets.tcp.SendError}
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ts h data = ok (answer, ts')) :
    ∃ calls, tcpSendSliceCalls tcp ts h data = ok calls ∧ TcpSendSliceCase tcp ts h data answer ts' calls := by
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpSendSliceCalls, row, Std.bind_ok], .unknown row⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨ts1, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨same, still⟩ : ts1.host = ts.host ∧ ts1.now = ts.now := by
      split at dropped
      · exact ⟨tcp_drop_room_host dropped,
          (StackEffect.Kept.drop_room_leaves (StackEffect.Kept.TableKept.refl _) _ dropped).clock⟩
      · cases Library.ok_inj dropped; exact ⟨rfl, rfl⟩
    have made : tcpSendSliceCalls tcp ts h data = tcpWriteCalls TcpMem ts.host ts.now at_ data := by
      simp only [tcpSendSliceCalls, row, Std.bind_ok, dropped, same, still]
    obtain ⟨⟨said, t⟩, wrote, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    rw [same, still] at wrote
    obtain ⟨there, _, read, _⟩ := laws.rows.1 ts.host.rows at_
    cases said with
    | Err _ =>
      dsimp only at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨[], made.trans (by simp only [tcpWriteCalls, wrote, read, Std.bind_ok]), .refused row wrote⟩
    | Ok count =>
      dsimp only at run
      obtain ⟨rfl, rfl⟩ : answer = .Ok count ∧ ts'.host = t := by
        split at run
        · obtain ⟨_, mark, run⟩ := Library.bind_ok_inv run
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨rfl, by simpa using tcp_mark_input_host mark⟩
        · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨rfl, rfl⟩
      obtain ⟨calls, named⟩ : ∃ calls, tcpWriteCalls TcpMem ts.host ts.now at_ data = ok calls := by
        cases there with
        | none => exact ⟨[], by simp only [tcpWriteCalls, wrote, read, Std.bind_ok, ite_self]⟩
        | some row => exact ⟨_, tcpWriteCalls_taken wrote read⟩
      exact ⟨calls, made.trans named, .taken row wrote named⟩

/-! ## `recv_slice` -/

variable (tcp) in
inductive TcpRecvSliceCase (ts : TcpSocks) (h : sockets.TcpHandle) (out : Slice U8) :
    core.result.Result Usize sockets.tcp.RecvError → Slice U8 → List (TcpSettleCall × TcpSettleAnswer) → Prop
  | unknown (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
      TcpRecvSliceCase ts h out (.Err .InvalidHandle) out []
  /-- Nothing is ready, and more may come. -/
  | waits {at_ : Usize} (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (ready : stream.Tcp.row_ready TcpMem ts.host at_ = ok false)
      (may : stream.Tcp.row_may_recv TcpMem ts.host at_ = ok true) : TcpRecvSliceCase ts h out (.Ok 0#usize) out []
  | listens {at_ : Usize} (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (listens : sockets.tcp_data.TcpSockets.listens tcp ts at_ = ok true) :
      TcpRecvSliceCase ts h out (.Err .InvalidState) out []
  | given {at_ count : Usize} {owes : Bool} {host : Tcp TM B G C O} {written : Slice U8}
      {calls : List (TcpSettleCall × TcpSettleAnswer)}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (read : stream.Tcp.read_recv_at TcpMem ts.host ts.now at_ out = ok (.Ok (count, owes), host, written))
      (named : tcpReadIntoCalls tcp laws ts at_ out = ok calls) : TcpRecvSliceCase ts h out (.Ok count) written calls
  | refused {at_ : Usize} {why : TcpError} {e : sockets.tcp.RecvError} {host : Tcp TM B G C O} {written : Slice U8}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (read : stream.Tcp.read_recv_at TcpMem ts.host ts.now at_ out = ok (.Err why, host, written))
      (mapped : sockets.tcp_data.recv_error why = ok e) : TcpRecvSliceCase ts h out (.Err e) written []

/-- The host call of a RECEIVE that gave octets of the row `row`. -/
theorem tcpReadIntoCalls_given {at_ count : Usize} {owes : Bool} {host : Tcp TM B G C O} {out written : Slice U8}
    {row : conn.Conn B G}
    (read : stream.Tcp.read_recv_at TcpMem ts.host ts.now at_ out = ok (.Ok (count, owes), host, written))
    (there : TcpRow ts.host.rows at_ = ok (some row)) :
    tcpReadIntoCalls tcp laws ts at_ out = ok (if count = 0#usize then [] else
      [(.inl (.ReceiveRead ⟨at_, row.generation⟩ count, tcpNoOctets),
        .inl (.Received count, TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer))]) := by
  by_cases none_ : count = 0#usize
  · simp only [tcpReadIntoCalls, read, there, Std.bind_ok, eq_true none_, ↓reduceIte]
  · simp only [tcpReadIntoCalls, read, there, Std.bind_ok, eq_false none_, ↓reduceIte]

theorem tcp_recv_slice_cases {out written : Slice U8} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ts h out = ok (answer, ts', written)) :
    ∃ calls, tcpRecvSliceCalls tcp laws ts h out = ok calls ∧
      TcpRecvSliceCase tcp laws ts h out answer written calls := by
  unfold sockets.tcp_data.TcpSockets.recv_slice at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    obtain ⟨rfl, rest⟩ := Library.ok_pair_inj run
    obtain ⟨-, rfl⟩ := Prod.mk.inj rest
    exact ⟨[], by simp only [tcpRecvSliceCalls, row, Std.bind_ok], .unknown row⟩
  | Ok at_ =>
    have asked (into : sockets.tcp_data.TcpSockets.read_into tcp ts at_ out = ok (answer, ts', written)) :
        ∃ calls, tcpReadIntoCalls tcp laws ts at_ out = ok calls ∧
          TcpRecvSliceCase tcp laws ts h out answer written calls := by
      obtain ⟨said, host, read, -, gave⟩ := tcp_read_into_outcome into
      obtain ⟨there, _, held, _⟩ := laws.rows.1 ts.host.rows at_
      cases said with
      | Ok given =>
        obtain ⟨count, owes⟩ := given
        obtain rfl := gave count owes rfl
        obtain ⟨calls, named⟩ : ∃ calls, tcpReadIntoCalls tcp laws ts at_ out = ok calls := by
          cases there with
          | none => exact ⟨[], by simp only [tcpReadIntoCalls, read, held, Std.bind_ok, ite_self]⟩
          | some row => exact ⟨_, tcpReadIntoCalls_given laws read held⟩
        exact ⟨calls, named, .given row read named⟩
      | Err why =>
        unfold sockets.tcp_data.TcpSockets.read_into at into
        simp only [read, Std.bind_ok, Std.uncurry_apply_pair] at into
        obtain ⟨e, mapped, into⟩ := Library.bind_ok_inv into
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj into
        exact ⟨[], by simp only [tcpReadIntoCalls, read, held, Std.bind_ok], .refused row read mapped⟩
    dsimp only at run
    obtain ⟨ready, has, run⟩ := Library.bind_ok_inv run
    cases ready with
    | true =>
      obtain ⟨calls, named, case_⟩ := asked run
      exact ⟨calls, by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, ↓reduceIte, named], case_⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨more, may, run⟩ := Library.bind_ok_inv run
      cases more with
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨rfl, rest⟩ := Library.ok_pair_inj run
        obtain ⟨-, rfl⟩ := Prod.mk.inj rest
        exact ⟨[], by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, Bool.false_eq_true, ↓reduceIte, may],
          .waits row has may⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        rcases tcp_recv_none_cases run with ⟨listens, rfl, -, rfl⟩ | ⟨silent, into⟩
        · exact ⟨[], by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, Bool.false_eq_true, ↓reduceIte, may,
            listens], .listens row listens⟩
        · obtain ⟨calls, named, case_⟩ := asked into
          exact ⟨calls, by simp only [tcpRecvSliceCalls, row, Std.bind_ok, has, Bool.false_eq_true, ↓reduceIte, may,
            silent, named], case_⟩

/-! ## `consume` -/

/-- `recv_name` has one refusal. -/
theorem tcp_recv_name_refused {at_ : Usize} {e : sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.recv_name tcp ts at_ = ok (.Err e)) : e = .InvalidState := by
  unfold sockets.tcp_data.TcpSockets.recv_name at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found <;> cases Library.ok_inj run
  rfl

variable (tcp) in
inductive TcpConsumeCase (ts : TcpSocks) (h : sockets.TcpHandle) (count : Usize) :
    core.result.Result Unit sockets.tcp.RecvError → TcpSocks → List (TcpSettleCall × TcpSettleAnswer) → Prop
  | unknown (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
      TcpConsumeCase ts h count (.Err .InvalidHandle) ts []
  /-- The entry opened no connection. -/
  | unnamed {at_ : Usize} (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (held : sockets.tcp_data.TcpSockets.recv_name tcp ts at_ = ok (.Err .InvalidState)) :
      TcpConsumeCase ts h count (.Err .InvalidState) ts []
  | nothing {at_ : Usize} {nm : TcpName} (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (held : sockets.tcp_data.TcpSockets.recv_name tcp ts at_ = ok (.Ok nm)) (zero : count = 0#usize) :
      TcpConsumeCase ts h count (.Ok ()) ts []
  /-- More than the first run holds. -/
  | past {at_ : Usize} {nm : TcpName} {first second : Slice U8}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (held : sockets.tcp_data.TcpSockets.recv_name tcp ts at_ = ok (.Ok nm))
      (runs : stream.Tcp.readable TcpMem ts.host nm = ok (first, second)) :
      TcpConsumeCase ts h count (.Err .InvalidCount) ts []
  | took {at_ : Usize} {nm : TcpName} {first second : Slice U8} {now : U64} {answer : TcpHostAnswer} {ts' : TcpSocks}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (held : sockets.tcp_data.TcpSockets.recv_name tcp ts at_ = ok (.Ok nm)) (some_ : 0 < count.val)
      (runs : stream.Tcp.readable TcpMem ts.host nm = ok (first, second)) (fits : count.val ≤ first.val.length)
      (called : Tcp.host_call TcpMem ts.host now (.ReceiveRead nm count) = ok (answer, ts'.host)) :
      TcpConsumeCase ts h count (.Ok ()) ts'
        [(.inl (.ReceiveRead nm count, tcpNoOctets), .inl (answer, first.val ++ second.val))]

theorem tcp_consume_cases {count : Usize} {answer : core.result.Result Unit sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.consume tcp ts h count = ok (answer, ts')) :
    ∃ calls, tcpConsumeCalls tcp ts h count = ok calls ∧ TcpConsumeCase tcp ts h count answer ts' calls := by
  unfold sockets.tcp_data.TcpSockets.consume at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpConsumeCalls, row, Std.bind_ok], .unknown row⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨looked, held, run⟩ := Library.bind_ok_inv run
    cases looked with
    | Err e =>
      obtain rfl := tcp_recv_name_refused held
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        Std.bind_tc_ok] at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨[], by simp only [tcpConsumeCalls, row, held, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok],
        .unnamed row held⟩
    | Ok nm =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      split at run
      next zero =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨[], by simp only [tcpConsumeCalls, row, held, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
          eq_true zero, ↓reduceIte], .nothing row held zero⟩
      next some_ =>
        obtain ⟨⟨first, second⟩, runs, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        split at run
        next over =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨[], by simp only [tcpConsumeCalls, row, held, core.result.Result.Insts.CoreOpsTry.branch,
            Std.bind_ok, eq_false some_, ↓reduceIte, runs, eq_true over], .past row held runs⟩
        next fits =>
          obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          have size : ¬ (Slice.len first).val < count.val := fits
          rw [Slice.len_val] at size
          refine ⟨_, by simp only [tcpConsumeCalls, row, held, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
              eq_false some_, ↓reduceIte, runs, eq_false fits, mark, called],
            .took (now := marked.now) (answer := said) row held
              (Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)) runs (Nat.le_of_not_lt size) ?_⟩
          rw [← tcp_mark_input_host mark]
          exact called

#print axioms tcp_send_slice_cases
#print axioms tcp_recv_slice_cases
#print axioms tcp_consume_cases

end StackGlue.Poll
