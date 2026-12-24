import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_consume

/-! # `consume` as a host call: RECEIVE of what the caller read in place -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
    {timed : Bool}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- A RECEIVE of `count` octets, with the two runs the caller could read. -/
theorem TcpTableRanCalls.of_receive {one two : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {count : Usize} {first second : Slice U8} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    (readable : stream.Tcp.readable TcpMem one.host nm = ok (first, second))
    (called : Tcp.host_call TcpMem one.host one.now (.ReceiveRead nm count) = ok (answer, two.host))
    (clock : two.now = one.now := by rfl) :
    TcpTableRanCalls tcp laws mtu opens timed one
      [(.inl (.ReceiveRead nm count, tcpNoOctets), .inl (answer, first.val ++ second.val))] two := by
  have ignores := tcp_host_call_ignores_mtu (mem := TcpMem) one.now (.ReceiveRead nm count)
    (fun _ _ _ _ _ h => nomatch h)
  refine .of_call (question := .inl (.ReceiveRead nm count, tcpNoOctets))
    (answer := .inl (answer, first.val ++ second.val)) trivial nofun ?_ (.inl (ignores.keeps called)) clock
  dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
  rw [show stream.Tcp.readable TcpMem (tcpAtMtu one.host mtu) nm = ok (first, second) from readable, Std.bind_ok,
    Std.uncurry_apply_pair, show Tcp.host_call TcpMem (tcpAtMtu one.host mtu) one.now (.ReceiveRead nm count) =
      ok (answer, tcpAtMtu two.host mtu) from ignores.at called mtu]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

variable (tcp) in
/-- The host calls of `consume`, read off its own path: none for a handle the table does not hold, a
row with no name to read, a count of zero or a count past what is readable in one run; else one
RECEIVE of `count` octets of the row's name, with the answer the host gave and the octets it could
read. Each value is the result of the native function the path ran. -/
def tcpConsumeCalls (ts : TcpSocks) (h : sockets.TcpHandle) (count : Usize) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    let looked ← sockets.tcp_data.TcpSockets.recv_name tcp ts at_
    let named ← core.result.Result.Insts.CoreOpsTry.branch looked
    match named with
    | .Break _ => ok []
    | .Continue nm =>
      if count = 0#usize then ok []
      else
        let runs ← stream.Tcp.readable TcpMem ts.host nm
        if count > Slice.len runs.1 then ok []
        else
          let marked ← sockets.tcp.TcpSockets.mark_input tcp ts
          let said ← Tcp.host_call TcpMem marked.host marked.now (.ReceiveRead nm count)
          ok [(.inl (.ReceiveRead nm count, tcpNoOctets), .inl (said.1, runs.1.val ++ runs.2.val))]

/-- `consume` makes the host calls `tcpConsumeCalls` names. -/
theorem public_tcp_consume_calls {ts ts' : TcpSocks} {h : sockets.TcpHandle} {count : Usize}
    {result : core.result.Result Unit sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.consume tcp ts h count = ok (result, ts')) :
    ∃ calls, tcpConsumeCalls tcp ts h count = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp_data.TcpSockets.consume at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpConsumeCalls, row, Std.bind_ok], .refl _⟩
  | Ok _ =>
    dsimp only at run
    obtain ⟨_, looked, run⟩ := Library.bind_ok_inv run
    obtain ⟨named, branch, run⟩ := Library.bind_ok_inv run
    cases named with
    | Break _ =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨[], by simp only [tcpConsumeCalls, row, looked, branch, Std.bind_ok], .refl _⟩
    | Continue nm =>
      dsimp only at run
      split at run
      next zero =>
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨[], by simp only [tcpConsumeCalls, row, looked, branch, Std.bind_ok, eq_true zero, ↓reduceIte], .refl _⟩
      next some_ =>
        obtain ⟨⟨first, second⟩, readable, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        split at run
        next over =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact ⟨[], by simp only [tcpConsumeCalls, row, looked, branch, Std.bind_ok, eq_false some_, ↓reduceIte, readable, eq_true over, ↓reduceIte],
            .refl _⟩
        next fits =>
          obtain ⟨ts1, mark, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨answer, _⟩, called, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          have same := tcp_mark_input_host mark
          exact ⟨[(.inl (.ReceiveRead nm count, tcpNoOctets), .inl (answer, first.val ++ second.val))],
            by simp only [tcpConsumeCalls, row, looked, branch, Std.bind_ok, eq_false some_, ↓reduceIte, readable, eq_false fits, ↓reduceIte, mark, called],
            (TcpTableRanCalls.of_host same (((StackEffect.Kept.mark_input_leaves (.refl _)).of_run mark).clock)).trans
              (.of_receive (by rw [same]; exact readable) called)⟩

#print axioms public_tcp_consume_calls

end StackGlue.Poll
