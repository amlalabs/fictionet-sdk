import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import StackProofs.Effect.Sockets.TcpConsume

/-! # `consume` as a host call: RECEIVE of what the caller read in place -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- A RECEIVE of `count` octets, with the two runs the caller could read. -/
theorem TcpTableRanCalls.of_receive {one two : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {count : Usize} {first second : Slice U8} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    (readable : stream.Tcp.readable TcpMem one.host nm = ok (first, second))
    (called : Tcp.host_call TcpMem one.host one.now (.ReceiveRead nm count) = ok (answer, two.host))
    (clock : two.now = one.now := by rfl) :
    TcpTableRanCalls tcp laws mtu opens one
      [(.inl (.ReceiveRead nm count, tcpNoOctets), .inl (answer, first.val ++ second.val))] two := by
  have ignores := TcpTop.host_call_any_mtu (mem := TcpMem) one.now (.ReceiveRead nm count)
    (fun _ _ _ _ _ h => nomatch h)
  refine .of_call (memoryOf := fun _ => none) (question := .inl (.ReceiveRead nm count, tcpNoOctets))
    (answer := .inl (answer, first.val ++ second.val)) trivial nofun ?_ (.inl (any_mtu_keeps ignores called)) clock
  dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
  rw [show stream.Tcp.readable TcpMem (tcpAtMtu one.host mtu) nm = ok (first, second) from readable, Std.bind_ok,
    Std.uncurry_apply_pair, show Tcp.host_call TcpMem (tcpAtMtu one.host mtu) one.now (.ReceiveRead nm count) =
      ok (answer, tcpAtMtu two.host mtu) from any_mtu_ran ignores called mtu]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

open Classical in
variable (tcp) in
/-- The host calls of `consume`, read off its own path: none for a handle the table does not hold, a row with no name to
read, a count of zero or octets the program was not given (`TcpGiven`); else one RECEIVE of `count` octets of the row's
name, with the answer the host gave and the octets it could read. Each value is the result of the native function the
path ran. -/
noncomputable def tcpConsumeCalls (ts : TcpSocks) (h : sockets.TcpHandle) (count : Usize) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    let named ← sockets.tcp_data.TcpSockets.recv_name tcp ts at_
    match named with
    | .Err _ => ok []
    | .Ok nm =>
      if count = 0#usize then ok []
      else
        let runs ← stream.Tcp.readable TcpMem ts.host nm
        let shown ← sockets.tcp_data.TcpSockets.shown_at tcp ts at_
        if StackEffect.TcpGiven runs.1 runs.2 shown count then
          let said ← Tcp.host_call TcpMem ts.host ts.now (.ReceiveRead nm count)
          ok [(.inl (.ReceiveRead nm count, tcpNoOctets), .inl (said.1, runs.1.val ++ runs.2.val))]
        else ok []

/-- `consume` makes the host calls `tcpConsumeCalls` names. -/
theorem public_tcp_consume_calls {ts ts' : TcpSocks} {h : sockets.TcpHandle} {count : Usize}
    {result : core.result.Result Unit sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.consume tcp ts h count = ok (result, ts')) :
    ∃ calls, tcpConsumeCalls tcp ts h count = ok calls ∧ TcpTableRanCalls tcp laws mtu opens ts calls ts' := by
  cases StackEffect.tcpSockets_consume_effect.mp run with
  | badHandle row => exact ⟨[], by simp only [tcpConsumeCalls, row, Std.bind_ok], .refl _⟩
  | noConnection row named => exact ⟨[], by simp only [tcpConsumeCalls, row, named, Std.bind_ok], .refl _⟩
  | zero row named none_ =>
    exact ⟨[], by simp only [tcpConsumeCalls, row, named, Std.bind_ok, eq_true none_, ↓reduceIte], .refl _⟩
  | tooMany row named runs _ showed past =>
    refine ⟨[], ?_, .refl _⟩
    have some_ : count ≠ 0#usize := by rintro rfl; exact past (.inl (Nat.zero_le _))
    simp only [tcpConsumeCalls, row, named, Std.bind_ok, eq_false some_, runs, showed, eq_false past, ↓reduceIte]
  | taken row named some_ runs _ showed fits written called =>
    exact ⟨_, by simp only [tcpConsumeCalls, row, named, Std.bind_ok, eq_false some_, runs, showed, eq_true fits,
      ↓reduceIte, called], .of_receive runs called (congrArg (·.now) written.frame)⟩

#print axioms public_tcp_consume_calls

end StackGlue.Poll
