import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_consume

/-! # `consume` as a host call: RECEIVE of what the caller read in place -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- A RECEIVE of `count` octets, with the two runs the caller could read. -/
theorem TcpTableRan.of_receive {one two : TcpSocks} {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {count : Usize} {first second : Slice U8} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    (readable : stream.Tcp.readable TcpMem one.host nm = ok (first, second))
    (called : Tcp.host_call TcpMem one.host now (.ReceiveRead nm count) = ok (answer, two.host)) :
    TcpTableRan tcp laws mtu one two := by
  have ignores := tcp_host_call_ignores_mtu (mem := TcpMem) now (.ReceiveRead nm count)
    (fun _ _ _ _ _ h => nomatch h)
  refine .of_call (now := now) (question := .inl (.ReceiveRead nm count, tcpNoOctets))
    (answer := .inl (answer, first.val ++ second.val)) trivial ?_ (.inl (ignores.keeps called))
  dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
  rw [show stream.Tcp.readable TcpMem (tcpAtMtu one.host mtu) nm = ok (first, second) from readable, Std.bind_ok,
    Std.uncurry_apply_pair, show Tcp.host_call TcpMem (tcpAtMtu one.host mtu) now (.ReceiveRead nm count) =
      ok (answer, tcpAtMtu two.host mtu) from ignores.at called mtu]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

/-- `consume` makes one RECEIVE, or none when it takes no octet or refuses the count. -/
theorem public_tcp_consume_ran {ts ts' : TcpSocks} {h : sockets.TcpHandle} {count : Usize}
    {result : core.result.Result Unit sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.consume tcp ts h count = ok (result, ts')) : TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp_data.TcpSockets.consume at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
  | Ok _ =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
    cases named with
    | Break _ =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
    | Continue nm =>
      dsimp only at run
      split at run
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
      · obtain ⟨⟨first, second⟩, readable, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        split at run
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
        · obtain ⟨ts1, mark, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          have same := tcp_mark_input_host mark
          exact (TcpTableRan.of_host same).trans (.of_receive (by rw [same]; exact readable) called)

#print axioms public_tcp_consume_ran

end StackGlue.Poll
