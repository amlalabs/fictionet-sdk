import StackProofs.Acceptance.OnePairWrong
import StackProofs.Acceptance.SendsWhatFits
import StackProofs.Acceptance.WrongSocket

/-! # Octets and counts that the theorems on reading and sending refuse

Each example applies a theorem of `OnePairWrong`, `SendsWhatFits` or `WrongSocket` to concrete values, so its premises hold
together. The values are written by hand: they are no runs of our code. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.Met

open OnePair

example (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ Correct (changed (replying (gives [9#u8]))) :=
  wrongOctets_refuted (by decide) sources ports ipv4Ids

private def step (call : ProgramCall) : Step :=
  { call, now := 0, read := [], wrote := [], refused := [], addressing := StackEffect.noAddressing }

/-- The peer sent nothing yet, and the send buffer of ten octets holds two. -/
private def status : sockets.tcp.TcpStatus :=
  { state := .Established, is_open := true, is_listening := false, is_active := true, may_send := true, may_recv := true,
    can_send := true, can_recv := false, recv_capacity := 10#usize, send_capacity := 10#usize, recv_queue := 0#usize,
    send_queue := 2#usize, listen := ⟨none, 0#u16⟩, «local» := none, remote := none }

private def socket : sockets.TcpHandle := ⟨1#u64, 0#u32⟩

example : ¬ TakesWhatFits [step (.reads (.tcpStatus socket (.Ok status))),
    step (.tcpSend socket (List.replicate 9 0#u8) (.Ok 9#usize))] :=
  takes_other_refuted rfl rfl rfl rfl rfl (.inr rfl)

/-- The program asked socket 0, and the answer names socket 1. -/
example {buffer out : Slice U8} {held space : fictionet_interface_datagrams_with_ports.Held Usize} {octets options : List U8} :
    udpCalls [.above (.call (.inl (.inl (.Receive 0#usize, buffer)))),
      .up (.answer (.inl (.inl (some (.Received 1#usize (some space)), out))))] ≠ [.received 1#usize held octets options] :=
  other_socket_refuted (by decide) buffer out held space octets options

end StackAccept.Met
