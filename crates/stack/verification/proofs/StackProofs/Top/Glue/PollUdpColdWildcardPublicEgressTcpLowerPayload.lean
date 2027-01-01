import StackProofs.Top.Glue.TcpUnitRequest
import IpLayer.Top.HeaderForm
import UdpLayer.Lemmas.Sim.Emit
import StackProofs.Top.Glue.PollTransportMatch
import IpLayer.Top.Pads

/-! # The length TCP asks of IP, read from a ready IP header

TCP prepares a length and asks IP for that many payload octets. IP answers
`.Now` only when its header and the payload fit the packet length field, so
the two numbers agree without a separate bound on the segment. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open StackGlue (tcpLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {T B G C O : Type}

/-- TCP's request names exactly the length it prepared. -/
theorem tcp_unit_payload_of_ready {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {host next : fictionet_layer_tcp.Tcp T B G C O} {now : U64} {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
    {ip : StackDriven.IpState im} {hd : layer.Header (Frame U32)}
    (prepared : (tcpLayer mem).prepare host now = ok (some unit, next))
    (ready : Host.header_for (ipMem im) ip.host unit.requested = ok (.Now hd)) :
    unit.requested.payload.val = unit.len.val := by
  have length := (tcp_unit_request prepared).1
  have least := IpLayerTop.header_least ready
  obtain ⟨_, _, bytes⟩ := IpLayerPads.header_shape (ipMem im) ip _ _ ready
  have cap : hd.requested.bytes.val ≤ 4294967295 := by scalar_tac
  have top : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
    rw [U32.cast_Usize_val_eq]; rfl
  unfold fictionet_interface_datagrams.length at length
  simp only [lift, bind_ok] at length
  by_cases big : unit.len > UScalar.cast .Usize core.num.U32.MAX
  · rw [ite_eq_left big] at length
    have full := congrArg UScalar.val (Library.ok_inj length)
    have : (core.num.U32.MAX : U32).val = 4294967295 := rfl
    omega
  · rw [ite_eq_right big] at length
    have small : ¬ (UScalar.cast .Usize core.num.U32.MAX).val < unit.len.val := big
    rw [← Library.ok_inj length, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega)

#print axioms tcp_unit_payload_of_ready

end StackGlue.Poll
