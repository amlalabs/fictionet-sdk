import IpLayer.Top.HeaderForm
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith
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

private theorem send_of_with_request {net : fictionet_proto_tcp.segment.Network} {len : Usize} {tos : U8}
    {hop : Option U8} {request : IpSend U32 Unit}
    (sent : fictionet_layer_tcp.send_of_with net len tos hop = ok request) :
    fictionet_interface_datagrams.length len = ok request.payload ∧ request.protocol = fictionet_layer_tcp.PROTOCOL := by
  rw [TcpEffect.send_of_with_eq] at sent
  obtain ⟨⟨_, _⟩, _, sent⟩ := Library.bind_ok_inv sent
  obtain ⟨_, length, sent⟩ := Library.bind_ok_inv sent
  cases Library.ok_inj sent
  exact ⟨length, rfl⟩

/-- TCP's request carries the native length of what it prepared, and TCP's number. -/
theorem tcp_unit_request {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {host next : fictionet_layer_tcp.Tcp T B G C O} {now : U64} {unit : layer.Header (IpSend U32 Unit)}
    (prepared : (tcpLayer mem).prepare host now = ok (some unit, next)) :
    fictionet_interface_datagrams.length unit.len = ok unit.requested.payload ∧
      unit.requested.protocol = fictionet_layer_tcp.PROTOCOL := by
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    mem host now = _ at prepared
  rw [TcpEffect.Tcp.layer_prepare_eq] at prepared
  obtain ⟨⟨answer, staged⟩, _, prepared⟩ := Library.bind_ok_inv prepared
  cases answer with
  | none => cases (Library.ok_pair_inj prepared).1
  | some length =>
    simp only [uncurry_apply_pair] at prepared
    cases selection : staged.prepared with
    | Nothing =>
      simp only [selection] at prepared
      cases (Library.ok_pair_inj prepared).1
    | Reset =>
      rw [selection] at prepared
      iterate 2 obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
      obtain ⟨_, sent, prepared⟩ := Library.bind_ok_inv prepared
      cases Option.some.inj (Library.ok_pair_inj prepared).1
      rw [TcpEffect.send_of_owed_eq] at sent
      exact send_of_with_request sent
    | Row index =>
      rw [selection] at prepared
      obtain ⟨row, _, prepared⟩ := Library.bind_ok_inv prepared
      cases row with
      | none => cases (Library.ok_pair_inj prepared).1
      | some row =>
        obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨⟨_, ⟨_, _⟩⟩, _, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨_, sent, prepared⟩ := Library.bind_ok_inv prepared
        cases Option.some.inj (Library.ok_pair_inj prepared).1
        exact send_of_with_request sent

/-- TCP's request names exactly the length it prepared. -/
theorem tcp_unit_payload_of_ready {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {host next : fictionet_layer_tcp.Tcp T B G C O} {now : U64} {unit : layer.Header (IpSend U32 Unit)}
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
