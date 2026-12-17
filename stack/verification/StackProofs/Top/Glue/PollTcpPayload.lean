import StackProofs.Top.Glue.TcpPrepare
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith
import UdpLayer.Lemmas.Sim.Emit

/-! TCP's prepared transport length is the payload length asked of IP. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_interface_datagrams

set_option autoImplicit false

namespace StackGlue.Poll

variable {T B G C O : Type}

private theorem send_of_with_payload {net : fictionet_proto_tcp.segment.Network}
    {len : Usize} {tos : U8} {hop : Option U8} {request : IpSend U32 Unit}
    (fits : len.val ≤ 65535) (sent : send_of_with net len tos hop = ok request) :
    request.payload.val = len.val := by
  rw [TcpEffect.send_of_with_eq] at sent
  obtain ⟨⟨_, _⟩, _, sent⟩ := Library.bind_ok_inv sent
  obtain ⟨_, length, sent⟩ := Library.bind_ok_inv sent
  cases Library.ok_inj sent
  exact UdpLayerSim.datagrams_length_val fits length

/-- The request in a ready TCP header carries the exact offered length,
for a queued reset as well as an established row. -/
theorem tcp_prepared_payload_length
    {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {host next : Tcp T B G C O} {now : U64}
    {offer : fictionet_core.layer.Header (IpSend U32 Unit)}
    (fits : offer.len.val ≤ 65535)
    (prepared : (tcpLayer mem).prepare host now = ok (some offer, next)) :
    offer.requested.payload.val = offer.len.val := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host now = _ at prepared
  rw [TcpEffect.Tcp.layer_prepare_eq] at prepared
  obtain ⟨⟨answer, staged⟩, _, prepared⟩ := Library.bind_ok_inv prepared
  cases answer with
  | none =>
    obtain ⟨impossible, _⟩ := Prod.mk.inj (Library.ok_inj prepared)
    cases impossible
  | some length =>
    simp only [uncurry_apply_pair] at prepared
    cases selection : staged.prepared with
    | Nothing =>
      simp only [selection] at prepared
      obtain ⟨impossible, _⟩ := Prod.mk.inj (Library.ok_inj prepared)
      cases impossible
    | Reset =>
      rw [selection] at prepared
      obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
      obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
      obtain ⟨_, sent, prepared⟩ := Library.bind_ok_inv prepared
      obtain ⟨same, _⟩ := Prod.mk.inj (Library.ok_inj prepared)
      cases Option.some.inj same
      rw [TcpEffect.send_of_owed_eq] at sent
      exact send_of_with_payload fits sent
    | Row index =>
      rw [selection] at prepared
      obtain ⟨row, _, prepared⟩ := Library.bind_ok_inv prepared
      cases row with
      | none =>
        obtain ⟨impossible, _⟩ := Prod.mk.inj (Library.ok_inj prepared)
        cases impossible
      | some row =>
        obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨⟨_, ⟨_, _⟩⟩, _, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨_, sent, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨same, _⟩ := Prod.mk.inj (Library.ok_inj prepared)
        cases Option.some.inj same
        exact send_of_with_payload fits sent

#print axioms tcp_prepared_payload_length

end StackGlue.Poll
