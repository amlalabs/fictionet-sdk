import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import UdpLayer.Effect.Protocol
import UdpLayer.Effect.SendOf

/-! # Effect of `prepare` on the fields of the header

Every header `prepare` returns comes from `send_of`, so it asks IP for no receiver limit, for UDP's
protocol number, and for as many octets as it names. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD} {now : U64}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}

/-- Every header `Layer.prepare` gives down is what `send_of` asks for the octets the header names. -/
private theorem prepare_asked
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    ∃ l r e init, send_of l r e hd.len init = ok hd.requested := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at prepared
  cases failed : s.send_error <;> simp only [failed] at prepared
  swap
  · cases (Library.ok_pair_inj prepared).1
  obtain ⟨⟨_, row⟩, _, prepared⟩ := Library.bind_ok_inv prepared
  cases row
  · cases (Library.ok_pair_inj prepared).1
  obtain ⟨entry, _, prepared⟩ := Library.bind_ok_inv prepared
  cases entry
  · cases (Library.ok_pair_inj prepared).1
  obtain ⟨unspecified, _, prepared⟩ := Library.bind_ok_inv prepared
  cases unspecified <;> simp only [Bool.false_eq_true, ↓reduceIte, Udp.prepare_unspecified] at prepared
  all_goals
    obtain ⟨sendable, _, prepared⟩ := Library.bind_ok_inv prepared
    cases sendable <;> simp only [Bool.false_eq_true, ↓reduceIte] at prepared
    · cases (Library.ok_pair_inj prepared).1
    obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
  on_goal 1 => obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
  all_goals
    obtain ⟨_, asked, prepared⟩ := Library.bind_ok_inv prepared
    cases Option.some.inj (Library.ok_pair_inj prepared).1
    exact ⟨_, _, _, _, asked⟩

/-- Every header `Layer.prepare` gives down asks IP for no receiver limit and UDP's protocol 17. -/
theorem prepare_fixed (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    hd.requested.receiver_limit = none ∧ hd.requested.protocol = 17#u8 := by
  obtain ⟨_, _, _, _, asked⟩ := prepare_asked prepared
  have ⟨noLimit, proto⟩ := send_of_fixed asked
  exact ⟨noLimit, proto.trans (UScalar.eq_of_val_eq UdpLayerSend.protocol_val)⟩

/-- Every header `Layer.prepare` gives down asks IP for the octets it names, up to the largest `u32`. -/
theorem prepare_payload
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    hd.requested.payload.val = min hd.len.val 4294967295 :=
  have ⟨_, _, _, _, asked⟩ := prepare_asked prepared
  send_of_payload asked

end UdpEffect
