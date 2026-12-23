import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import UdpLayer.Effect.Protocol
import UdpLayer.Effect.SendOf

/-! # Effect of `prepare` on the fixed header fields

Every header `prepare` returns comes from `send_of`, so it asks IP for no receiver limit and UDP's
protocol number. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

private theorem prepare_unspecified_fixed {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (at_ : Usize) (m : Meta)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (prepared : Udp.prepare_unspecified mem s at_ m = ok (some hd, s')) :
    hd.requested.receiver_limit = none ∧ hd.requested.protocol = 17#u8 := by
  unfold Udp.prepare_unspecified at prepared
  obtain ⟨b, -, prepared⟩ := Library.bind_ok_inv prepared
  cases b with
  | false => simp at prepared
  | true =>
    simp only [↓reduceIte] at prepared
    obtain ⟨i, -, prepared⟩ := Library.bind_ok_inv prepared
    obtain ⟨is, run, prepared⟩ := Library.bind_ok_inv prepared
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at prepared
    obtain ⟨rfl, -⟩ := prepared
    have ⟨noLimit, proto⟩ := send_of_fixed run
    exact ⟨noLimit, proto.trans (UScalar.eq_of_val_eq UdpLayerSend.protocol_val)⟩

/-- Every header `Layer.prepare` gives down asks IP for no receiver limit and UDP's protocol 17. -/
theorem prepare_fixed {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (prepared : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s now = ok (some hd, s')) :
    hd.requested.receiver_limit = none ∧ hd.requested.protocol = 17#u8 := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at prepared
  cases hse : s.send_error with
  | some _ => simp [hse] at prepared
  | none =>
    simp only [hse] at prepared
    obtain ⟨⟨s1, at_⟩, -, prepared⟩ := Library.bind_ok_inv prepared
    cases at_ with
    | none => simp at prepared
    | some at1 =>
      obtain ⟨o, -, prepared⟩ := Library.bind_ok_inv prepared
      cases o with
      | none => simp at prepared
      | some m =>
        obtain ⟨b, -, prepared⟩ := Library.bind_ok_inv prepared
        cases b with
        | true =>
          simp only [↓reduceIte] at prepared
          exact prepare_unspecified_fixed mem s1 s' at1 m hd prepared
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at prepared
          obtain ⟨b1, -, prepared⟩ := Library.bind_ok_inv prepared
          cases b1 with
          | false => simp at prepared
          | true =>
            simp only [↓reduceIte] at prepared
            obtain ⟨loc, -, prepared⟩ := Library.bind_ok_inv prepared
            obtain ⟨i, -, prepared⟩ := Library.bind_ok_inv prepared
            obtain ⟨is, run, prepared⟩ := Library.bind_ok_inv prepared
            simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at prepared
            obtain ⟨rfl, -⟩ := prepared
            have ⟨noLimit, proto⟩ := send_of_fixed run
            exact ⟨noLimit, proto.trans (UScalar.eq_of_val_eq UdpLayerSend.protocol_val)⟩

end UdpEffect
