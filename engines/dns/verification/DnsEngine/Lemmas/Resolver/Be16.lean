import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Message.Be16
import DnsEngine.Lemmas.Names.Wire

/-! # Two octets of a message, as `rfc/dns` reads them

`be16_wire`: the spec's `Dns.be16` of two octets; `message_be16_eq`:
`message::be16` is `Dns.be16` (RFC 1035 2.3.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsNameWire

namespace DnsEngineReply

/-- The spec's big-endian value of two octets of the message. -/
theorem be16_wire (bytes : Slice Std.U8) (at_ : Nat) (h1lt : at_ + 1 < bytes.val.length) :
    Dns.be16 (bytes.val.map u8ToByte) at_ =
      (bytes.val[at_]'(by omega)).val * 256 + (bytes.val[at_ + 1]'h1lt).val := by
  have h0lt : at_ < bytes.val.length := by omega
  have hslice : Dns.slice (bytes.val.map u8ToByte) at_ 2 =
      [u8ToByte (bytes.val[at_]'h0lt), u8ToByte (bytes.val[at_ + 1]'h1lt)] := by
    simp [Dns.slice]
    have hdrop : (bytes.val.drop at_).take 2 =
        [bytes.val[at_]'h0lt, bytes.val[at_ + 1]'h1lt] := by
      rw [List.drop_eq_getElem_cons h0lt, List.take_succ_cons,
        List.drop_eq_getElem_cons h1lt, List.take_succ_cons, List.take_zero]
    rw [← List.map_drop, ← List.map_take, hdrop]; rfl
  rw [Dns.be16, hslice, Dns.beNat]
  simp [List.foldl, u8ToByte_toNat]

/-- `message::be16` (`Message.be16_effect`) is the spec's `Dns.be16`. -/
theorem message_be16_eq (bytes : Slice Std.U8) (at_ : Std.Usize)
    (hfit : at_.val + 1 < bytes.length) :
    ∃ v, message.be16 bytes at_ = ok v ∧
      v.val = Dns.be16 (bytes.val.map u8ToByte) at_.val := by
  have h1lt : at_.val + 1 < bytes.val.length := hfit
  have h0lt : at_.val < bytes.val.length := by omega
  have hb0 := (bytes.val[at_.val]?.getD 0#u8).hBounds
  have hb1 := (bytes.val[at_.val + 1]?.getD 0#u8).hBounds
  have hfits : (bytes.val[at_.val]?.getD 0#u8).val * 256 + (bytes.val[at_.val + 1]?.getD 0#u8).val <
      2 ^ UScalarTy.U16.numBits := by
    simp only [UScalarTy.numBits] at hb0 hb1 ⊢; omega
  obtain ⟨v, hv, hvv⟩ : ∃ v : Std.U16, message.be16 bytes at_ = ok v ∧
      v.val = (bytes.val[at_.val]?.getD 0#u8).val * 256 +
        (bytes.val[at_.val + 1]?.getD 0#u8).val :=
    ⟨UScalar.ofNatCore _ hfits,
      (DnsEffect.Message.be16_effect bytes at_ _).mpr ⟨by scalar_tac, UScalar.ofNatCore_val_eq _⟩,
      UScalar.ofNatCore_val_eq _⟩
  refine ⟨v, hv, ?_⟩
  rw [hvv, be16_wire bytes at_.val h1lt, List.getElem?_eq_getElem h0lt,
    List.getElem?_eq_getElem h1lt, Option.getD_some, Option.getD_some]

end DnsEngineReply
