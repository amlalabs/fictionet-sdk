import FictionetEngineDns
import Library
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Lib.Bind

/-! # `Message::id`, the one place proofs read it

`id` reads the message's octets and answers the big-endian value of octets
0 and 1 (each `0` past the end), the header ID (RFC 1035 section 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

private theorem hi_lo (a b : Std.U8) :
    (a.val <<< 8 % U16.size ||| b.val) = a.val * 256 + b.val := by
  have ha := a.hBounds
  have hb := b.hBounds
  have hsize : U16.size = 65536 := by simp [U16.size, U16.numBits]
  simp only [UScalarTy.numBits] at ha hb
  rw [hsize, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.val < 2 ^ 8),
    Nat.shiftLeft_eq]

/-- The effect lemma of `Message::id`: it answers when the octets do, and
then the big-endian value of octets 0 and 1. -/
theorem id_effect (inst : message.Octets B) (self : message.Message B R) (v : Std.U16) :
    message.Message.id inst self = ok v ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      v.val = (bytes.val[0]?.getD 0#u8).val * 256 + (bytes.val[1]?.getD 0#u8).val := by
  have value : ∀ {bytes : Slice Std.U8}, inst.octets self.octets = ok bytes →
      message.Message.id inst self ⦃ v => v.val = (bytes.val[0]?.getD 0#u8).val * 256 +
        (bytes.val[1]?.getD 0#u8).val ⦄ := by
    intro bytes h
    unfold message.Message.id
    rw [h, bind_ok, octet_eq, octet_eq]
    step*
    have hc0 : (UScalar.cast .U16 (bytes.val[0]?.getD 0#u8)).val =
        (bytes.val[0]?.getD 0#u8).val := by scalar_tac
    have hc1 : (UScalar.cast .U16 (bytes.val[1]?.getD 0#u8)).val =
        (bytes.val[1]?.getD 0#u8).val := by scalar_tac
    rw [UScalar.val_or, i2_post, i1_post, i4_post, hc0, hc1]
    exact hi_lo _ _
  constructor
  · intro e
    have e' := e
    unfold message.Message.id at e'
    obtain ⟨bytes, hb, -⟩ := Library.bind_eq_ok.mp e'
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (value hb)
    rw [hw, ok.injEq] at e
    subst e
    exact ⟨bytes, hb, hwv⟩
  · rintro ⟨bytes, hb, hv⟩
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (value hb)
    rw [hw, UScalar.eq_of_val_eq (hwv.trans hv.symm)]

end DnsEffect.Message
