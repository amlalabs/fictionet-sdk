import FictionetEngineDns
import DnsEngine.Effect.Message.OptTtl

/-! # `Message::full_rcode`, the one place proofs read it

`full_rcode` answers the 12-bit RCODE (RFC 6891 section 6.1.3): the header's
four bits (`rcode`), with the OPT row's extended RCODE (the TTL's top octet)
above them when `opt_ttl` finds one. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

/-- The 12-bit RCODE from the header's four bits and the OPT TTL, if any. -/
def fullRcode (low : Std.U8) : Option Std.U32 → Nat
  | none => low.val
  | some ttl => ttl.val / 2 ^ 24 * 16 + low.val

/-- `full_rcode` on a message whose `rcode` is `low`. -/
@[step] theorem full_rcode_spec (inst : message.Octets B) (self : message.Message B R)
    {low : Std.U8} (h : message.Message.rcode inst self = ok low) :
    message.Message.full_rcode inst self ⦃ v => v.val = fullRcode low (optTtlOf self) ⦄ := by
  unfold message.Message.full_rcode
  rw [h, bind_ok]
  simp only [lift, bind_ok, opt_ttl_eq]
  cases optTtlOf self with
  | none =>
    simp only [WP.spec_ok, fullRcode]
    scalar_tac
  | some ttl =>
    step*
    simp only [fullRcode]
    rw [Nat.shiftRight_eq_div_pow] at i1_post
    scalar_tac

/-- The effect lemma of `Message::full_rcode`: it answers when `rcode` does,
and then `fullRcode` of that and `opt_ttl`'s answer. -/
theorem full_rcode_effect (inst : message.Octets B) (self : message.Message B R)
    (v : Std.U16) :
    message.Message.full_rcode inst self = ok v ↔ ∃ low o,
      message.Message.rcode inst self = ok low ∧ message.Message.opt_ttl inst self = ok o ∧
      v.val = fullRcode low o := by
  constructor
  · intro e
    have e' := e
    unfold message.Message.full_rcode at e'
    obtain ⟨low, hl, -⟩ := bind_eq_ok.mp e'
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (full_rcode_spec inst self hl)
    rw [hw, ok.injEq] at e
    subst e
    refine ⟨low, optTtlOf self, ?_⟩
    exact ⟨hl, opt_ttl_eq inst self, hwv⟩
  · rintro ⟨low, o, h⟩
    obtain ⟨hl, ho, hv⟩ := h
    rw [opt_ttl_eq, ok.injEq] at ho
    subst ho
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (full_rcode_spec inst self hl)
    rw [hw, UScalar.eq_of_val_eq (hwv.trans hv.symm)]

end DnsEffect.Message
