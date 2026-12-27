import FictionetEngineDns
import Library
import DnsEngine.Effect.Message.OptTtl
import DnsEngine.Effect.Lib.Bind

/-! # `Message::full_rcode`, the one place proofs read it

`full_rcode` answers the 12-bit RCODE (RFC 6891 section 6.1.3): the header's
four bits (`rcode`), with the OPT row's extended RCODE (the TTL's top octet)
above them when `opt_ttl` finds one. `full_rcode_effect` states a run as
`FullRcodeRun`; this file is the only one that unfolds
`message.Message.full_rcode`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The 12-bit RCODE from the header's four bits and the OPT TTL, if any. -/
def fullRcode (low : Std.U8) : Option Std.U32 → Nat
  | none => low.val
  | some ttl => ttl.val / 2 ^ 24 * 16 + low.val

/-- A run of `full_rcode` that answered `v`: the header RCODE `low`, the OPT
TTL `o`, and `v` the 12-bit RCODE of the two. -/
inductive FullRcodeRun (inst : message.Octets B) (self : message.Message B R) (v : Std.U16) :
    Prop
  | run {low : Std.U8} {o : Option Std.U32}
      (rcode : message.Message.rcode inst self = ok low)
      (optTtl : message.Message.opt_ttl inst self = ok o)
      (value : v.val = fullRcode low o) :
      FullRcodeRun inst self v

/-- The effect lemma of `Message::full_rcode`: it answers when `rcode` does,
and then `fullRcode` of that and `opt_ttl`'s answer. -/
theorem full_rcode_effect (inst : message.Octets B) (self : message.Message B R)
    (v : Std.U16) :
    message.Message.full_rcode inst self = ok v ↔ FullRcodeRun inst self v := by
  have value : ∀ {low : Std.U8}, message.Message.rcode inst self = ok low →
      message.Message.full_rcode inst self ⦃ v => v.val = fullRcode low (optTtlOf self) ⦄ := by
    intro low h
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
  constructor
  · intro e
    have e' := e
    unfold message.Message.full_rcode at e'
    obtain ⟨low, hl, -⟩ := Library.bind_eq_ok.mp e'
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (value hl)
    rw [hw, ok.injEq] at e
    subst e
    exact .run hl (opt_ttl_eq inst self) hwv
  · intro run
    cases run with
    | run hl ho hv =>
      rw [opt_ttl_eq, ok.injEq] at ho
      subst ho
      obtain ⟨w, hw, hwv⟩ := ok_of_spec (value hl)
      rw [hw, UScalar.eq_of_val_eq (hwv.trans hv.symm)]

end DnsEffect.Message
