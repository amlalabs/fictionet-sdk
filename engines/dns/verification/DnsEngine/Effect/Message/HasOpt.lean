import FictionetEngineDns
import DnsEngine.Effect.Message.OptTtl

/-! # `Message::has_opt`, the one place proofs read it

`has_opt` answers whether `opt_ttl` finds an OPT row. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The effect lemma of `Message::has_opt`: whether the additional rows hold
an OPT row. -/
theorem has_opt_eq (inst : message.Octets B) (self : message.Message B R) :
    message.Message.has_opt inst self = ok (optTtlOf self).isSome := by
  unfold message.Message.has_opt
  rw [opt_ttl_eq, bind_ok]
  rfl

@[step] theorem has_opt_spec (inst : message.Octets B) (self : message.Message B R) :
    message.Message.has_opt inst self ⦃ b => b = (optTtlOf self).isSome ⦄ := by
  rw [has_opt_eq]; simp

end DnsEffect.Message
