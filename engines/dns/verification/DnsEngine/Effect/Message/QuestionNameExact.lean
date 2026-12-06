import FictionetEngineDns

/-! # `Message::question_name_exact`, the one place proofs read it

`question_name_exact` delegates to `Message::name_as` at `self.question_at`
with `Case::Exact`. `question_name_exact_eq` is the only proof that unfolds
`message.Message.question_name_exact`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The effect lemma of `Message::question_name_exact`. -/
theorem question_name_exact_eq (inst : message.Octets B) (self : message.Message B R)
    (nm : names.Name) :
    message.Message.question_name_exact inst self nm =
      message.Message.name_as inst self (UScalar.cast .Usize self.question_at) nm .Exact := by
  unfold message.Message.question_name_exact
  simp only [lift, bind_ok]

end DnsEffect.Message
