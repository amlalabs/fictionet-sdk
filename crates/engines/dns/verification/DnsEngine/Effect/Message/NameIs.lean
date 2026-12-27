import FictionetEngineDns

/-! # `Message::name_is`, the one place proofs read it

`name_is` delegates to `Message::name_as` with `Case::Folded`. `name_is_eq`
is the only proof that unfolds `message.Message.name_is`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The effect lemma of `Message::name_is`. -/
theorem name_is_eq (inst : message.Octets B) (self : message.Message B R)
    (at_ : Std.Usize) (nm : names.Name) :
    message.Message.name_is inst self at_ nm =
      message.Message.name_as inst self at_ nm .Folded := by
  unfold message.Message.name_is
  rfl

end DnsEffect.Message
