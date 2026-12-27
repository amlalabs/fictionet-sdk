import DhcpEngine.Effect.Dhcp.EncodeMessagePadded

/-! # `dhcp::encode_message`, the one place proofs read it

Form: one equation lemma (`encode_message_eq`), since the function is one
call: `encode_message_padded` with no minimum length. Its runs are
`encode_message_padded`'s with `min_len` zero (`encode_message_effect`).
`encode_message_eq` is the only proof that unfolds `dhcp.encode_message`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

theorem encode_message_eq (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8) :
    dhcp.encode_message fixed sname file options values out =
      dhcp.encode_message_padded fixed sname file options values 0#usize out := by
  unfold dhcp.encode_message
  rfl

/-- The effect lemma of `dhcp::encode_message`. -/
theorem encode_message_effect (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (r : core.result.Result Usize dhcp.EncodeError) (out' : Slice U8) :
    dhcp.encode_message fixed sname file options values out = ok (r, out') ↔
      EncodePaddedRun fixed sname file options values 0#usize out r out' := by
  rw [encode_message_eq]
  exact encode_message_padded_effect fixed sname file options values 0#usize out r out'

end DhcpEffect
