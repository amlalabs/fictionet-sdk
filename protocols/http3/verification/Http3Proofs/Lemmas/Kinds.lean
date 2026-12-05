import Http3Proofs.Lemmas.Settings

set_option autoImplicit false

/-! # Pure frame-type classifications and helpers (RFC 9114 section 7)

The translated function effect lemmas for `local_limit`, `allowed_length`,
`MAX_PRIORITY_BYTES`, and `FrameAt.eq` live in `Http3Proofs/Effect/Kinds.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.Kinds

/-- A literal pattern a value does not have. -/
theorem lit_ne (k : U64) (n : Nat) (lit : U64) (hl : lit.val = n) (h : k.val ≠ n) : ¬ k = lit :=
  fun e => h (by rw [e, hl])

/-- Types with one integer then more (`PUSH_PROMISE`, RFC 9218's
`PRIORITY_UPDATE`) or one integer alone. -/
def IdType (t : Nat) : Prop := t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 13 ∨ t = 984832 ∨ t = 984833

instance (t : Nat) : Decidable (IdType t) := by unfold IdType; infer_instance

/-- Types whose payload is one integer: `CANCEL_PUSH`, `GOAWAY`, `MAX_PUSH_ID`. -/
def OneInt (t : Nat) : Prop := t = 3 ∨ t = 7 ∨ t = 13

instance (t : Nat) : Decidable (OneInt t) := by unfold OneInt; infer_instance

/-- A type this document does not define and that is not reserved by
HTTP/2 or RFC 9218's `PRIORITY_UPDATE`. -/
def Unknown (t : Nat) : Prop := 9 < t ∧ t ≠ 13 ∧ t ≠ 984832 ∧ t ≠ 984833

/-- The payload the reader keeps no room for (section 7.2.4.1 leaves the
size of SETTINGS to the receiver; RFC 9218 bounds `PRIORITY_UPDATE`). -/
def OverLimit (t len : Nat) : Prop :=
  (t = 4 ∧ 2048 < len) ∨ ((t = 984832 ∨ t = 984833) ∧ 4104 < len)

instance (t len : Nat) : Decidable (OverLimit t len) := by unfold OverLimit; infer_instance

/-- Closed form of `http3.local_limit k`. -/
structure LocalLimitResult (k : U64) where
  opt : Option U64
  eq : http3.local_limit k = ok opt
  on_settings : k.val = 4 → ∃ l : U64, opt = some l ∧ l.val = 2048
  on_priority : k.val = 984832 ∨ k.val = 984833 → ∃ l : U64, opt = some l ∧ l.val = 4104
  on_other : k.val ≠ 4 → k.val ≠ 984832 → k.val ≠ 984833 → opt = none

end Http3Rfc.Kinds
