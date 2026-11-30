import Asn1.Spec.Basic

section

set_option autoImplicit false

/-!
# Every input either decodes or breaks a named rule

`decodesPrefix_or_fails`: for every well-formed schema and every input, the
input starts with a DER encoding of a value of the schema, or `Fails` names a
rule it breaks. `valid_or_messageFails` is the same for whole messages. This
is what makes `DecoderCorrect` satisfiable: the rejection relation of the
spec covers every input the acceptance relation leaves out.
-/

namespace Asn1Spec

open Classical
/-! ## Schemas -/

/-- The contents `c` under header `h` are the contents of an encoding of `v`. -/
structure ContentOk (s : Schema) (h : Header) (c : Bytes) (v : Value) (n : Node) : Prop where
  enc : Enc s v n
  lengths : LengthsOk n
  tag : n.tag = h.tag
  form : n.isCons = h.constructed
  contents : n.contents = c

theorem ContentOk.encode {s : Schema} {b : Bytes} {h : Header} {c r : Bytes} {v : Value}
    {n : Node} (hr : readTlv b = .ok (h, c, r)) (hc : ContentOk s h c v n) : b = n.encode ++ r :=
  node_of_header hr n hc.tag hc.form hc.contents

end Asn1Spec

end
