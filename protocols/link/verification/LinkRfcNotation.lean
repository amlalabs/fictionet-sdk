import LinkRfc

/-! # The notation of `LinkRfc`, for the files that state one rule each

`LinkRfc` writes the map from translated values to the spec's values with
local macros, which leave no constant of this package in a statement (the
RFC acceptance test, check 2). The files that add one theorem per rule of
`rfc/link` use the same macros; here they are scoped to `LinkRfc`, so
`open LinkRfc` brings them in. They expand to exactly what `LinkRfc`'s
do. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec

namespace LinkRfc

/-- `writes⟦I, e, W⟧`: the emitter state `e` of `I` writes `W`, whatever
rooms the calls get (`LinkRfc.writes_iff`). -/
scoped syntax "writes⟦" term ", " term ", " term "⟧" : term

scoped macro_rules
  | `(writes⟦$I, $e, $W⟧) => `(
    ∃ R : type_of% $e → List U8 → Prop, R $e $W ∧ ∀ e₁ (W₁ : List U8), R e₁ W₁ → ∀ out : Slice U8,
      ∃ (n : Usize) (done : Bool) (e₂ : _) (out' : Slice U8),
        emit.Emit.emit $I e₁ out = ok ((n, done), e₂, out') ∧
        n.val = min out.val.length W₁.length ∧
        out'.val = W₁.take n.val ++ out.val.drop n.val ∧
        (done = true ↔ n.val = W₁.length) ∧
        R e₂ (W₁.drop n.val))

/-- `addr⟦x⟧`: the IPv6 address whose 16 octets are `x` big-endian. -/
scoped syntax "addr⟦" term "⟧" : term

scoped macro_rules
  | `(addr⟦$x⟧) => `(Link.Nd.ip6At ((Wire.beBytes 16 ($x).val).map Link.ofWire) 0)

/-- `span⟦s, b⟧`: the octets of the span `s` of `b`. -/
scoped syntax "span⟦" term ", " term "⟧" : term

scoped macro_rules
  | `(span⟦$s, $b⟧) =>
    `(((($b).val.drop ($s).start.val).take (($s).end.val - ($s).start.val)).map Link.ofWire)

end LinkRfc
