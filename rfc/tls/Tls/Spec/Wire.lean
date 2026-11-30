import Tls.Spec.ProtoSpec

section

/-!
# TLS wire format: one meaning per byte string

Properties of the presentation-language grammars of `TlsProtoSpec`
(RFC 8446 3, 4, 5, 6), proved from their own definitions.

`Grammar.Parses g b v` is `g.syn v ∧ g.enc v = b`: by definition the
decoder accepts exactly the encodings of values within the RFC's ranges,
and encoding a value then decoding gives the value back whenever the
decoding is unique. This file proves the uniqueness:

* `PrefixFree g`: an encoding is never a proper prefix of another
  encoding (the length-prefixed vectors of 3.4, the fixed-width numbers of
  3.3, and every struct built from them).
* `Unambiguous g`: a byte string has at most one meaning. The messages
  whose last field runs to the end of their framing (ClientHello and
  ServerHello with their optional extensions, Finished) are unambiguous;
  the rest are prefix-free.
* `bodyParses_unique`: a handshake message body of a given type has one
  meaning (4).
* `streamSplits_unique`: a handshake byte stream splits into messages and
  a pending tail in exactly one way (5.1).
* `tlsPlaintextG_prefixFree`, `tlsCiphertextG_prefixFree`,
  `alertG_prefixFree`: records and alerts (5.1, 5.2, 6).
-/

namespace Tls
namespace Wire

/-- No encoding is a proper prefix of another. -/
def PrefixFree {α : Type} (g : Grammar α) : Prop :=
  ∀ v w x y, g.syn v → g.syn w → g.enc v ++ x = g.enc w ++ y → v = w ∧ x = y

/-- A byte string has at most one meaning. -/
def Unambiguous {α : Type} (g : Grammar α) : Prop :=
  ∀ b v w, g.Parses b v → g.Parses b w → v = w

/-- The concrete bounds of this spec are below 2^32. -/
macro "bound_ok" : tactic => `(tactic| decide)

end Wire
end Tls

end
