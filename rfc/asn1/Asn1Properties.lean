import Asn1Properties.Header
import Asn1Properties.Basic
import Asn1Properties.Total
import Asn1Properties.Content
import Asn1Properties.Satisfiable
import Asn1Properties.Same
import Asn1Properties.PrimUnique
import Asn1Properties.Unique
import Asn1Properties.Roundtrip
import Asn1Properties.Disjoint
import Asn1Properties.IsDer

/-!
# Properties of the DER spec by itself

What is proved here about the rules of `Asn1ProtoSpec`, from those rules
alone (no implementation, no other package):

* The header reader and writer agree (`Asn1Properties.Header`):
  `readTlv_build` reads back what `identifierOctets` and `lengthOctets`
  write, and `readTlv_sound` shows `readTlv` accepts nothing else, so it
  never accepts a non-minimal tag number or length (X.690 8.1.2.4.2 c), 10.1).
* Every input decodes or breaks a named rule (`Asn1Properties.Total`,
  `Asn1Properties.Content`): for every well-formed schema and every input,
  `decodesPrefix_or_fails` and `valid_or_messageFails`. The rejection
  relation `Fails` covers every input the acceptance relation `Decodes`
  leaves out.
* Satisfiable (`Asn1Properties.Satisfiable`): `specDecoder` meets
  `DecoderCorrect` and `specEncoder` meets `EncoderCorrect`; on the RFC 8410
  Ed25519 algorithm identifier the decoder answers with a value and the
  encoder writes octets. A decoder that rejects everything and an encoder that
  writes nothing fail the spec.
* Wire format:
  * `SameValue` is an equivalence (`sameValue_equivalence`).
  * One meaning: an encoding tree is its octets (`node_encode_inj`), primitive
    contents denote one value (`primDecodes_unique`), and under a well-formed
    schema the values decoded from one input are one abstract value
    (`decodes_unique`, `decodesPrefix_unique`).
  * Round trip: what a sender encodes decodes to the same value
    (`encodes_decodes`); for every conforming encoder and decoder, the decoder
    reads what the encoder writes as the same abstract value (`roundtrip`); a
    conforming decoder accepts exactly the valid encodings
    (`decoderCorrect_accepts_iff`), with their one meaning
    (`decoderCorrect_value`).
  * The rejection rules never fire on a valid encoding
    (`messageFails_not_valid`), so an input is valid exactly when no rule
    rejects it (`valid_iff`), and a conforming decoder rejects exactly the
    invalid inputs (`decoderCorrect_error_iff`).

Not applicable: the DER rules describe no machine (no states to be stuck
in, no progress to promise), so "never stuck" and liveness do not apply.
The character rules are `Charsets`' own definitions, used as they are
(`Charsets.IsUcs`, `Charsets.Iso2022.Der`, `Charsets.Iso2022.SameString`), so
there is no restated copy to reconcile with that package.
-/

#print axioms Asn1Spec.valid_or_messageFails
#print axioms Asn1Spec.specDecoder_correct
#print axioms Asn1Spec.specEncoder_correct
#print axioms Asn1Spec.decodes_unique
#print axioms Asn1Spec.roundtrip
#print axioms Asn1Spec.valid_iff
