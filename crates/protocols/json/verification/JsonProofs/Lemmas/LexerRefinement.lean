module

public import JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.Interface
public import JsonProofs.Lemmas.LexerByte
public import JsonProofs.Lemmas.StringPlainRun
public import JsonProofs.Effect.Lex.Byte
public import JsonProofs.Effect.Lex.Exponent
public import JsonProofs.Effect.Lex.Number
public import JsonProofs.Effect.Lex.StringScan

@[expose] public section

open Aeneas Aeneas.Std
open fictionet_proto_json

namespace JsonProtoSpec

/-- On a scalar already represented as a Lean character, the Rust check
accepts exactly the interoperable characters in the I-JSON profile. -/
theorem lexerScalarInteroperable (scalar : U32) (value : Char) (h : scalar.val = value.toNat) :
    lex.validate_scalar scalar = .ok (.Ok ()) ↔ interoperableScalar value := by
  have valid : value.toNat.isValidChar := value.valid
  rw [lexerScalarAccepted, h, interoperableScalar, Rfc.InteroperableScalar]
  have range : value.toNat ≤ 0x10ffff := by
    rcases valid with hsmall | ⟨_, hlarge⟩ <;> omega
  have noSurrogate : ¬ (0xd800 ≤ value.toNat ∧ value.toNat ≤ 0xdfff) := by
    rcases valid with hsmall | ⟨hlarge, _⟩ <;> omega
  simp [range, noSurrogate]

end JsonProtoSpec
