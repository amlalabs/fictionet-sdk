module

import all Jose.Facts.Base64
import all Jose.Facts.ProtoSpec
import all Jose.Spec.Base64
import all Jose.Spec.ProtoSpec
import all Jose.Spec.Rfc
public import Jose.Witnesses.Fixtures
public import JsonProtoSpec.Grammar
import all JsonProtoSpec.Grammar
public import JsonProtoSpec.Lexical
import all JsonProtoSpec.Lexical
public import JsonProtoSpec.Properties
import all JsonProtoSpec.Properties

section

@[expose] public section

open Aeneas.Std Wire
namespace JoseProtoSpec.Satisfiable
/-- Both sides at once: the producer's output is the RFC's, and the
recipient accepts it. -/
theorem satisfiable :
    CompactCreation (fun _ => True) privateKey header payload rfcWire ∧
      RfcCompactValidation .reject .reject (fun _ => False) .acceptViolations .uncofactored publicKey
        rfcWire payload :=
  ⟨rfc8037_creation _, rfc8037_validation _ _ _ _ trivial⟩

end JoseProtoSpec.Satisfiable

end
