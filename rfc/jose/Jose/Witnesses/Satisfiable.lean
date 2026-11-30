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
/-- RFC 7515 §5.2 and RFC 7519 §7.2 say when a JWS or JWT MUST be rejected
and never when it must be accepted, so the recipient that accepts nothing
meets them: its acceptances (none) are all valid. -/
theorem rejectAll_meets (valid : Bytes → Bytes → Prop) :
    ∀ wire payload, (fun (_ _ : Bytes) => False) wire payload → valid wire payload :=
  fun _ _ accepted => accepted.elim

end JoseProtoSpec.Satisfiable

end
