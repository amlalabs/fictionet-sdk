import Http3Fields

namespace Http3Spec

namespace Fields

def fieldValues (fields : List Field) (fieldName : Bytes) : List Bytes :=
  (fields.filter fun field => field.name == fieldName).map Qpack.FieldLine.value

/-- RFC 9110 section 8.6 and RFC 9114 sections 4.1.2 and 4.3.1 permit
identical Content-Length and authority recovery. The pseudo-header ordering
check prevents either replacement from hiding an invalid field ordering. -/
noncomputable def repair (fields : List Field) : List Field := by
  classical
  exact if ¬ (HttpSemantics.pseudoOrder false (projectFields fields) = true) then fields else
    let fields := repairContentLength fields
    match (fieldValues fields (Qpack.ascii ":authority")).head? with
    | none => fields
    | some authority =>
      if (fieldValues fields (Qpack.ascii ":authority")).all (fun value => value == authority)
      then replaceRepeated fields (Qpack.ascii ":authority") authority else fields

/-- The receiver's concrete normalization and optional recovery choice.
Raw fields are retained separately wherever byte-exact comparison is required. -/
noncomputable def prepare (fields : List Field) (recover : Bool) : List Field :=
  if recover then repair (normalize fields) else normalize fields

def pairs (fields : List Field) : FieldList := fields.map fun field => (field.name, field.value)

end Fields

/-- HTTP-owner knowledge for a promised request. The callbacks receive the
actual prepared decoded fields, including QPACK metadata. The protocol does
not infer authority or extension-method semantics from a method spelling. -/
structure PushRules where
  label : String := "base"
  knownSafe : List Qpack.FieldLine → Bool := fun fields =>
    let methods := Fields.fieldValues fields (Qpack.ascii ":method")
    methods == [lit "GET"] || methods == [lit "HEAD"] ||
      methods == [lit "OPTIONS"] || methods == [lit "TRACE"]
  cacheable : List Qpack.FieldLine → Bool := fun fields =>
    let methods := Fields.fieldValues fields (Qpack.ascii ":method")
    methods == [lit "GET"] || methods == [lit "HEAD"] || methods == [lit "POST"]
  authoritative : List Qpack.FieldLine → Bool := fun _ => true

instance : Repr PushRules where
  reprPrec rules _ := repr rules.label

/-- RFC 9114 section 4.6: the actual owner must know the request safe,
cacheable and authoritative, and no request content may be indicated.
This receiving policy declines unrepaired repeated lengths; the explicit
recovery path can replace identical values before reaching this decision. -/
def pushFieldsUsable (rules : PushRules) (fields : List Qpack.FieldLine) : Bool :=
  rules.knownSafe fields && rules.cacheable fields && rules.authoritative fields &&
  !(Fields.fieldValues fields (Qpack.ascii ":authority")).isEmpty &&
  match contentLengthOf (Fields.pairs fields) with
  | .absent | .value 0 => true
  | _ => false

#print axioms Fields.prepare
#print axioms Fields.pairs
#print axioms pushFieldsUsable

end Http3Spec
