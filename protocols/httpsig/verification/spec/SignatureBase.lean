module

public import StructuredFields
public import SignatureBase.Query

@[expose] public section

namespace SignatureBase

/-- The octets of each field line as HTTP field parsing delivers them. An
    HTTP/1.1 line may still hold obsolete folding; `unfold` removes it. -/
abbrev FieldLines := List (String × List UInt8)

inductive QueryFormat where
  | uninterpreted | form
  deriving Repr, DecidableEq

/-- Request context from HTTP, including the reconstructed target URI and the
    separately available components. The port contains its original digits,
    including any leading zeros. The query format records whether the query
    portion uses HTML form parameters under RFC 9421 §2.2.8. -/
structure Request where
  method : String
  targetUri : Option String := none
  host : Option String := none
  port : Option String := none
  scheme : Option String := none
  requestTarget : Option String := none
  path : Option String := none
  query : Option String := none
  queryFormat : QueryFormat := .uninterpreted
  deriving Repr, DecidableEq

inductive Control where
  | request (request : Request)
  | response (status : Nat)
  deriving Repr, DecidableEq

structure Message where
  control : Control
  headers : FieldLines := []
  trailers : FieldLines := []
  deriving Repr, DecidableEq

structure Context where
  target : Message
  relatedRequest : Option Message := none
  deriving Repr, DecidableEq

inductive ComponentParam where
  | sf | key (key : String) | bs | tr | req | name (name : String)
  deriving Repr, DecidableEq, BEq

structure Component where
  name : String
  params : List ComponentParam := []
  deriving Repr, DecidableEq

structure Input where
  components : List Component
  metadata : List (String × StructuredFields.Bare) := []
  deriving Repr, DecidableEq

inductive Error where
  | invalidComponent | duplicateComponent | invalidMetadata | unavailable
  | invalidValue | invalidLabel | duplicateLabel | mismatchedLabels | malformedField
  deriving Repr, DecidableEq

def tchar (c : Char) : Bool :=
  (c.isAlpha && c.toNat < 128) || c.isDigit || "!#$%&'*+-.^`_|~".contains c

def sfKey (s : String) : Bool :=
  (StructuredFields.serializeKey s.toList).isSome

def printable (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≤ 126

def derivedName (name : String) : Bool := name.toList.head? == some '@'

def lowercase (s : String) : String :=
  String.ofList (s.toList.map StructuredFields.lowerASCII)

def joinWith (separator : String) (values : List String) : String :=
  String.ofList (separator.toList.intercalate (values.map String.toList))

def sfString (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap fun c =>
    if c == '"' || c == '\\' then ['\\', c] else [c]) ++ "\""

def paramName : ComponentParam → String
  | .sf => "sf" | .key _ => "key" | .bs => "bs" | .tr => "tr" | .req => "req"
  | .name _ => "name"

def renderParam : ComponentParam → String
  | .key k => ";key=" ++ sfString k
  | .name n => ";name=" ++ sfString n
  | p => ";" ++ paramName p

def renderComponent (c : Component) : String :=
  sfString c.name ++ joinWith "" (c.params.map renderParam)

def metadataValueValid (name : String) (value : StructuredFields.Bare) : Bool :=
  let definedType := if ["created", "expires"].contains name then
      match value with | .integer _ => true | _ => false
    else if ["nonce", "alg", "keyid", "tag"].contains name then
      match value with | .string _ => true | _ => false
    else true
  definedType && (StructuredFields.serializeBare value).isSome

def parameterLineValue (input : Input) : String :=
  "(" ++ joinWith " " (input.components.map renderComponent) ++ ")" ++
    String.ofList ((StructuredFields.serializeParameters
      (input.metadata.map fun (k, v) => (k.toList, v))).getD [])

def sameComponent (a b : Component) : Bool :=
  a.name == b.name && a.params.length == b.params.length &&
    a.params.all (fun p => b.params.contains p)

def dictionaryKey (c : Component) : Option String :=
  c.params.findSome? (fun p => match p with | .key k => some k | _ => none)

def sameDictionaryMember (a b : Component) : Bool :=
  a.name == b.name && a.params.contains .req == b.params.contains .req &&
    a.params.contains .tr == b.params.contains .tr &&
    (dictionaryKey a).isSome && dictionaryKey a == dictionaryKey b

def uniqueComponents : List Component → Bool
  | [] => true
  | c :: cs => !(cs.any (fun d => sameComponent c d || sameDictionaryMember c d)) &&
      uniqueComponents cs

def validateComponent (component : Component) : Bool := Id.run do
  let name := component.name
  let params := component.params
  let names := params.map paramName
  if !(names.eraseDups.length == names.length) then return false
  if derivedName name then
    if name == "@query-param" then
      return names.contains "name" && params.all (fun p =>
        match p with
        | .req => true
        | .name n => n.toList.all printable
        | _ => false)
    return ["@method", "@target-uri", "@authority", "@scheme",
      "@request-target", "@path", "@query", "@status"].contains name &&
      params.all (fun p => p == .req) && !(name == "@status" && names.contains "req")
  if name.toList.isEmpty || !(name.toList.all tchar) || name != lowercase name then return false
  if names.contains "name" then return false
  if names.contains "bs" && (names.contains "sf" || names.contains "key") then return false
  return params.all (fun p => match p with | .key k => sfKey k | _ => true)

def validateInput (input : Input) : Except Error Unit := do
  if !(input.components.all validateComponent) then throw .invalidComponent
  if !(uniqueComponents input.components) then throw .duplicateComponent
  let keys := input.metadata.map Prod.fst
  if keys.eraseDups.length != keys.length ||
      !(input.metadata.all (fun (k, v) => sfKey k && metadataValueValid k v)) then
    throw .invalidMetadata

def trimOWS (line : List UInt8) : List UInt8 :=
  let ows := fun b : UInt8 => b == 32 || b == 9
  ((line.dropWhile ows).reverse.dropWhile ows).reverse

def isOWS (b : UInt8) : Bool := b == 32 || b == 9

/-- Whether CR is followed by LF and at least one SP or HTAB, the `CRLF RWS`
    of `obs-fold = OWS CRLF RWS` (RFC 9112 §5.2). -/
def foldFollows : List UInt8 → Bool
  | lineFeed :: next :: _ => lineFeed == 10 && isOWS next
  | _ => false

/-- The octets before the run of SP and HTAB that ends `text`. -/
def withoutTrailingOWS (text : List UInt8) : List UInt8 :=
  (text.reverse.dropWhile isOWS).reverse

/-- RFC 9421 §2.1 step 3 and §2.1.3 step 3.2: "Remove any obsolete line
    folding within the line, and replace it with a single space". A fold is
    `OWS CRLF RWS` (RFC 9112 §5.2), so the SP and HTAB octets before the CRLF
    are part of it. Each step handles the text up to the next CR; a CR that
    starts no fold is kept. Every step that continues consumes a CR, so the
    line's length is enough `steps`. -/
def unfoldWithin : Nat → List UInt8 → List UInt8
  | 0, line => line
  | steps + 1, line =>
    let text := line.takeWhile (· != 13)
    match line.dropWhile (· != 13) with
    | [] => text
    | cr :: tail =>
      if foldFollows tail then
        withoutTrailingOWS text ++ 32 :: unfoldWithin steps ((tail.drop 1).dropWhile isOWS)
      else text ++ cr :: unfoldWithin steps tail

/-- One field line with every obsolete fold replaced by a single SP. -/
def unfold (line : List UInt8) : List UInt8 := unfoldWithin line.length line

/-- RFC 9421 §2.1 steps 1 to 3: the occurrences of the named field in order,
    each stripped of leading and trailing whitespace and then unfolded. -/
def fieldLines (message : Message) (name : String) (trailer : Bool) : List (List UInt8) :=
  let fields := if trailer then message.trailers else message.headers
  fields.filterMap fun (key, value) =>
    if lowercase key == name then some (unfold (trimOWS value)) else none

def asciiOctets (bytes : List UInt8) : Option String :=
  if bytes.all (fun b => b == 9 || (32 ≤ b && b ≤ 126)) then
    some (String.ofList (bytes.map fun b => Char.ofNat b.toNat))
  else none

def byteSequence (bytes : List UInt8) : String :=
  ":" ++ String.ofList (StructuredFields.encode64 bytes) ++ ":"

/-- The Structured Field boundary accepts the field name and the trimmed octets
    of each occurrence in wire order. It yields strict serialization of the
    entire combined field, or of its named Dictionary member, respectively.
    A parser or type-lookup failure is represented by `none`. -/
structure StructuredFields where
  canonical : String → List (List UInt8) → Option String
  member : String → String → List (List UInt8) → Option String

def noStructuredFields : StructuredFields := ⟨fun _ _ => none, fun _ _ _ => none⟩

def structuredFields (kind : String → Option StructuredFields.Kind) : StructuredFields where
  canonical name values := do
    let kind ← kind name
    let field ← StructuredFields.parseBytes kind ([44, 32].intercalate values)
    String.ofList <$> StructuredFields.serialize field
  member name key values := do
    let some .dictionary := kind name | none
    let .dictionary entries ← StructuredFields.parseBytes .dictionary ([44, 32].intercalate values)
      | none
    let value ← StructuredFields.byKey entries key.toList
    String.ofList <$> StructuredFields.serializeMember value

def fieldValue (sf : StructuredFields) (message : Message) (c : Component) : Option String :=
  let values := fieldLines message c.name (c.params.contains .tr)
  if values.isEmpty then none
  else match dictionaryKey c with
    | some k => sf.member c.name k values
    | none =>
      if c.params.contains .sf then sf.canonical c.name values
      else if c.params.contains .bs then some (joinWith ", " (values.map byteSequence))
      else (values.mapM asciiOctets).map (joinWith ", ")

/-- RFC 9421 §2.2.3 lowercases the host and omits the default port. The
    significant digits determine whether a port is the scheme's default. -/
def authority (request : Request) : Option String := do
  let host ← request.host
  let scheme := request.scheme.map lowercase
  let suffix ← match request.port with
    | none => some ""
    | some port =>
        if !(port.toList.all StructuredFields.digits) then none else
        let significant := String.ofList (port.toList.dropWhile (· == '0'))
        some (if port = "" ∨ (scheme = some "http" ∧ significant = "80") ∨
          (scheme = some "https" ∧ significant = "443")
          then "" else ":" ++ port)
  return lowercase host ++ suffix

def queryValue (request : Request) (c : Component) : Option String := do
  if request.queryFormat ≠ .form then none else
  let name ← c.params.findSome? (fun p => match p with | .name n => some n | _ => none)
  let query ← request.query
  let pairs := encodedFormPairs query.toUTF8.toList
  match pairs.filter (fun pair => pair.1 == name) with
  | [(_, value)] => some value
  | _ => none

def requestValue (request : Request) (c : Component) : Option String :=
  match c.name with
  | "@method" => some request.method
  | "@target-uri" => request.targetUri
  | "@authority" => authority request
  | "@scheme" => request.scheme.map lowercase
  | "@request-target" => request.requestTarget
  | "@path" => request.path.map (fun p => if p.toList.isEmpty then "/" else p)
  | "@query" => some ("?" ++ request.query.getD "")
  | "@query-param" => queryValue request c
  | _ => none

def derivedValue (message : Message) (c : Component) : Option String :=
  match message.control with
  | .request request => requestValue request c
  | .response status => if c.name == "@status" && 100 ≤ status && status ≤ 599
      then some (String.ofList (StructuredFields.natDigits status)) else none

def selectMessage (context : Context) (c : Component) : Option Message :=
  if c.params.contains .req then
    match context.target.control, context.relatedRequest with
    | .response _, some request =>
      match request.control with | .request _ => some request | .response _ => none
    | _, _ => none
  else some context.target

def resolve (sf : StructuredFields) (context : Context) (c : Component) : Except Error String := do
  let some message := selectMessage context c | throw .unavailable
  let derived := derivedName c.name
  let some value := (if derived then derivedValue message c else fieldValue sf message c)
    | throw .unavailable
  if derived then
    if !(value.toList.all printable) || value.toList.head? == some ' ' ||
        value.toList.getLast? == some ' ' then
      throw .invalidValue
  else
    if !(value.toList.all fun c => c == '\t' || printable c) then throw .invalidValue
  return value

/-- The ordered canonical message contribution for this signature. Changes to
    the HTTP context are observable only through this projection. -/
def project (sf : StructuredFields) (context : Context) (input : Input) :
    Except Error (List String) :=
  input.components.mapM (resolve sf context)

def lines (input : Input) (values : List String) : List (List Char) :=
  (input.components.zipWith (fun c v => (renderComponent c ++ ": " ++ v).toList) values) ++
    [("\"@signature-params\": " ++ parameterLineValue input).toList]

def signatureBase (sf : StructuredFields) (context : Context) (input : Input) :
    Except Error String :=
  match validateInput input, project sf context input with
  | .error e, _ | .ok _, .error e => .error e
  | .ok _, .ok values =>
    let payload := lines input values
    if payload.all (fun line => line.all (fun c => c.toNat < 128 && c != '\n')) then
      .ok (String.ofList (['\n'].intercalate payload))
    else .error .invalidValue

/-- All realizations of the same canonical projection have the same base.
    This includes changes to uncovered input and canonicalization collisions. -/
theorem projection_preserves_base (sf : StructuredFields) (a b : Context) (input : Input)
    (h : project sf a input = project sf b input) :
    signatureBase sf a input = signatureBase sf b input := by
  unfold signatureBase
  rw [h]

/-- A change outside all covered component resolutions preserves the base,
    even when unrelated headers, trailers, or derived request data differ. -/
theorem uncovered_changes_preserve_base (sf : StructuredFields) (a b : Context) (input : Input)
    (h : ∀ c ∈ input.components, resolve sf a c = resolve sf b c) :
    signatureBase sf a input = signatureBase sf b input := by
  apply projection_preserves_base
  unfold project
  generalize input.components = components at h ⊢
  induction components with
  | nil => rfl
  | cons c cs ih =>
    rw [List.mapM_cons, List.mapM_cons, h c (by simp), ih]
    intro d hd
    exact h d (by simp [hd])

theorem project_length (sf : StructuredFields) (context : Context) (input : Input)
    {values : List String} (h : project sf context input = .ok values) :
    values.length = input.components.length := by
  unfold project at h
  generalize input.components = components at h ⊢
  induction components generalizing values with
  | nil =>
    change Except.ok [] = Except.ok values at h
    simp [← Except.ok.inj h]
  | cons c cs ih =>
    rw [List.mapM_cons] at h
    cases hc : resolve sf context c with
    | error err => rw [hc] at h; contradiction
    | ok v =>
      cases hs : cs.mapM (resolve sf context) with
      | error err => rw [hc, hs] at h; contradiction
      | ok rest =>
        rw [hc, hs] at h
        change Except.ok (v :: rest) = Except.ok values at h
        simp [← Except.ok.inj h, ih hs]

private theorem recover_zip (cs : List Component) (a b : List String)
    (ha : a.length = cs.length) (hb : b.length = cs.length)
    (h : cs.zipWith (fun c v => (renderComponent c ++ ": " ++ v).toList) a =
      cs.zipWith (fun c v => (renderComponent c ++ ": " ++ v).toList) b) : a = b := by
  induction cs generalizing a b with
  | nil => simp_all
  | cons c cs ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp at ha hb
        simp only [List.zipWith_cons_cons, List.cons.injEq] at h
        have hv : x = y := by
          apply String.toList_injective
          simpa using h.1
        rw [hv, ih xs ys ha hb h.2]

private theorem base_success (sf : StructuredFields) (ctx : Context) (input : Input)
    (values : List String) (wire : String)
    (hp : project sf ctx input = .ok values)
    (hb : signatureBase sf ctx input = .ok wire) :
    wire.toList.splitOn '\n' = lines input values := by
  unfold signatureBase at hb
  cases hi : validateInput input with
  | error e => rw [hi] at hb; contradiction
  | ok u =>
    rw [hi, hp] at hb
    change (if (lines input values).all (fun line =>
        line.all (fun c => c.toNat < 128 && c != '\n')) then
      Except.ok (String.ofList (['\n'].intercalate (lines input values)))
      else Except.error Error.invalidValue) = .ok wire at hb
    split at hb
    · rename_i hvalid
      rw [← Except.ok.inj hb]
      rw [String.toList_ofList, List.splitOn_intercalate]
      · intro line hl hlf
        have hch := List.all_eq_true.mp (List.all_eq_true.mp hvalid line hl) '\n' hlf
        simp at hch
      · simp [lines]
    · contradiction

/-- For a fixed ordered Signature-Input, two successful bases are equal
    exactly when all covered canonical values are equal. -/
theorem successful_base_eq_iff (sf : StructuredFields) (a b : Context) (input : Input)
    (va vb : List String) (ba bb : String)
    (hpa : project sf a input = .ok va) (hpb : project sf b input = .ok vb)
    (hba : signatureBase sf a input = .ok ba) (hbb : signatureBase sf b input = .ok bb) :
    ba = bb ↔ va = vb := by
  constructor
  · intro h
    have ha := base_success sf a input va ba hpa hba
    have hb := base_success sf b input vb bb hpb hbb
    rw [h, hb] at ha
    unfold lines at ha
    exact recover_zip input.components va vb (project_length sf a input hpa)
      (project_length sf b input hpb) (List.append_cancel_right ha.symm)
  · intro h
    have hp : project sf a input = project sf b input := by rw [hpa, hpb, h]
    have hb := projection_preserves_base sf a b input hp
    rw [hba, hbb] at hb
    exact Except.ok.inj hb

/-- Successful output alone suffices to recover equality of the
    effective projections. -/
theorem successful_base_determines_projection (sf : StructuredFields) (a b : Context)
    (input : Input) (ba bb : String)
    (hba : signatureBase sf a input = .ok ba) (hbb : signatureBase sf b input = .ok bb) :
    ba = bb ↔ project sf a input = project sf b input := by
  have projectOk (ctx : Context) (wire : String)
      (hb : signatureBase sf ctx input = .ok wire) :
      ∃ vs, project sf ctx input = .ok vs := by
    unfold signatureBase at hb
    cases h : project sf ctx input with
    | ok vs => exact ⟨vs, rfl⟩
    | error err =>
      rw [h] at hb
      cases hv : validateInput input <;> rw [hv] at hb <;> contradiction
  obtain ⟨va, hpa⟩ := projectOk a ba hba
  obtain ⟨vb, hpb⟩ := projectOk b bb hbb
  rw [hpa, hpb, Except.ok.injEq]
  exact successful_base_eq_iff sf a b input va vb ba bb hpa hpb hba hbb

/-- Changing an effective covered value changes the wire base, assuming
    both sides can construct a base. The index is in coverage order. -/
theorem covered_value_changes_base (sf : StructuredFields) (a b : Context) (input : Input)
    (va vb : List String) (ba bb : String) (i : Nat)
    (hpa : project sf a input = .ok va) (hpb : project sf b input = .ok vb)
    (hba : signatureBase sf a input = .ok ba) (hbb : signatureBase sf b input = .ok bb)
    (changed : va[i]? ≠ vb[i]?) : ba ≠ bb := by
  intro h
  exact changed (congrArg (fun vs : List String => vs[i]?)
    ((successful_base_eq_iff sf a b input va vb ba bb hpa hpb hba hbb).mp h))

abbrev SignatureInputFields := List (List (String × Input))
abbrev SignatureFields := List (List (String × List UInt8))

/-- Apply this check to entries in the order supplied by all field lines,
    before generic Dictionary processing could overwrite a duplicate label. -/
def pairFields (inputs : SignatureInputFields) (signatures : SignatureFields) :
    Except Error (List (String × Input × List UInt8)) := do
  let inputs := inputs.flatten
  let signatures := signatures.flatten
  let inputLabels := inputs.map Prod.fst
  let signatureLabels := signatures.map Prod.fst
  if !(inputLabels.all sfKey && signatureLabels.all sfKey) then throw .invalidLabel
  if inputLabels.eraseDups.length != inputLabels.length ||
      signatureLabels.eraseDups.length != signatureLabels.length then throw .duplicateLabel
  if inputs.isEmpty || inputLabels.length != signatureLabels.length then throw .mismatchedLabels
  inputs.mapM fun (label, input) => do
    let some (_, signature) := signatures.find? (fun entry => entry.1 == label)
      | throw .mismatchedLabels
    validateInput input
    return (label, input, signature)

def renderSignatureInput (input : List (String × Input)) : String :=
  joinWith ", " (input.map fun (label, spec) => label ++ "=" ++ parameterLineValue spec)

def renderSignature (signature : List (String × List UInt8)) : String :=
  joinWith ", " (signature.map fun (label, value) => label ++ "=" ++ byteSequence value)

def decodeComponentParam : StructuredFields.Key × StructuredFields.Bare →
    Except Error ComponentParam
  | (key, value) =>
    match String.ofList key, value with
    | "sf", .boolean true => .ok .sf
    | "bs", .boolean true => .ok .bs
    | "tr", .boolean true => .ok .tr
    | "req", .boolean true => .ok .req
    | "key", .string value => .ok (.key (String.ofList value))
    | "name", .string value => .ok (.name (String.ofList value))
    | _, _ => .error .invalidComponent

def decodeComponent (item : StructuredFields.Item) : Except Error Component := do
  let .string name := item.bare | throw .invalidComponent
  return ⟨String.ofList name, ← item.parameters.mapM decodeComponentParam⟩

def decodeInput (member : StructuredFields.Member) : Except Error Input := do
  let .inner items params := member | throw .malformedField
  return ⟨← items.mapM decodeComponent, params.map fun (k, v) => (String.ofList k, v)⟩

/-- RFC 9421 §4.2: "The member's value is a Byte Sequence". The section
    defines no parameters and does not make their presence an error (RFC 9651
    §2.3), so parameters on the Item do not affect the signature value. -/
def decodeSignature (member : StructuredFields.Member) : Except Error (List UInt8) :=
  match member with
  | .item ⟨.bytes value, _⟩ => .ok value
  | _ => .error .malformedField

def decodeFieldLine (decode : StructuredFields.Member → Except Error α) (line : List UInt8) :
    Except Error (List (String × α)) := do
  let some str := asciiOctets (trimOWS line) | throw .malformedField
  let chars := str.toList
  if chars.isEmpty then return []
  let some entries := StructuredFields.commaSeparated StructuredFields.entry
    (fun acc entry => entry :: acc) (chars.length + 1) [] chars | throw .malformedField
  entries.reverse.mapM fun (label, member) => do
    return (String.ofList label, ← decode member)

/-- Combine the occurrences of one field name within one HTTP section
    before decoding its Dictionary. A present signature field has at least one member. -/
def decodeFieldSection (decode : StructuredFields.Member → Except Error α)
    (lines : List (List UInt8)) : Except Error (List (String × α)) := do
  if lines.isEmpty then return []
  let entries ← decodeFieldLine decode ([44, 32].intercalate (lines.map trimOWS))
  if entries.isEmpty then throw .malformedField
  return entries

/-- Parse the header and trailer sections separately and enforce label
    uniqueness and pairing across the whole message. -/
def parseSignatureSections (headerInputs headerSignatures trailerInputs trailerSignatures : List (List UInt8)) :
    Except Error (List (String × Input × List UInt8)) := do
  let inputs ← decodeFieldSection decodeInput headerInputs
  let signatures ← decodeFieldSection decodeSignature headerSignatures
  let trailingInputs ← decodeFieldSection decodeInput trailerInputs
  let trailingSignatures ← decodeFieldSection decodeSignature trailerSignatures
  pairFields [inputs, trailingInputs] [signatures, trailingSignatures]

/-- Parse and pair signature fields supplied in one header section. -/
def parseSignatureFields (inputs signatures : List (List UInt8)) :
    Except Error (List (String × Input × List UInt8)) :=
  parseSignatureSections inputs signatures [] []

inductive AAuthEndpoint where
  | resource | permissionServer | authorizationServer | revocation
  deriving Repr, DecidableEq

inductive RequestContent where
  | absent | present
  deriving Repr, DecidableEq

def plainComponents (names : List String) : List Component :=
  names.map fun name => ⟨name, []⟩

/-- Coverage required by draft-hardt-oauth-aauth-protocol-11 §§11.3.3.1 and 11.12.1. -/
def aauthRequired (endpoint : AAuthEndpoint) (body : RequestContent) : List Component :=
  plainComponents (["@method", "@authority", "@path", "signature-key"] ++
    match endpoint, body with
    | .revocation, _ | .permissionServer, .present | .authorizationServer, .present =>
      ["content-digest", "content-type"]
    | _, _ => [])

/-- A resource profile declaring Content-Digest as an additional component. -/
def aauthResourceWithDigest : List Component :=
  aauthRequired .resource .present ++ plainComponents ["content-digest"]

def covers (input : Input) (required : List Component) : Bool :=
  required.all fun c => input.components.any (sameComponent c)

/-- Extract the required Integer creation time for §11.3.3.2. The
    verifier derives the signing algorithm from the key. -/
def aauthCreated (input : Input) : Option Int :=
  match (input.metadata.find? (fun p => p.1 == "created")).map Prod.snd with
  | some (.integer seconds) => some seconds
  | _ => none

/-- Agent signature input requirements in §§11.3.3.1–11.3.3.2.
    The signer obtains its current time and extra coverage from the caller. -/
def aauthAgentInput (endpoint : AAuthEndpoint) (body : RequestContent)
    (additional : List Component) (now : Int) (input : Input) : Bool :=
  decide (endpoint ≠ .revocation) &&
    (validateInput input).isOk &&
    covers input (aauthRequired endpoint body ++ additional) &&
    aauthCreated input == some now &&
    !(input.metadata.any fun p => p.1 == "alg")

end SignatureBase
