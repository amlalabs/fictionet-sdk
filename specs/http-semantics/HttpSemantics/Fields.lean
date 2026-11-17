import WirePrelude

/-! HTTP field syntax and meaning, RFC 9110 sections 5 and 7.6.1.
These are specifications over octets, with no implementation imports.
-/

namespace HttpSemantics

/-- RFC 9110 section 5: octets use the common wire prelude. -/
abbrev Byte := Wire.Byte
/-- RFC 9110 section 5: fields are octet strings, not Unicode strings. -/
abbrev Bytes := Wire.Bytes

/-- ASCII literals used by the RFC grammars (RFC 9110 section 2.1). -/
def ascii (s : String) : Bytes := s.toUTF8.toList.map (fun b => Wire.byte b.toNat)

/-- RFC 5234 Appendix B.1, used by RFC 9110 section 5.6.2. -/
def digit (b : Byte) : Bool := 48 ≤ b.val && b.val ≤ 57
/-- RFC 5234 Appendix B.1, used by RFC 9110 section 5.6.2. -/
def alpha (b : Byte) : Bool := (65 ≤ b.val && b.val ≤ 90) || (97 ≤ b.val && b.val ≤ 122)
/-- RFC 9113 section 8.2.1; RFC 9114 section 4.2: uppercase ASCII. -/
def upper (b : Byte) : Bool := 65 ≤ b.val && b.val ≤ 90
/-- RFC 9110 section 5.1: ASCII case folding, leaving every other byte intact. -/
def lowerByte (b : Byte) : Byte := if upper b then Wire.byte (b.val + 32) else b
/-- RFC 9110 section 5.1: field names compare after ASCII case folding. -/
def lower (bs : Bytes) : Bytes := bs.map lowerByte
/-- RFC 9110 section 5.1: case-insensitive equality, independent of locale. -/
def sameName (a b : Bytes) : Bool := lower a == lower b

/-- RFC 9110 section 5.6.2: the complete tchar production. -/
def tchar (b : Byte) : Bool := digit b || alpha b || (ascii "!#$%&'*+-.^_`|~").contains b
/-- RFC 9110 sections 5.1 and 5.6.2: field-name = token = 1*tchar. -/
def fieldName (bs : Bytes) : Bool := !bs.isEmpty && bs.all tchar
/-- RFC 9110 section 5.6.3: OWS and BWS consist of SP and HTAB. -/
def wsp (b : Byte) : Bool := b.val == 32 || b.val == 9
/-- RFC 9110 section 5.6.3: optional whitespace. -/
def ows (bs : Bytes) : Bool := bs.all wsp
/-- RFC 9110 section 5.6.3: required whitespace. -/
def rws (bs : Bytes) : Bool := !bs.isEmpty && ows bs
/-- RFC 9110 section 5.5: leading and trailing whitespace is excluded. -/
def trim (bs : Bytes) : Bytes := ((bs.dropWhile wsp).reverse.dropWhile wsp).reverse
/-- RFC 9110 section 5.5: VCHAR or obs-text, including 0x80 through 0xff. -/
def fieldVchar (b : Byte) : Bool := (33 ≤ b.val && b.val ≤ 126) || 128 ≤ b.val
/-- RFC 9110 section 5.5: the characters allowed inside a field value. -/
def fieldChars (bs : Bytes) : Bool := bs.all (fun b => fieldVchar b || wsp b)
/-- RFC 9110 section 5.5: field-value = *field-content. Empty is allowed;
nonempty values begin and end with field-vchar. -/
def fieldValue (bs : Bytes) : Bool :=
  fieldChars bs && !bs.head?.any wsp && !bs.getLast?.any wsp
/-- RFC 9110 section 5.5: the three dangerous characters requiring rejection
or replacement with SP before any interpretation or forwarding. -/
def dangerous (b : Byte) : Bool := b.val == 0 || b.val == 10 || b.val == 13
/-- RFC 9110 section 5.5: replace every CR, LF and NUL, rather than deleting it. -/
def repair (bs : Bytes) : Bytes := bs.map (fun b => if dangerous b then Wire.byte 32 else b)
/-- RFC 9110 section 5.5: other controls may only be retained in a safe context.
`safeContext` is evidence supplied by the particular field's semantics. General
HTTP forwarding does not establish such evidence. Valid generic values have
one meaning; dangerous values permit rejection or complete SP replacement. -/
def ReceiveValue (safeContext : Bool) (raw : Bytes) (out : Option Bytes) : Prop :=
  let cleaned := repair raw
  let allowed := fieldChars cleaned || safeContext
  (out = none ∧ (raw.any dangerous = true ∨ fieldChars cleaned = false)) ∨
  (allowed = true ∧ out = some (trim cleaned))

/-- RFC 9110 section 5.6.3: BWS is not generated and has no received meaning. -/
def SendBws (raw : Bytes) : Prop := raw = []
/-- RFC 9110 section 5.6.3: recipients parse and remove BWS. -/
def ReceiveBws (raw meaning : Bytes) : Prop := ows raw = true ∧ meaning = []

/-- RFC 9110 section 5.6.4: qdtext. -/
def qdtext (b : Byte) : Bool :=
  wsp b || b.val == 33 || (35 ≤ b.val && b.val ≤ 91) ||
  (93 ≤ b.val && b.val ≤ 126) || 128 ≤ b.val
/-- RFC 9110 section 5.6.4: the byte after a quoted-pair backslash. -/
def quotedPairChar (b : Byte) : Bool := wsp b || fieldVchar b
/-- RFC 9110 section 5.6.4: quoted-pair denotes precisely its following byte. -/
inductive QuotedBody : Bytes → Bytes → Prop where
  | nil : QuotedBody [] []
  | plain {b raw value} : qdtext b = true → QuotedBody raw value →
      QuotedBody (b :: raw) (b :: value)
  | pair {b raw value} : quotedPairChar b = true → QuotedBody raw value →
      QuotedBody (Wire.byte 92 :: b :: raw) (b :: value)
/-- RFC 9110 section 5.6.4: quotes delimit a single value, including commas. -/
def Quoted (raw value : Bytes) : Prop :=
  ∃ body, raw = Wire.byte 34 :: (body ++ [Wire.byte 34]) ∧ QuotedBody body value
/-- RFC 9110 section 5.6.6: token and quoted parameter values have the same meaning. -/
def TokenOrQuoted (raw value : Bytes) : Prop :=
  (fieldName raw = true ∧ value = raw) ∨ Quoted raw value
/-- RFC 9110 section 5.6.6: no whitespace, including BWS, around equals. -/
def Parameter (raw fname value : Bytes) : Prop :=
  ∃ v, raw = fname ++ [Wire.byte 61] ++ v ∧ fieldName fname = true ∧ TokenOrQuoted v value
/-- RFC 9110 section 5.6.5: ctext excludes parentheses and backslash. -/
def ctext (b : Byte) : Bool :=
  wsp b || (33 ≤ b.val && b.val ≤ 39) || (42 ≤ b.val && b.val ≤ 91) ||
    (93 ≤ b.val && b.val ≤ 126) || 128 ≤ b.val
/-- RFC 9110 section 5.6.5: comments may nest only where the field grammar
allows them. Quoted-pair permits an escaped parenthesis or backslash. -/
inductive CommentBody : Bytes → Prop where
  | nil : CommentBody []
  | plain {b rest} : ctext b = true → CommentBody rest → CommentBody (b :: rest)
  | pair {b rest} : quotedPairChar b = true → CommentBody rest → CommentBody (Wire.byte 92 :: b :: rest)
  | nested {body rest} : CommentBody body → CommentBody rest →
      CommentBody (Wire.byte 40 :: (body ++ Wire.byte 41 :: rest))
/-- RFC 9110 section 5.6.5: comment = "(" *( ctext / quoted-pair / comment ) ")". -/
def Comment (raw : Bytes) : Prop :=
  ∃ body, raw = Wire.byte 40 :: (body ++ [Wire.byte 41]) ∧ CommentBody body
/-- RFC 9110 section 5.6.6: the generic parameter sequence; an empty
semicolon slot is allowed, but whitespace around equals is not. Parameter names
are returned folded, while parameter values retain their field-defined case. -/
inductive Parameters : Bytes → List (Bytes × Bytes) → Prop where
  | nil : Parameters [] []
  | empty {before after rest values} : ows before = true → ows after = true →
      Parameters rest values → Parameters (before ++ [Wire.byte 59] ++ after ++ rest) values
  | value {before after raw fname value rest values} : ows before = true → ows after = true →
      Parameter raw fname value → Parameters rest values →
      Parameters (before ++ [Wire.byte 59] ++ after ++ raw ++ rest) ((lower fname, value) :: values)

/-- RFC 9110 sections 5.6.1.1 and 5.6.1.2: an element grammar, not a split
on every comma. An element may contain a comma in a quoted string. -/
abbrev Language := Bytes → Prop
/-- RFC 9110 section 5.6.1.1: generated lists have no empty elements. -/
inductive SendListTail (element : Language) : Bytes → List Bytes → Prop where
  | nil : SendListTail element [] []
  | cons {before after item raw items} : ows before = true → ows after = true →
      item ≠ [] → element item → SendListTail element raw items →
      SendListTail element (before ++ [Wire.byte 44] ++ after ++ item ++ raw) (item :: items)
/-- RFC 9110 section 5.6.1.1: #element, with semantic cardinality bounds.
`none` means no upper bound. Empty whole lists remain permitted at minimum zero. -/
def SendList (element : Language) (minimum : Nat) (maximum : Option Nat)
    (raw : Bytes) (items : List Bytes) : Prop :=
  minimum ≤ items.length ∧ (∀ n, maximum = some n → items.length ≤ n) ∧
  ((raw = [] ∧ items = []) ∨
   ∃ item tail rest, raw = item ++ tail ∧ items = item :: rest ∧
     item ≠ [] ∧ element item ∧ SendListTail element tail rest)
/-- RFC 9110 section 5.6.1.2: optional list elements; empties do not count. -/
def ListElement (element : Language) (raw : Bytes) (item : Option Bytes) : Prop :=
  (raw = [] ∧ item = none) ∨ (raw ≠ [] ∧ element raw ∧ item = some raw)
/-- RFC 9110 section 5.6.1.2: receiving lists ignores empty elements, preserving
nonempty order and tracking empty elements independently of semantic cardinality. -/
inductive ReceiveListTail (element : Language) : Bytes → List Bytes → Nat → Prop where
  | nil : ReceiveListTail element [] [] 0
  | cons {before after item raw value items empties} :
      ows before = true → ows after = true → ListElement element item value →
      ReceiveListTail element raw items empties →
      ReceiveListTail element (before ++ [Wire.byte 44] ++ after ++ item ++ raw)
        (value.toList ++ items) (empties + if value.isNone then 1 else 0)
/-- RFC 9110 section 5.6.1.2: the grammar and cardinality of received lists.
The RFC specifies no universal numeric bound on a reasonable number of empty
elements. `emptyLimit` is the recipient's resource policy, not a wire constant.
The implementation must also accept the RFC's common mistakes (see the interface).
This relation cannot be replaced by plain comma splitting for quoted elements. -/
def ReceiveList (element : Language) (minimum : Nat) (maximum : Option Nat)
    (emptyLimit : Nat) (raw : Bytes) (items : List Bytes) : Prop :=
  minimum ≤ items.length ∧ (∀ n, maximum = some n → items.length ≤ n) ∧
  ∃ item tail value rest empties,
    raw = item ++ tail ∧ ListElement element item value ∧
    ReceiveListTail element tail rest empties ∧ items = value.toList ++ rest ∧
    empties + (if value.isNone then 1 else 0) ≤ emptyLimit

/-- RFC 9110 section 5.2: a field line, after transport framing is removed. -/
structure Field where
  «name» : Bytes
  value : Bytes
  deriving DecidableEq, Repr
/-- RFC 9110 sections 5.1 to 5.3: lookup preserves same-name order. -/
def values (fs : List Field) (fname : Bytes) : List Bytes :=
  (fs.filter (fun f => sameName f.name fname)).map (·.value)
/-- RFC 9110 section 5.2: absent differs from present with an empty value. -/
def combined (fs : List Field) (fname : Bytes) : Option Bytes :=
  match values fs fname with
  | [] => none
  | v :: rest => some (rest.foldl (fun acc w => acc ++ [Wire.byte 44] ++ w) v)
/-- RFC 9110 section 5.3: optional OWS at each recombination boundary. -/
inductive Join : List Bytes → Bytes → Prop where
  | one (v) : Join [v] v
  | more {v raw rest ws} : ows ws = true → Join rest raw →
      Join (v :: rest) (v ++ [Wire.byte 44] ++ ws ++ raw)
/-- RFC 9110 section 5.3: field definitions decide which fields permit lists;
this is not a registry. Set-Cookie is separately preserved and never joined. -/
def MayRepeat (listBased : Bytes → Bool) (fname : Bytes) : Bool :=
  listBased (lower fname) || sameName fname (ascii "set-cookie")
/-- RFC 9110 sections 5.3, 6.6.1, 6.6.2, 7.2, 7.6.1, 7.8, 8.3, 8.6,
10.1.1 and 10.1.4; RFC 9112 section 6.1: known singleton/list definitions.
Extension metadata cannot turn Content-Length, Host or Set-Cookie into a list. -/
def listBasedField (other : Bytes → Bool) (fname : Bytes) : Bool :=
  if ["host", "content-length", "content-type", "date", "set-cookie", "cookie"].any
      (fun n => sameName fname (ascii n)) then false
  else if ["connection", "trailer", "te", "upgrade", "expect", "transfer-encoding"].any
      (fun n => sameName fname (ascii n)) then true
  else other (lower fname)
/-- RFC 9110 section 5.3: check same-name repetition over all field lines in
the message, including both headers and trailers. -/
def SendRepeats (listBased : Bytes → Bool) (fs : List Field) : Prop :=
  ∀ f ∈ fs, (values fs f.name).length ≤ 1 ∨ MayRepeat (listBasedField listBased) f.name = true
/-- RFC 9110 section 5.3: recombination cannot change meaning or Set-Cookie.
Different-name order is immaterial; order within every name is preserved. -/
def SameFields (listBased : Bytes → Bool) (a b : List Field) : Prop :=
  ∀ fname, (values a fname = [] ↔ values b fname = []) ∧
    (if listBasedField listBased (lower fname) ∧ sameName fname (ascii "set-cookie") = false then
       values a fname ≠ [] → ∃ raw, Join (values a fname) raw ∧ Join (values b fname) raw
     else values a fname = values b fname)

/-- RFC 9110 section 7.6.1: the fixed connection-specific names, with TE
handled by the version's request-only exception. Extra names may be designated
by Connection or by the semantics of a negotiated extension. -/
def connectionSpecific (fname : Bytes) : Bool :=
  ["connection", "proxy-connection", "keep-alive", "transfer-encoding", "upgrade"].any
    (fun n => sameName fname (ascii n))
/-- RFC 9110 section 7.6.1: connection options are tokens, case-insensitive.
Empty elements are ignored; invalid Connection syntax is rejected by its grammar. -/
def connectionOptions (fs : List Field) : List Bytes :=
  (values fs (ascii "connection")).flatMap (fun v =>
    ((v.splitOn (Wire.byte 44)).map (fun n => lower (trim n))).filter (fun n => !n.isEmpty))
/-- RFC 9110 sections 5.6.1.1 and 7.6.1: generated Connection uses the
sender's token-list grammar, not a permissive delimiter split. -/
def SendConnectionSyntax (fs : List Field) : Prop :=
  ∀ raw, combined fs (ascii "connection") = some raw →
    ∃ options, SendList (fun s => fieldName s = true) 0 none raw options
/-- RFC 9110 section 7.6.1: senders name all fields carrying connection
control and never name fields intended for all recipients. -/
def SendConnectionOptions (control endToEnd : Bytes → Bool) (fs trailers : List Field) : Prop :=
  SendConnectionSyntax fs ∧ (∀ f ∈ fs ++ trailers,
    ((["te", "upgrade", "keep-alive"].any (fun n => sameName f.name (ascii n))) ||
      control (lower f.name)) = true → sameName f.name (ascii "connection") = false →
      (connectionOptions fs).contains (lower f.name) = true) ∧
  (∀ n ∈ connectionOptions fs, endToEnd n = false ∧
    ["cache-control", "content-type", "content-length", "content-encoding", "content-language",
      "content-location", "date", "trailer", "expect", "host"].all (fun f => !sameName n (ascii f)) = true)
/-- RFC 9110 sections 5.1, 5.3 and 7.6.1: forwarding removes Connection and
every field it names from both sections. Remaining unknown fields are preserved,
unless explicitly blocked or transformed by configuration. These are the carried
fields after removal, before adding this hop's newly generated fields or configured
replacement values; those separately obey the sender's generation obligations.
RFC 9110 section 6.5.1 and RFC 9112 section 7.1.2 permit discarding trailers
independently of headers, unless this recipient advertised their retention. -/
def ForwardFields (listBased configured : Bytes → Bool) (retainTrailers : Bool)
    (headers trailers outHeaders outTrailers : List Field) : Prop :=
  let strip := fun f : Field => sameName f.name (ascii "connection") ||
    (connectionOptions headers).contains (lower f.name) || configured (lower f.name)
  SameFields listBased (headers.filter (fun f => !strip f)) outHeaders ∧
  ∃ retained, retained.Sublist trailers ∧
    (retainTrailers = true → retained = trailers) ∧
    SameFields listBased (retained.filter (fun f => !strip f)) outTrailers
/-- RFC 9110 section 6.5.1: known framing, routing, authentication, control
and representation fields without a definition permitting trailers. External
metadata cannot redefine these fields to permit late generation or merging. -/
def headerOnly (fname : Bytes) : Bool :=
  ["host", "content-length", "transfer-encoding", "connection", "te", "upgrade", "expect",
    "date", "trailer", "content-type", "authorization", "proxy-authorization"].any
    (fun n => sameName fname (ascii n))
/-- RFC 9110 section 6.5.1: permission comes from the field definition,
not merely from a peer advertising TE: trailers. -/
def SendTrailers (permitted : Bytes → Bool) (fs : List Field) : Prop :=
  ∀ f ∈ fs, headerOnly f.name = false ∧ permitted (lower f.name) = true
/-- RFC 9110 section 6.5.1: merging needs the field's explicitly defined merge
operation. `none` means no permission. The other trailers stay separate. -/
def MergeTrailer (merge : Bytes → Bytes → Bytes → Option Bytes)
    (header trailer : Field) (out : Field) : Prop :=
  headerOnly trailer.name = false ∧
  sameName header.name trailer.name = true ∧ sameName out.name header.name = true ∧
  merge (lower header.name) header.value trailer.value = some out.value

end HttpSemantics
