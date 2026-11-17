import Http1Reference.Framing
import Http1Reference.Te
import Http1Reference.Expect
import Http1Reference.Date
import Http1Reference.FieldValue

/-!
# Deciding what a sender may generate (RFC 9110 2.2, 5.3, 5.6, 7.6.1, 7.8)

The spec's sender rules (`RequestSendOk`, `ResponseSendOk`) are propositions over
a message's fields. The encoder refuses exactly what breaks them, so each rule
that looks at the fields is decided here by a function.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- The line a sender writes for a field: name, colon, one SP, value. -/
def fieldLineOf (f : Field) : Bytes := f.name ++ [bColon, bSP] ++ f.value

def fieldLinesOf (fs : List Field) : List Bytes := fs.map fieldLineOf

/-- A field a sender can write a line for (RFC 9112 5). -/
def sendFieldB (f : Field) : Bool := tokenB f.name && fieldValueB f.value

/-- Some lines are a sender's lines for these fields exactly when each field
passes the check, and then the lines of `fieldLinesOf` are such lines. -/
theorem sendFields_iff (fs : List Field) :
    (∃ lines, SendFields lines fs) ↔ fs.all sendFieldB = true := by
  sorry

theorem sendFields_canonical (fs : List Field) (h : fs.all sendFieldB = true) :
    SendFields (fieldLinesOf fs) fs := by
  sorry

/-- One field's value matches the grammar of the field, for the fields the spec
knows; and the field is not named Close (RFC 9110 2.2; RFC 9112 9.6). -/
def knownFieldB (f : Field) : Bool :=
  (!ciEq f.name (str "Host") || hostValueB f.value) &&
  (!ciEq f.name (str "Content-Type") || mediaTypeB f.value) &&
  (!ciEq f.name (str "Content-Length") || contentLengthValueB f.value) &&
  (!ciEq f.name (str "Transfer-Encoding") || (parseSenderTransferEncoding f.value).isSome) &&
  (!ciEq f.name (str "Connection") || senderTokenListB f.value) &&
  (!ciEq f.name (str "TE") || (parseSenderTE f.value).isSome) &&
  (!ciEq f.name (str "Upgrade") || senderUpgradeB f.value) &&
  (!ciEq f.name (str "Trailer") || senderTokenListB f.value) &&
  (!ciEq f.name (str "Date") || (parseImfFixdate f.value).isSome) &&
  (!ciEq f.name (str "Expect") || senderExpectB f.value) &&
  !ciEq f.name (str "Close")

theorem knownFields_iff (fs : List Field) :
    fs.all knownFieldB = true ↔ KnownFieldsGrammar fs := by
  sorry

/-- RFC 9110 5.3: no field name on several lines unless the field is list-based
or is Set-Cookie. -/
def noForbiddenRepeatsB (listBased : Bytes → Bool) (fs : List Field) : Bool :=
  fs.all (fun f => decide (countOf fs f.name < 2) || listBased f.name ||
    ciEq f.name (str "Set-Cookie"))

theorem noForbiddenRepeatsB_iff (listBased : Bytes → Bool) (fs : List Field) :
    noForbiddenRepeatsB listBased fs = true ↔ NoForbiddenRepeats listBased fs := by
  sorry

/-- RFC 9110 7.6.1: connection-specific fields are named in Connection, and no
end-to-end field is. -/
def connectionOptionsOkB (connSpecific endToEnd : Bytes → Bool) (fs trailers : List Field) :
    Bool :=
  (fs ++ trailers).all (fun f => !connectionSpecificKnown connSpecific f.name ||
    ciEq f.name (str "Connection") || hasConnOptB fs f.name) &&
  match combinedValue fs (str "Connection") with
  | some v =>
    (match parseConnection v with
     | some opts => opts.all (fun o => !endToEndKnown endToEnd o)
     | none => true)
  | none => true

theorem connectionOptionsOkB_iff (connSpecific endToEnd : Bytes → Bool)
    (fs trailers : List Field) :
    connectionOptionsOkB connSpecific endToEnd fs trailers = true ↔
      ConnectionOptionsOk connSpecific endToEnd fs trailers := by
  sorry

/-- RFC 9112 7.4: no "chunked" in TE, and TE goes with the "TE" connection
option. -/
def teFieldOkB (fs : List Field) : Bool :=
  match combinedValue fs (str "TE") with
  | some tv =>
    (match parseTE tv with
     | some ms =>
       ms.all (fun m => match m with
         | .coding tc _ => !isChunked tc
         | .trailers => true) && hasConnOptB fs (str "TE")
     | none => true)
  | none => true

theorem teFieldOkB_iff (fs : List Field) :
    teFieldOkB fs = true ↔
      ∀ tv ms, combinedValue fs (str "TE") = some tv → TEValue tv ms →
        (∀ tc w, TEMember.coding tc w ∈ ms → isChunked tc = false) ∧
        hasConnectionOption fs (str "TE") := by
  sorry

/-- RFC 9112 7.4: the coding is acceptable to the client that sent these request
fields. -/
def acceptableCodingB (reqFields : List Field) (tc : TransferCoding) : Bool :=
  isChunked tc ||
    match combinedValue reqFields (str "TE") with
    | some tv =>
      (match parseTE tv with
       | some ms =>
         let ws := ms.filterMap (fun m => match m with
           | .coding tc' w => if ciEq tc'.name tc.name then some w else none
           | .trailers => none)
         !ws.isEmpty && ws.all (fun w => w != some 0)
       | none => false)
    | none => false

theorem acceptableCodingB_iff (reqFields : List Field) (tc : TransferCoding) :
    acceptableCodingB reqFields tc = true ↔ acceptableCoding reqFields tc := by
  sorry

/-- Every pair, earlier before later, is related. -/
def pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (r a) && pairwiseB r l

theorem pairwiseB_iff {α : Type} (r : α → α → Bool) (l : List α) :
    pairwiseB r l = true ↔ l.Pairwise (fun a b => r a b = true) := by
  sorry

/-- reason-phrase, or absent (RFC 9112 4). -/
def reasonB (s : Bytes) : Bool := s.all (fun x => isWsp x || isVchar x || isObsText x)

theorem reasonB_iff (s : Bytes) : reasonB s = true ↔ (s = [] ∨ reasonPhrase s) := by
  sorry

/-- The method fits the target's form (RFC 9112 3.2.3, 3.2.4; RFC 9110 9.3.6). -/
def fitsMethodB (m : Bytes) : Target → Bool
  | .authority _ _ => m == str "CONNECT"
  | .asterisk => m == str "OPTIONS"
  | _ => m != str "CONNECT"

theorem fitsMethodB_iff (m : Bytes) (t : Target) : fitsMethodB m t = true ↔ t.fitsMethod m := by
  sorry

/-- request-line validity (RFC 9112 3). -/
def requestLineValidB (rl : RequestLine) : Bool :=
  tokenB rl.method && targetValidB rl.target && decide (rl.version.major ≤ 9) &&
    decide (rl.version.minor ≤ 9) && fitsMethodB rl.method rl.target

theorem requestLineValidB_iff (rl : RequestLine) : requestLineValidB rl = true ↔ rl.Valid := by
  sorry

/-- A sender's Transfer-Encoding codings are also what a recipient reads. -/
theorem senderTransferEncoding_recv {tv : Bytes} {tcs : List TransferCoding}
    (h : SenderTransferEncoding tv tcs) : TransferEncodingValue tv tcs := by
  sorry

end Http1Spec.Ref
