module

public import Std
public import StructuredFields.RfcQuotes1
public import StructuredFields.RfcQuotes2
public import StructuredFields.RfcQuotes3

@[expose] public section

/-! RFC 9651. See `../../RFC9651.md` for the requirements and implementation obligations.

The grammar operates on ASCII characters after the conversion required by §4.2.
Decimal values in the data model are expressed in thousandths. Ordered maps
are represented by association lists in first-insertion order. -/

namespace StructuredFields

inductive Bare where
  | integer (value : Int)
  | decimal (thousandths : Int)
  | string (value : List Char)
  | token (value : List Char)
  | bytes (value : List UInt8)
  | boolean (value : Bool)
  | date (seconds : Int)
  | display (value : String)
  deriving Repr, DecidableEq

abbrev Key := List Char
abbrev OrderedMap (α : Type) := List (Key × α)
abbrev Parameters := OrderedMap Bare

structure Item where
  bare : Bare
  parameters : Parameters
  deriving Repr, DecidableEq

inductive Member where
  | item (value : Item)
  | inner (values : List Item) (parameters : Parameters)
  deriving Repr, DecidableEq

inductive Kind where
  | item | list | dictionary
  deriving Repr, DecidableEq

inductive Field where
  | item (value : Item)
  | list (values : List Member)
  | dictionary (values : OrderedMap Member)
  deriving Repr, DecidableEq

def byIndex (entries : OrderedMap α) (i : Nat) : Option (Key × α) := entries[i]?

def byKey : OrderedMap α → Key → Option α
  | [], _ => none
  | (name, value) :: more, key => if name = key then some value else byKey more key

/-- Projection for a Dictionary consumer whose field definition ignores unknown keys. -/
def knownMembers (known : Key → Bool) (entries : OrderedMap α) : OrderedMap α :=
  entries.filter (fun entry => known entry.1)

def put (key : Key) (value : α) : OrderedMap α → OrderedMap α
  | [] => [(key, value)]
  | entry :: more =>
    if entry.1 = key then (key, value) :: more else entry :: put key value more

def digits (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def lower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def alpha (c : Char) : Bool := lower c || ('A' ≤ c && c ≤ 'Z')
def keyStart (c : Char) : Bool := lower c || c == '*'
def keyChar (c : Char) : Bool := keyStart c || digits c || ['_', '-', '.'].contains c
def tokenStart (c : Char) : Bool := alpha c || c == '*'
def tokenChar (c : Char) : Bool := alpha c || digits c || "!#$%&'*+-.^_`|~:/".toList.contains c
def visible (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≤ 126
def sp (c : Char) : Bool := c == ' '
def ows (c : Char) : Bool := sp c || c == '\t'

/- States no RFC rule: the type of a parse step that consumes a prefix of input_string. -/
abbrev Parser (α : Type) := List Char → Option (α × List Char)

/- States no RFC rule: splits off the longest prefix whose characters pass a test. -/
def takeWhile (test : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if test c then
      let (matched, suffix) := takeWhile test rest
      (c :: matched, suffix)
    else ([], c :: rest)

/- States no RFC rule: a first character from one class followed by characters from another; key and token state the classes. -/
def word (start rest : Char → Bool) : Parser (List Char)
  | c :: more => if start c then
      let (body, suffix) := takeWhile rest more
      some (c :: body, suffix)
    else none
  | [] => none

def key : Parser Key := word keyStart keyChar
def token : Parser (List Char) := word tokenStart tokenChar

/- States no RFC rule: the value of a run of decimal digits. -/
def numberValue (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

def signed (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(Int.ofNat magnitude) else Int.ofNat magnitude

def maxInteger : Nat := 999999999999999
def maxDecimal : Nat := 999999999999999

def numberSign : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | input => (false, input)

def numberTail (negative : Bool) (whole : List Char) : Parser Bare
  | '.' :: tail =>
    let (fraction, rest) := takeWhile digits tail
    let length := fraction.length
    let magnitude := 1000 * numberValue whole + 10 ^ (3 - length) * numberValue fraction
    if whole.length ≤ 12 && 1 ≤ length && length ≤ 3 && magnitude ≤ maxDecimal then
      some (.decimal (signed negative magnitude), rest)
    else none
  | suffix =>
    let magnitude := numberValue whole
    if whole.length ≤ 15 && magnitude ≤ maxInteger then
      some (.integer (signed negative magnitude), suffix)
    else none

def number : Parser Bare := fun input =>
  let (negative, core) := numberSign input
  let (whole, suffix) := takeWhile digits core
  if whole.isEmpty then none else numberTail negative whole suffix

def parseString : Parser (List Char)
  | '"' :: rest => some ([], rest)
  | '\\' :: c :: rest => do
    if c != '"' && c != '\\' then none else
      let (body, suffix) ← parseString rest
      some (c :: body, suffix)
  | '\\' :: [] => none
  | c :: rest => do
    if !visible c then none else
      let (body, suffix) ← parseString rest
      some (c :: body, suffix)
  | [] => none

def hex (c : Char) : Option Nat :=
  if digits c then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else none

def parseDisplay : Parser (List UInt8)
  | '"' :: rest => some ([], rest)
  | '%' :: a :: b :: rest => do
    let x ← hex a
    let y ← hex b
    let (body, suffix) ← parseDisplay rest
    some (UInt8.ofNat (16 * x + y) :: body, suffix)
  | '%' :: _ => none
  | c :: rest => do
    if !visible c then none else
      let (body, suffix) ← parseDisplay rest
      some (UInt8.ofNat c.toNat :: body, suffix)
  | [] => none

def sextet (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if lower c then some (26 + c.toNat - 'a'.toNat)
  else if digits c then some (52 + c.toNat - '0'.toNat)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

def byte1 (a b : Nat) : UInt8 := UInt8.ofNat (a * 4 + b / 16)
def byte2 (b c : Nat) : UInt8 := UInt8.ofNat (b % 16 * 16 + c / 4)
def byte3 (c d : Nat) : UInt8 := UInt8.ofNat (c % 4 * 64 + d)

def decode64 : List Char → Option (List UInt8)
  | [] => some []
  | [a, b] | [a, b, '='] | [a, b, '=', '='] => do
    let x ← sextet a
    let y ← sextet b
    some [byte1 x y]
  | [a, b, c] | [a, b, c, '='] => do
    let x ← sextet a
    let y ← sextet b
    let z ← sextet c
    some [byte1 x y, byte2 y z]
  | a :: b :: c :: d :: rest => do
    let x ← sextet a
    let y ← sextet b
    let z ← sextet c
    let w ← sextet d
    let more ← decode64 rest
    some (byte1 x y :: byte2 y z :: byte3 z w :: more)
  | _ => none

def bare : Parser Bare
  | '"' :: rest => do
    let (value, suffix) ← parseString rest
    some (.string value, suffix)
  | '%' :: '"' :: rest => do
    let (value, suffix) ← parseDisplay rest
    let decoded ← String.fromUTF8? ⟨value.toArray⟩
    some (.display decoded, suffix)
  | ':' :: rest => do
    let (encoded, ':' :: suffix) := takeWhile (· != ':') rest | none
    let value ← decode64 encoded
    some (.bytes value, suffix)
  | '?' :: '0' :: rest => some (.boolean false, rest)
  | '?' :: '1' :: rest => some (.boolean true, rest)
  | '@' :: rest => do
    let (.integer value, suffix) ← number rest | none
    some (.date value, suffix)
  | c :: rest =>
    if c == '-' || digits c then number (c :: rest)
    else do
      let (value, suffix) ← token (c :: rest)
      some (.token value, suffix)
  | [] => none

def parameterValue : Parser Bare
  | '=' :: rest => bare rest
  | input => some (.boolean true, input)

def parameters : Nat → Parameters → Parser Parameters
  | 0, _, _ => none
  | fuel + 1, entries, ';' :: rest => do
    let (name, suffix) ← key (rest.dropWhile sp)
    let (value, tail) ← parameterValue suffix
    parameters fuel (put name value entries) tail
  | _ + 1, entries, input => some (entries, input)

def item : Parser Item := fun input => do
  let (value, rest) ← bare input
  let (params, suffix) ← parameters (rest.length + 1) [] rest
  some (⟨value, params⟩, suffix)

def inner : Nat → List Item → Parser (List Item × Parameters)
  | 0, _, _ => none
  | fuel + 1, entries, input =>
    match input.dropWhile sp with
    | ')' :: rest => do
      let (params, suffix) ← parameters (rest.length + 1) [] rest
      some ((entries.reverse, params), suffix)
    | body => do
      let (value, rest) ← item body
      match rest with
      | ' ' :: _ | ')' :: _ => inner fuel (value :: entries) rest
      | _ => none

def member : Parser Member
  | '(' :: rest => do
    let ((values, params), suffix) ← inner (rest.length + 1) [] rest
    some (.inner values params, suffix)
  | input => do
    let (value, suffix) ← item input
    some (.item value, suffix)

def entry : Parser (Key × Member) := fun input => do
  let (name, suffix) ← key input
  match suffix with
  | '=' :: rest => do
    let (value, tail) ← member rest
    some ((name, value), tail)
  | _ => do
    let (params, tail) ← parameters (suffix.length + 1) [] suffix
    some ((name, .item ⟨.boolean true, params⟩), tail)

def commaSeparated (read : Parser α) (insert : σ → α → σ) :
    Nat → σ → List Char → Option σ
  | 0, _, _ => none
  | fuel + 1, entries, input => do
    let (value, suffix) ← read input
    let entries := insert entries value
    match suffix.dropWhile ows with
    | [] => some entries
    | ',' :: rest => commaSeparated read insert fuel entries (rest.dropWhile ows)
    | _ => none

def parse (kind : Kind) (input : List Char) : Option Field := do
  if !(input.all (fun c => c.toNat < 128)) then none else
    let input := input.dropWhile sp
    match kind, input with
    | .item, _ => do
      let (value, suffix) ← item input
      if (suffix.dropWhile sp).isEmpty then some (.item value) else none
    | .list, [] => some (.list [])
    | .dictionary, [] => some (.dictionary [])
    | .list, _ =>
      .list <$> (List.reverse <$> commaSeparated member (fun acc value => value :: acc)
        (input.length + 1) [] input)
    | .dictionary, _ =>
      .dictionary <$> commaSeparated entry (fun acc value => put value.1 value.2 acc)
        (input.length + 1) [] input

def parseBytes (kind : Kind) (input : List UInt8) : Option Field :=
  parse kind (input.map (fun b => Char.ofNat b.toNat))

def Parses (kind : Kind) (input : List UInt8) (value : Field) : Prop :=
  parseBytes kind input = some value

inductive Section where
  | header | trailer
  deriving DecidableEq

structure FieldLine where
  location : Section
  name : List Char
  value : List UInt8

def lowerASCII (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def fieldValues (location : Section) (name : List Char) (lines : List FieldLine) : List (List UInt8) :=
  (lines.filter fun line =>
    line.location == location && line.name.map lowerASCII == name.map lowerASCII).map FieldLine.value

def combine (location : Section) (name : List Char) (lines : List FieldLine) : List UInt8 :=
  List.intercalate [44, 32] (fieldValues location name lines)

inductive Disposition where
  | accepted (value : Field)
  | ignored
  | malformedMessage
  deriving DecidableEq

/-- RFC 9651 §4.2 permits early failure for a multiline field when at least
    one matching line fails on its own. -/
inductive ReceiveFailure (kind : Kind) (location : Section) (name : List Char)
    (lines : List FieldLine) : Prop where
  | combined : parseBytes kind (combine location name lines) = none →
      ReceiveFailure kind location name lines
  | perLine : 2 ≤ (fieldValues location name lines).length →
      (∃ line ∈ fieldValues location name lines, parseBytes kind line = none) →
      ReceiveFailure kind location name lines

inductive Receiving (kind : Kind) (location : Section) (name : List Char)
    (lines : List FieldLine) : Disposition → Prop where
  | accepted : Parses kind (combine location name lines) value →
      Receiving kind location name lines (.accepted value)
  | ignored : ReceiveFailure kind location name lines →
      Receiving kind location name lines .ignored
  | malformed : ReceiveFailure kind location name lines →
      Receiving kind location name lines .malformedMessage

def sign : Int → List Char
  | .ofNat _ => []
  | .negSucc _ => ['-']

/- States no RFC rule: the decimal digits of a natural number. -/
def decimalDigits : Nat → Nat → List Char → List Char
  | 0, _, digits => digits
  | fuel + 1, n, digits =>
    let digits := Char.ofNat (48 + n % 10) :: digits
    if n < 10 then digits else decimalDigits fuel (n / 10) digits

/- States no RFC rule: the decimal digits of a natural number below 10^15. -/
def natDigits (n : Nat) : List Char := decimalDigits 15 n []

def serializeInteger (n : Int) : Option (List Char) :=
  if n.natAbs ≤ maxInteger then some (sign n ++ natDigits n.natAbs) else none

def decimalFraction (magnitude : Nat) : List Char :=
  let fractional := magnitude % 1000
  let digit := fun n => Char.ofNat (48 + n)
  let hundreds := digit (fractional / 100)
  let tens := digit (fractional / 10 % 10)
  let units := digit (fractional % 10)
  if fractional % 100 = 0 then [hundreds]
  else if fractional % 10 = 0 then [hundreds, tens]
  else [hundreds, tens, units]

def serializeDecimal (n : Int) : Option (List Char) :=
  if n.natAbs ≤ maxDecimal then
    some (sign n ++ natDigits (n.natAbs / 1000) ++ ['.'] ++ decimalFraction n.natAbs)
  else none

/-- Convert a signed coefficient with `places` fractional digits to thousandths.
    The halfway case rounds to an even coefficient, before the magnitude check. -/
def roundDecimal (coefficient : Int) (places : Nat) : Int :=
  if places ≤ 3 then coefficient * Int.ofNat (10 ^ (3 - places)) else
    let divisor := 10 ^ (places - 3)
    let quotient := coefficient.natAbs / divisor
    let twiceRemainder := 2 * (coefficient.natAbs % divisor)
    let rounded := if twiceRemainder > divisor ||
        (twiceRemainder == divisor && quotient % 2 == 1) then quotient + 1 else quotient
    signed (coefficient < 0) rounded

def stringEscape (c : Char) : List Char := if c == '"' || c == '\\' then ['\\', c] else [c]

def base64Char (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)
  else if n < 52 then Char.ofNat (97 + (n - 26))
  else if n < 62 then Char.ofNat (48 + (n - 52))
  else if n == 62 then '+' else '/'

def encode64 : List UInt8 → List Char
  | [] => []
  | [a] => [base64Char (a.toNat / 4), base64Char (a.toNat % 4 * 16), '=', '=']
  | [a, b] => [base64Char (a.toNat / 4), base64Char (a.toNat % 4 * 16 + b.toNat / 16),
      base64Char (b.toNat % 16 * 4), '=']
  | a :: b :: c :: rest => base64Char (a.toNat / 4) ::
      base64Char (a.toNat % 4 * 16 + b.toNat / 16) ::
      base64Char (b.toNat % 16 * 4 + c.toNat / 64) :: base64Char (c.toNat % 64) :: encode64 rest

def hexChar (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 97 + (n - 10))

def displayEscape (b : UInt8) : List Char :=
  let c := Char.ofNat b.toNat
  if c == '%' || c == '"' || !visible c then ['%', hexChar (b.toNat / 16), hexChar (b.toNat % 16)]
  else [c]

def serializeBare : Bare → Option (List Char)
  | .integer n => serializeInteger n
  | .decimal n => serializeDecimal n
  | .string value =>
    if value.all visible then some ('"' :: value.flatMap stringEscape ++ ['"']) else none
  | .token (c :: rest) => if tokenStart c && rest.all tokenChar then some (c :: rest) else none
  | .token [] => none
  | .bytes value => some (':' :: encode64 value ++ [':'])
  | .boolean value => some ['?', if value then '1' else '0']
  | .date n => ('@' :: ·) <$> serializeInteger n
  | .display value => some ('%' :: '"' :: value.toUTF8.data.toList.flatMap displayEscape ++ ['"'])

def serializeKey : Key → Option (List Char)
  | [] => none
  | c :: rest => if keyStart c && rest.all keyChar then some (c :: rest) else none

def uniqueKeys (entries : OrderedMap α) : Bool :=
  decide (entries.map Prod.fst).Nodup

def serializeParameter (entry : Key × Bare) : Option (List Char) := do
  let name ← serializeKey entry.1
  match entry.2 with
  | .boolean true => some (';' :: name)
  | value => do
    let value ← serializeBare value
    some (';' :: name ++ '=' :: value)

def serializeParameters (entries : Parameters) : Option (List Char) := do
  if uniqueKeys entries then List.flatten <$> entries.mapM serializeParameter else none

def serializeItem (value : Item) : Option (List Char) := do
  let bare ← serializeBare value.bare
  let params ← serializeParameters value.parameters
  some (bare ++ params)

def serializeMember : Member → Option (List Char)
  | .item value => serializeItem value
  | .inner values parameters => do
    let values ← values.mapM serializeItem
    let params ← serializeParameters parameters
    some ('(' :: List.intercalate [' '] values ++ ')' :: params)

def serializeEntry (entry : Key × Member) : Option (List Char) := do
  let key ← serializeKey entry.1
  match entry.2 with
  | .item ⟨.boolean true, parameters⟩ => do
    let params ← serializeParameters parameters
    some (key ++ params)
  | value => do
    let value ← serializeMember value
    some (key ++ '=' :: value)

def serialize : Field → Option (List Char)
  | .item value => serializeItem value
  | .list values => List.intercalate [',', ' '] <$> values.mapM serializeMember
  | .dictionary entries =>
    if uniqueKeys entries then List.intercalate [',', ' '] <$> entries.mapM serializeEntry else none

def serializeBytes (value : Field) : Option (List UInt8) :=
  (List.map fun c => UInt8.ofNat c.toNat) <$> serialize value

/- States no RFC rule: the type of a parsed field value. -/
def Kind.ofField : Field → Kind
  | .item _ => .item
  | .list _ => .list
  | .dictionary _ => .dictionary

def Serializes (value : Field) (output : List UInt8) : Prop :=
  serializeBytes value = some output

/- States no RFC rule: proof-only relation describing takeWhile. -/
inductive Scan (test : Char → Bool) : List Char → List Char → List Char → Prop where
  | endOfInput : Scan test [] [] []
  | stop : test c = false → Scan test (c :: more) [] (c :: more)
  | next : test c = true → Scan test more matched suffix →
      Scan test (c :: more) (c :: matched) suffix

theorem takeWhile_sound (test : Char → Bool) (input : List Char) :
    Scan test input (takeWhile test input).1 (takeWhile test input).2 := by
  induction input with
  | nil => exact .endOfInput
  | cons c more ih =>
    cases h : test c with
    | false => simpa [takeWhile, h] using Scan.stop (more := more) h
    | true => simpa [takeWhile, h] using Scan.next h ih

theorem takeWhile_complete (proof : Scan test input matched suffix) :
    takeWhile test input = (matched, suffix) := by
  induction proof with
  | endOfInput => rfl
  | stop h => simp [takeWhile, h]
  | next h _ ih => simp [takeWhile, h, ih]

theorem scan_reconstruct (proof : Scan test input matched suffix) : input = matched ++ suffix := by
  induction proof with
  | endOfInput => rfl
  | stop => rfl
  | next _ _ ih => simp [ih]

theorem word_progress (h : word start rest input = some (value, suffix)) :
    suffix.length < input.length := by
  cases input with
  | nil => simp [word] at h
  | cons c more =>
    cases hs : start c with
    | false => simp [word, hs] at h
    | true =>
      have hScan := scan_reconstruct (takeWhile_sound rest more)
      have hm := congrArg List.length hScan
      simp [word, hs] at h
      simp only [← h.2, List.length_cons, List.length_append] at *
      omega

theorem signed_magnitude (negative : Bool) (magnitude : Nat) :
    (signed negative magnitude).natAbs = magnitude := by
  cases negative <;> simp [signed]

theorem integer_parse_bound (h : number input = some (.integer n, suffix)) :
    n.natAbs ≤ maxInteger := by
  unfold number at h
  split at h
  split at h
  split at h
  · contradiction
  unfold numberTail at h
  all_goals split at h <;> dsimp at h <;> split at h <;> simp_all
  all_goals rw [← h.1, signed_magnitude]; exact And.right (by assumption)

theorem decimal_parse_bound (h : number input = some (.decimal n, suffix)) :
    n.natAbs ≤ maxDecimal := by
  unfold number at h
  split at h
  split at h
  split at h
  · contradiction
  unfold numberTail at h
  all_goals split at h <;> dsimp at h <;> split at h <;> simp_all
  all_goals rw [← h.1, signed_magnitude]; exact And.right (by assumption)

theorem parseString_size (h : parseString input = some (value, suffix)) :
    value.length + suffix.length + 1 ≤ input.length := by
  fun_induction parseString input generalizing value suffix <;> simp_all [Option.bind_eq_some_iff]
  case case3 c rest _ ih =>
    obtain ⟨a, parsed, rfl⟩ := h
    have := ih parsed
    simp [List.length_cons]
    omega
  case case6 c rest _ _ _ _ ih =>
    obtain ⟨a, parsed, rfl⟩ := h
    have := ih parsed
    simp [List.length_cons]
    omega

theorem decode64_size (h : decode64 input = some value) : value.length ≤ input.length := by
  fun_induction decode64 input generalizing value <;> simp_all [Option.bind_eq_some_iff]
  case case7 a b c d rest _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, more, parsed, rfl⟩ := h
    have := ih parsed
    simp [List.length_cons]
    omega
  all_goals obtain ⟨_, _, _, _, h⟩ := h
  all_goals try (subst value; simp)
  all_goals try (obtain ⟨_, _, rfl⟩ := h; simp)

theorem put_keys (key : Key) (value : α) (entries : OrderedMap α) :
    (put key value entries).map Prod.fst =
      if key ∈ entries.map Prod.fst then entries.map Prod.fst else entries.map Prod.fst ++ [key] := by
  induction entries with
  | nil => simp [put]
  | cons entry more ih =>
    rcases entry with ⟨name, old⟩
    by_cases h : name = key
    · subst name
      simp [put]
    · have h' : key ≠ name := Ne.symm h
      by_cases hm : key ∈ more.map Prod.fst <;> simp [put, h, h', hm, ih]

theorem put_lookup (key : Key) (value : α) (entries : OrderedMap α) :
    byKey (put key value entries) key = some value := by
  induction entries with
  | nil => simp [put, byKey]
  | cons entry more ih =>
    rcases entry with ⟨name, old⟩
    by_cases h : name = key <;> simp [put, byKey, h, ih]

theorem put_length_le (key : Key) (value : α) (entries : OrderedMap α) :
    (put key value entries).length ≤ entries.length + 1 := by
  have h := congrArg List.length (put_keys key value entries)
  split at h <;> simp_all

/- States no RFC rule: work count of a key comparison. -/
/-- Count one step for each comparison or end check in the key walk. -/
def compareKey : Key → Key → Bool × Nat
  | [], [] => (true, 1)
  | a :: as, b :: bs =>
    if a = b then
      let compared := compareKey as bs
      (compared.1, compared.2 + 1)
    else (false, 1)
  | _, _ => (false, 1)

theorem compareKey_cost (key candidate : Key) :
    (compareKey key candidate).1 = decide (key = candidate) ∧
      (compareKey key candidate).2 ≤ key.length + 1 := by
  induction key generalizing candidate with
  | nil => cases candidate <;> simp [compareKey]
  | cons c rest ih =>
    cases candidate with
    | nil => simp [compareKey]
    | cons d more =>
      by_cases same : c = d
      · subst d
        obtain ⟨agrees, bounded⟩ := ih more
        simpa [compareKey, agrees] using bounded
      · simp [compareKey, same]

/- States no RFC rule: work count of an ordered-map insertion. -/
/-- Count ordered-map insertion using measured key comparisons and one step per
entry visit or append. -/
def putWithWork (key : Key) (value : α) : OrderedMap α → OrderedMap α × Nat
  | [] => ([(key, value)], 1)
  | entry :: more =>
    let compared := compareKey key entry.1
    if compared.1 then ((key, value) :: more, compared.2 + 1)
    else
      let updated := putWithWork key value more
      (entry :: updated.1, compared.2 + 1 + updated.2)

theorem putWithWork_bound (key : Key) (value : α) (entries : OrderedMap α) :
    (putWithWork key value entries).1 = put key value entries ∧
      (putWithWork key value entries).2 ≤ (key.length + 2) * (entries.length + 1) := by
  induction entries with
  | nil => simp [putWithWork, put]
  | cons entry more ih =>
    obtain ⟨compares, compareBound⟩ := compareKey_cost key entry.1
    obtain ⟨refines, workBound⟩ := ih
    by_cases same : key = entry.1
    · have back : entry.1 = key := same.symm
      simp only [same, decide_true] at compares
      have selfCompare : (compareKey key key).1 = true := by simpa only [back] using compares
      have selfBound : (compareKey key key).2 ≤ key.length + 1 := by
        simpa only [back] using compareBound
      simp [putWithWork, selfCompare, put, back]
      rw [Nat.mul_succ]
      omega
    · have back : entry.1 ≠ key := Ne.symm same
      simp only [same, decide_false] at compares
      simp [putWithWork, compares, put, back, refines]
      rw [Nat.mul_succ]
      omega

theorem parameters_count (h : parameters fuel entries input = some (value, suffix)) :
    value.length ≤ entries.length + fuel := by
  induction fuel generalizing entries input with
  | zero => simp [parameters] at h
  | succ fuel ih =>
    unfold parameters at h
    split at h
    · contradiction
    · rename_i nextFuel rest fuelEq
      have eq : fuel = nextFuel := Nat.succ.inj fuelEq
      subst nextFuel
      simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨name, _, _, paramValue, _, _, parsed⟩ := h
      have count := ih parsed
      refine Nat.le_trans count ?_
      apply Nat.le_trans (Nat.add_le_add_right (put_length_le name paramValue _) _)
      omega
    · simp_all

theorem unknown_member_ignored (key : Key) (h : known key = false) (entries : OrderedMap α) :
    byKey (knownMembers known entries) key = none := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨name, value⟩
    by_cases same : name = key
    · subst name
      simpa [knownMembers, h] using ih
    · cases hn : known name <;> simpa [knownMembers, hn, byKey, same] using ih

theorem integer_fitsSigned64 (h : number input = some (.integer n, suffix)) :
    n.natAbs < 2 ^ 63 := by
  have := integer_parse_bound h
  simp only [maxInteger] at this
  omega

theorem decimal_fitsSigned64 (h : number input = some (.decimal n, suffix)) :
    n.natAbs < 2 ^ 63 := by
  have := decimal_parse_bound h
  simp only [maxDecimal] at this
  omega

theorem parseString_roundTrip (value suffix : List Char) (h : value.all visible = true) :
    parseString (value.flatMap stringEscape ++ '"' :: suffix) = some (value, suffix) := by
  induction value with
  | nil => rfl
  | cons c more ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ih h.2
    by_cases hq : c = '"'
    · subst c
      simp [stringEscape, parseString, ih]
    · by_cases hb : c = '\\'
      · subst c
        simp [stringEscape, parseString, ih]
      · simp [stringEscape, hq, hb, parseString, h.1, ih]

theorem ascii_octet_roundTrip (chars : List Char) (h : chars.all (·.toNat < 128) = true) :
    (chars.map (fun c => UInt8.ofNat c.toNat)).map (fun b => Char.ofNat b.toNat) = chars := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, List.map_cons, ih h.2, UInt8.toNat_ofNat_of_lt' (by
      change c.toNat < 256; omega), Char.ofNat_toNat]

theorem stringEscape_ascii (value : List Char) (h : value.all visible = true) :
    (value.flatMap stringEscape).all (·.toNat < 128) = true := by
  induction value with
  | nil => rfl
  | cons c more ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have valid := h.1
    simp only [visible, Bool.and_eq_true, decide_eq_true_eq] at valid
    have bound : c.toNat < 128 := by omega
    simp only [List.flatMap_cons, List.all_append, ih h.2, Bool.and_true, stringEscape]
    split <;> simp [bound]

theorem stringItem_roundTrip (value : List Char) (h : value.all visible = true) :
    let field := Field.item ⟨.string value, []⟩
    (serializeBytes field >>= parseBytes .item) = some field := by
  have ascii : ('"' :: value.flatMap stringEscape ++ ['"']).all (·.toNat < 128) = true := by
    simp [List.all_append, stringEscape_ascii value h]
  simp only [serializeBytes, serialize, serializeItem, serializeBare, h]
  change parseBytes .item (List.map (fun c : Char => UInt8.ofNat c.toNat)
    (('"' :: value.flatMap stringEscape ++ ['"']) ++ [])) = some (.item ⟨.string value, []⟩)
  simp only [List.append_nil, parseBytes, ascii_octet_roundTrip _ ascii, parse, ascii]
  have quoted := parseString_roundTrip value [] h
  simp [List.dropWhile, sp, item, bare, quoted, parameters]

theorem booleanItem_roundTrip (value : Bool) :
    let field := Field.item ⟨.boolean value, []⟩
    (serializeBytes field >>= parseBytes .item) = some field := by
  cases value <;> decide +kernel

theorem sextet_base64Char (n : Nat) (bound : n < 64) : sextet (base64Char n) = some n := by
  have checked : ∀ i : Fin 64, sextet (base64Char i.val) = some i.val := by decide +kernel
  exact checked ⟨n, bound⟩

theorem base64Char_ne_pad (n : Nat) (bound : n < 64) : base64Char n ≠ '=' := by
  intro eq
  have h := sextet_base64Char n bound
  rw [eq] at h
  change none = some n at h
  contradiction

theorem decode64_encode64 (input : List UInt8) : decode64 (encode64 input) = some input := by
  fun_induction encode64 input
  case case1 => rfl
  case case2 a =>
    have aBound : a.toNat < 256 := UInt8.toNat_lt a
    have first := sextet_base64Char (a.toNat / 4) (by omega)
    have second := sextet_base64Char (a.toNat % 4 * 16) (by omega)
    have recovered : byte1 (a.toNat / 4) (a.toNat % 4 * 16) = a := by
      simp only [← UInt8.toNat_inj, byte1, UInt8.toNat_ofNat']
      omega
    simp [decode64, first, second, recovered]
  case case3 a b =>
    have aBound : a.toNat < 256 := UInt8.toNat_lt a
    have bBound : b.toNat < 256 := UInt8.toNat_lt b
    have first := sextet_base64Char (a.toNat / 4) (by omega)
    have second := sextet_base64Char (a.toNat % 4 * 16 + b.toNat / 16) (by omega)
    have third := sextet_base64Char (b.toNat % 16 * 4) (by omega)
    have recovered1 : byte1 (a.toNat / 4) (a.toNat % 4 * 16 + b.toNat / 16) = a := by
      simp only [← UInt8.toNat_inj, byte1, UInt8.toNat_ofNat']
      omega
    have recovered2 : byte2 (a.toNat % 4 * 16 + b.toNat / 16) (b.toNat % 16 * 4) = b := by
      simp only [← UInt8.toNat_inj, byte2, UInt8.toNat_ofNat']
      omega
    have thirdNotPad := base64Char_ne_pad (b.toNat % 16 * 4) (by omega)
    simp (disch := assumption) [decode64, first, second, third, recovered1, recovered2]
  case case4 a b c rest ih =>
    have aBound : a.toNat < 256 := UInt8.toNat_lt a
    have bBound : b.toNat < 256 := UInt8.toNat_lt b
    have cBound : c.toNat < 256 := UInt8.toNat_lt c
    have first := sextet_base64Char (a.toNat / 4) (by omega)
    have second := sextet_base64Char (a.toNat % 4 * 16 + b.toNat / 16) (by omega)
    have third := sextet_base64Char (b.toNat % 16 * 4 + c.toNat / 64) (by omega)
    have last := sextet_base64Char (c.toNat % 64) (by omega)
    have fourthNotPad := base64Char_ne_pad (c.toNat % 64) (by omega)
    have recovered1 : byte1 (a.toNat / 4) (a.toNat % 4 * 16 + b.toNat / 16) = a := by
      simp only [← UInt8.toNat_inj, byte1, UInt8.toNat_ofNat']
      omega
    have recovered2 : byte2 (a.toNat % 4 * 16 + b.toNat / 16) (b.toNat % 16 * 4 + c.toNat / 64) = b := by
      simp only [← UInt8.toNat_inj, byte2, UInt8.toNat_ofNat']
      omega
    have recovered3 : byte3 (b.toNat % 16 * 4 + c.toNat / 64) (c.toNat % 64) = c := by
      simp only [← UInt8.toNat_inj, byte3, UInt8.toNat_ofNat']
      omega
    simp [decode64, first, second, third, last, fourthNotPad, ih, recovered1, recovered2, recovered3]

/- States no RFC rule: proof helper: the characters a byte sequence body can hold. -/
private def binChar (c : Char) : Bool := c.toNat < 128 && c != ':'

private theorem base64Char_binChar (n : Nat) (bound : n < 64) :
    binChar (base64Char n) = true := by
  have checked : ∀ i : Fin 64, binChar (base64Char i.val) = true := by decide +kernel
  exact checked ⟨n, bound⟩

private theorem encode64_binChar (input : List UInt8) : (encode64 input).all binChar = true := by
  fun_induction encode64 input
  case case1 => rfl
  case case2 a =>
    have aBound := UInt8.toNat_lt a
    simp [base64Char_binChar _ (by omega : a.toNat / 4 < 64),
      base64Char_binChar _ (by omega : a.toNat % 4 * 16 < 64), show binChar '=' = true from rfl]
  case case3 a b =>
    have aBound := UInt8.toNat_lt a
    have bBound := UInt8.toNat_lt b
    simp [base64Char_binChar _ (by omega : a.toNat / 4 < 64),
      base64Char_binChar _ (by omega : a.toNat % 4 * 16 + b.toNat / 16 < 64),
      base64Char_binChar _ (by omega : b.toNat % 16 * 4 < 64), show binChar '=' = true from rfl]
  case case4 a b c rest ih =>
    have aBound := UInt8.toNat_lt a
    have bBound := UInt8.toNat_lt b
    have cBound := UInt8.toNat_lt c
    simp [base64Char_binChar _ (by omega : a.toNat / 4 < 64),
      base64Char_binChar _ (by omega : a.toNat % 4 * 16 + b.toNat / 16 < 64),
      base64Char_binChar _ (by omega : b.toNat % 16 * 4 + c.toNat / 64 < 64),
      base64Char_binChar _ (by omega : c.toNat % 64 < 64), ih]

private theorem takeWhile_binary_close (body tail : List Char) (h : body.all binChar = true) :
    takeWhile (· != ':') (body ++ ':' :: tail) = (body, ':' :: tail) := by
  induction body with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, binChar] at h
    simp [takeWhile, h.1.2, ih h.2]

theorem bytes_prefix_roundTrip (value : List UInt8) (wire tail : List Char)
    (encoded : serializeBare (.bytes value) = some wire) :
    bare (wire ++ tail) = some (.bytes value, tail) := by
  simp [serializeBare] at encoded
  subst wire
  have closed := takeWhile_binary_close (encode64 value) tail (encode64_binChar value)
  simp [List.append_assoc, bare.eq_3, closed, decode64_encode64]

theorem encode64_ascii (value : List UInt8) : (encode64 value).all (·.toNat < 128) = true := by
  have valid := encode64_binChar value
  rw [List.all_eq_true] at valid ⊢
  intro c member
  have hc := valid c member
  simp only [binChar, Bool.and_eq_true] at hc
  exact hc.1

theorem bytesItem_roundTrip (value : List UInt8) :
    let field := Field.item ⟨.bytes value, []⟩
    (serializeBytes field >>= parseBytes .item) = some field := by
  have valid := encode64_binChar value
  have ascii : (':' :: encode64 value ++ [':']).all (·.toNat < 128) = true := by
    simp [List.all_append, encode64_ascii]
  simp only [serializeBytes, serialize, serializeItem, serializeBare]
  change parseBytes .item (List.map (fun c : Char => UInt8.ofNat c.toNat)
    ((':' :: encode64 value ++ [':']) ++ [])) = some (.item ⟨.bytes value, []⟩)
  simp only [List.append_nil, parseBytes, ascii_octet_roundTrip _ ascii, parse, ascii]
  simp [List.dropWhile, sp, item, bare, takeWhile_binary_close _ [] valid,
    decode64_encode64, parameters]

theorem invalid_field_never_partially_accepted
    (h : parseBytes kind (combine location name lines) = none)
    (r : Receiving kind location name lines result) :
    result = .ignored ∨ result = .malformedMessage := by
  cases r with
  | accepted parsed => simp [Parses, h] at parsed
  | ignored => exact Or.inl rfl
  | malformed => exact Or.inr rfl

/-- The observable behavior of a codec providing the unrestricted RFC interface. -/
structure Conforms (read : Kind → List UInt8 → Option Field)
    (write : Field → Option (List UInt8)) : Prop where
  parseComplete : ∀ kind input result, Parses kind input result → read kind input = some result
  parseSound : ∀ kind input result, read kind input = some result → Parses kind input result
  serializeComplete : ∀ value output, Serializes value output → write value = some output
  serializeSound : ∀ value output, write value = some output → Serializes value output

end StructuredFields
