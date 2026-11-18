module

public import StructuredFields

@[expose] public section

namespace SignatureBase

/-- The form parser treats a literal plus as space before percent-decoding.
    An invalid or incomplete percent escape leaves the percent octet literal. -/
def decodeFormOctets : List UInt8 → List UInt8
  | [] => []
  | 43 :: rest => 32 :: decodeFormOctets rest
  | 37 :: high :: low :: rest =>
    match hex high, hex low with
    | some a, some b => UInt8.ofNat (16 * a + b) :: decodeFormOctets rest
    | _, _ => 37 :: decodeFormOctets (high :: low :: rest)
  | c :: rest => c :: decodeFormOctets rest
where
  hex (c : UInt8) : Option Nat :=
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
    else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 65 + 10)
    else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 97 + 10)
    else none

inductive Utf8State where
  | initial
  | continuation (remaining value lower upper : Nat)

def utf8Lead (byte : Nat) : Option Char × Utf8State :=
  if byte < 128 then (some (Char.ofNat byte), .initial)
  else if 194 ≤ byte ∧ byte ≤ 223 then (none, .continuation 1 (byte - 192) 128 191)
  else if 224 ≤ byte ∧ byte ≤ 239 then
    (none, .continuation 2 (byte - 224) (if byte = 224 then 160 else 128)
      (if byte = 237 then 159 else 191))
  else if 240 ≤ byte ∧ byte ≤ 244 then
    (none, .continuation 3 (byte - 240) (if byte = 240 then 144 else 128)
      (if byte = 244 then 143 else 191))
  else (some '�', .initial)

def decodeUtf8 : List UInt8 → Utf8State → List Char
  | [], .initial => []
  | [], .continuation _ _ _ _ => ['�']
  | byte :: rest, .initial =>
    let (char, next) := utf8Lead byte.toNat
    char.toList ++ decodeUtf8 rest next
  | byte :: rest, .continuation remaining value lower upper =>
    if lower ≤ byte.toNat ∧ byte.toNat ≤ upper then
      let value := value * 64 + (byte.toNat - 128)
      if remaining = 1 then Char.ofNat value :: decodeUtf8 rest .initial
      else decodeUtf8 rest (.continuation (remaining - 1) value 128 191)
    else
      let (char, next) := utf8Lead byte.toNat
      '�' :: (char.toList ++ decodeUtf8 rest next)

/-- WHATWG UTF-8 decode without BOM, with U+FFFD replacement. A continuation
    failure restores the offending byte to the initial state. -/
def decodeFormText (wire : List UInt8) : List Char := decodeUtf8 (decodeFormOctets wire) .initial

def formUnescaped (byte : UInt8) : Bool :=
  let n := byte.toNat
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
    ([42, 45, 46, 95] : List Nat).contains n

def upperHex (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 65 + (n - 10))

/-- RFC 9421 §2.2.8 applies the form percent-encode set to a UTF-8 name or
    value. The referenced 2024 operation defaults to percent-encoding spaces. -/
def encodeFormText (text : List Char) : String :=
  String.ofList ((String.ofList text).toUTF8.toList.flatMap fun byte =>
    if formUnescaped byte then [Char.ofNat byte.toNat]
    else ['%', upperHex (byte.toNat / 16), upperHex (byte.toNat % 16)])

/-- Parse the raw query octets in wire order. Empty chunks are discarded,
    and the first equals sign separates a name from its possibly empty value. -/
def encodedFormPairs (query : List UInt8) : List (String × String) :=
  (formChunks [] query).filterMap fun chunk =>
    if chunk.isEmpty then none
    else
      let name := chunk.takeWhile (· != 61)
      let value := chunk.drop (name.length + 1)
      some (encodeFormText (decodeFormText name), encodeFormText (decodeFormText value))
where
  formChunks (pending : List UInt8) : List UInt8 → List (List UInt8)
    | [] => [pending.reverse]
    | 38 :: rest => pending.reverse :: formChunks [] rest
    | c :: rest => formChunks (c :: pending) rest

end SignatureBase
