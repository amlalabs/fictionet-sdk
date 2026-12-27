module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProtoSpec.Grammar

public section

namespace JsonProtoSpec

private def hexDigit (digit : Nat) : Char :=
  if digit < 10 then Char.ofNat ('0'.toNat + digit) else Char.ofNat ('a'.toNat + digit - 10)

private def escapeScalar (scalar : Char) : List Char :=
  match scalar.toNat with
  | 8 => ['\\', 'b']
  | 9 => ['\\', 't']
  | 10 => ['\\', 'n']
  | 12 => ['\\', 'f']
  | 13 => ['\\', 'r']
  | 34 => ['\\', '"']
  | 92 => ['\\', '\\']
  | code =>
    if code < 32 then ['\\', 'u', '0', '0', hexDigit (code / 16), hexDigit (code % 16)]
    else [scalar]

/-- Render Unicode scalars without normalization or Unicode escapes for
printable characters. The profile checks allowed scalars before rendering. -/
def renderString (scalars : List Char) : List Char :=
  '"' :: scalars.flatMap escapeScalar ++ ['"']

private def renderExponent (exponent : Int) : List Char :=
  match exponent with
  | .ofNat 0 => []
  | .ofNat n => 'e' :: Nat.toDigits 10 n
  | .negSucc n => 'e' :: '-' :: Nat.toDigits 10 (n + 1)

/-- Render an exact decimal whose nonzero coefficient has no trailing zeros. -/
def renderDecimal : Decimal → List Char
  | .zero => ['0']
  | .nonzero negative coefficient scale =>
    let sign := if negative then ['-'] else []
    match Nat.toDigits 10 coefficient with
    | [] => []
    | digit :: fraction =>
      let mantissa := digit :: (if fraction.isEmpty then [] else '.' :: fraction)
      sign ++ mantissa ++ renderExponent (scale + fraction.length)

private def nameLe : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: left, b :: right =>
    if a = b then nameLe left right else a.toNat < b.toNat

private def insertMember (entry : List Char × List Char) :
    List (List Char × List Char) → List (List Char × List Char)
  | [] => [entry]
  | first :: rest =>
    if nameLe entry.1 first.1 then entry :: first :: rest
    else first :: insertMember entry rest

mutual

/-- Render a profile value. An object is sorted at each level. List order in
arrays is preserved. Values obtained from the grammar already satisfy the
profile's scalar, decimal and uniqueness conditions. -/
def renderValue : Value → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .boolean true => ['t', 'r', 'u', 'e']
  | .boolean false => ['f', 'a', 'l', 's', 'e']
  | .number decimal => renderDecimal decimal
  | .string scalars => renderString scalars
  | .array items => '[' :: List.intercalate [','] (renderItems items) ++ [']']
  | .object members =>
    '{' :: List.intercalate [','] ((renderMembers members).map fun (name, value) =>
      renderString name ++ ':' :: value) ++ ['}']
termination_by value => sizeOf value

private def renderItems : List Value → List (List Char)
  | [] => []
  | value :: tail => renderValue value :: renderItems tail
termination_by items => sizeOf items

private def renderMembers : List (List Char × Value) → List (List Char × List Char)
  | [] => []
  | (name, value) :: tail => insertMember (name, renderValue value) (renderMembers tail)
termination_by members => sizeOf members

end

def renderBytes (value : Value) : ByteArray :=
  (String.ofList (renderValue value)).toByteArray

end JsonProtoSpec
