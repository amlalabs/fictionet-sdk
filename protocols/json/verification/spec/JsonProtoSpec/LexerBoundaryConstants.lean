module

public import FictionetProtoJson.Groups.lex_BINARY64_MIN_DIGITS
public import FictionetProtoJson.Groups.lex_BINARY64_MAX_DIGITS

@[expose] public section

open Aeneas Aeneas.Std
open fictionet_proto_json

namespace JsonProtoSpec

/-- Interpret the translated boundary array as decimal octets. -/
def decimalDigits (bytes : List U8) : Nat :=
  bytes.foldl (fun value digit => 10 * value + (digit.val - 48)) 0

/-- The translated lower boundary uses the decimal coefficient of
the smallest positive binary64 subnormal, with scale −1074. -/
theorem lexerBinary64MinDigits :
    decimalDigits lex.BINARY64_MIN_DIGITS.val = 5 ^ 1074 := by
  unfold lex.BINARY64_MIN_DIGITS
  decide +kernel

/-- The translated upper boundary is the integer value of the largest
finite binary64 number. -/
theorem lexerBinary64MaxDigits :
    decimalDigits lex.BINARY64_MAX_DIGITS.val = (2 ^ 53 - 1) * 2 ^ 971 := by
  unfold lex.BINARY64_MAX_DIGITS
  decide +kernel

end JsonProtoSpec
