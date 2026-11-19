module

import all JoseNumericDate

open Aeneas Aeneas.Std

namespace JoseCodec

private def negativeFraction : Slice U8 :=
  Slice.from [45#u8, 49#u8, 48#u8, 46#u8, 48#u8, 50#u8, 48#u8, 101#u8, 45#u8, 48#u8, 51#u8]
    (by simp; scalar_tac)

private def missingExponent : Slice U8 := Slice.from [49#u8, 101#u8, 43#u8] (by simp; scalar_tac)

private def missingFraction : Slice U8 := Slice.from [49#u8, 46#u8] (by simp; scalar_tac)

/-- The full spelling `-10.020e-03` represents the exact fraction. -/
theorem numeric_date_fraction_and_signed_exponent :
    dateAt negativeFraction 0 = some (11, (-501 : Rat) / 50000) := by decide +kernel

/-- Both an exponent sign and a decimal point need a following digit. -/
theorem numeric_date_refuses_incomplete_suffixes :
    dateAt missingExponent 0 = none ∧ dateAt missingFraction 0 = none := by decide +kernel

end JoseCodec
