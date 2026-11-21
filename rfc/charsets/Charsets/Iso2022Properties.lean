import Charsets.Iso2022

/-!
# ISO/IEC 2022 strings: every value with a DER coding is DER contents

`Iso2022.Der` (X.690 8.23.5, 11.4, 7.4) asks three things of contents `c`
and characters `es`: `c` reads as `es`, `es` meet the combination rules,
and `c` is `derCoding` of `es`. `der_of_derCoding` shows the first follows
from the third over any sound register, so the rules can be met by every
value that has a coding: the encoder's output is accepted with its value.
The other wire-format facts are in `Charsets.Iso2022`: the reading of a
coding gives back the value (`read_derCoding`), one coding codes one value
and one value has one coding (`Der.value_unique`, `Der.coding_unique`),
and the checks `isBer` and `isDer` accept exactly `IsBer` and `IsDer`
(`isBer_iff`, `isDer_iff`).
-/

namespace Charsets.Iso2022

/-- X.690 8.23.5 and 11.4: the DER coding of a value whose characters the
type holds and that meets the combination rules is DER contents of that
value, over any sound register. -/
theorem der_of_derCoding {reg : Register} {T : StringType} {es : List Elem} {c : List Nat}
    (h : reg.Sound) (hok : ∀ x ∈ es, T.elemOk reg x = true) (hcomb : combining es = true)
    (hc : derCoding reg T T.initial es = some c) : Der reg T c es :=
  ⟨read_derCoding (area := .gl) h es T.initial c hok hc (c.length + 1) (Nat.lt_succ_self _),
    hcomb, hc⟩

/-- A TeletexString value that does real work: an acute accent from entry
103, designated as G0, combined with `e` from entry 102, designated back.
Its DER coding is computed and accepted, and the string is not empty. -/
theorem der_teletex_accent :
    let c := [0x1B, 0x28, 0x76, 0x42, 0x1B, 0x28, 0x75, 0x65]
    ∃ es : List Elem, es ≠ [] ∧ Der held teletex c es ∧
      derCoding held teletex teletex.initial es = some c := by
  refine ⟨[Elem.graphic 103 [0x42], Elem.graphic 102 [0x65]], by simp, ?_, ?_⟩ <;> decide +kernel

end Charsets.Iso2022
