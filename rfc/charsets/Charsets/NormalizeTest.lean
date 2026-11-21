import Charsets.Hangul
import Charsets.Data.NormalizationTest

/-!
# `nfkc` against the Unicode 3.2.0 conformance test

`NormalizationTest-3.2.0.txt` is the Unicode Consortium's test for
implementations of UAX #15. Each line gives a source string (column c1) and
its normal forms; column c4 is Normalization Form KC, and the file requires
`c4 == NFKC(c1) == NFKC(c4)`. Part 0 holds chosen cases, Part 1 every
character with a decomposition and every Hangul syllable, Part 2 the
canonical ordering cases.

`nfkc_conforms` covers every line. The lines for single Hangul syllables
follow from `nfkc_hangul`; every other line is run through `nfkc` in the
kernel, one group of 128 lines at a time.
-/

namespace Charsets

/- RFC text (verbatim):
UAX #15 rev. 22 Annex 9:
    Annex 9: Conformance Testing (Normative)

    Implementations must be thoroughly tested for conformance to the
    normalization specification. In Unicode
    3.0.1, the Normalization Conformance Test [Test] file
    was added for use in testing conformance. This file consists of a series of
    fields. When normalization forms are applied to the different fields, the
    results shall be as specified in the header of that file.
-/
/-- A line holds: the source normalizes to column c4, and c4 to itself. -/
def conforms (line : List Nat × List Nat) : Bool :=
  nfkc line.1 == line.2 && nfkc line.2 == line.2

/- States no RFC rule: test filter: selects the test lines for single Hangul syllables. -/
/-- A line for one Hangul syllable, which is its own normal form. -/
def isHangulLine (line : List Nat × List Nat) : Bool :=
  match line with
  | ([s], [t]) => s == t && isHangulSyllable s
  | _ => false

theorem conforms_of_hangul {group : List (List Nat × List Nat)}
    (h : group.all isHangulLine = true) : group.all conforms = true := by
  rw [List.all_eq_true] at h ⊢
  intro line hl
  have hline := h line hl
  unfold isHangulLine at hline
  split at hline
  · next s t =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hline
    obtain ⟨rfl, hs⟩ := hline
    simp [conforms, nfkc_hangul hs]
  · cases hline

-- The proof checks 133 groups one after another.
set_option maxHeartbeats 0 in
/-- `nfkc` gives the Normalization Form KC of every line of the test. -/
theorem nfkc_conforms (group : List (List Nat × List Nat))
    (h : group ∈ Data.normalizationTests) : group.all conforms = true := by
  unfold Data.normalizationTests at h
  repeat
    obtain rfl | h := List.mem_cons.1 h
    · first
      | exact conforms_of_hangul (by decide +kernel)
      | decide +kernel
  cases h

end Charsets
