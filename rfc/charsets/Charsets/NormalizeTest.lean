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

/-! Each group of the test is checked in its own theorem, so each runs
through `nfkc` in the kernel on its own. -/

theorem nfkc_conforms_0 : Data.normalizationTests0.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_1 : Data.normalizationTests1.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_2 : Data.normalizationTests2.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_3 : Data.normalizationTests3.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_4 : Data.normalizationTests4.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_5 : Data.normalizationTests5.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_6 : Data.normalizationTests6.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_7 : Data.normalizationTests7.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_8 : Data.normalizationTests8.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_9 : Data.normalizationTests9.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_10 : Data.normalizationTests10.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_11 : Data.normalizationTests11.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_12 : Data.normalizationTests12.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_13 : Data.normalizationTests13.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_14 : Data.normalizationTests14.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_15 : Data.normalizationTests15.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_16 : Data.normalizationTests16.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_17 : Data.normalizationTests17.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_18 : Data.normalizationTests18.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_19 : Data.normalizationTests19.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_20 : Data.normalizationTests20.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_21 : Data.normalizationTests21.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_22 : Data.normalizationTests22.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_23 : Data.normalizationTests23.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_24 : Data.normalizationTests24.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_25 : Data.normalizationTests25.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_26 : Data.normalizationTests26.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_27 : Data.normalizationTests27.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_28 : Data.normalizationTests28.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_29 : Data.normalizationTests29.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_30 : Data.normalizationTests30.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_31 : Data.normalizationTests31.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_32 : Data.normalizationTests32.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_33 : Data.normalizationTests33.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_34 : Data.normalizationTests34.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_35 : Data.normalizationTests35.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_36 : Data.normalizationTests36.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_37 : Data.normalizationTests37.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_38 : Data.normalizationTests38.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_39 : Data.normalizationTests39.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_40 : Data.normalizationTests40.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_41 : Data.normalizationTests41.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_42 : Data.normalizationTests42.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_43 : Data.normalizationTests43.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_44 : Data.normalizationTests44.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_45 : Data.normalizationTests45.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_46 : Data.normalizationTests46.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_47 : Data.normalizationTests47.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_48 : Data.normalizationTests48.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_49 : Data.normalizationTests49.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_50 : Data.normalizationTests50.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_51 : Data.normalizationTests51.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_52 : Data.normalizationTests52.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_53 : Data.normalizationTests53.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_54 : Data.normalizationTests54.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_55 : Data.normalizationTests55.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_56 : Data.normalizationTests56.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_57 : Data.normalizationTests57.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_58 : Data.normalizationTests58.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_59 : Data.normalizationTests59.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_60 : Data.normalizationTests60.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_61 : Data.normalizationTests61.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_62 : Data.normalizationTests62.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_63 : Data.normalizationTests63.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_64 : Data.normalizationTests64.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_65 : Data.normalizationTests65.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_66 : Data.normalizationTests66.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_67 : Data.normalizationTests67.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_68 : Data.normalizationTests68.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_69 : Data.normalizationTests69.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_70 : Data.normalizationTests70.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_71 : Data.normalizationTests71.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_72 : Data.normalizationTests72.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_73 : Data.normalizationTests73.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_74 : Data.normalizationTests74.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_75 : Data.normalizationTests75.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_76 : Data.normalizationTests76.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_77 : Data.normalizationTests77.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_78 : Data.normalizationTests78.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_79 : Data.normalizationTests79.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_80 : Data.normalizationTests80.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_81 : Data.normalizationTests81.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_82 : Data.normalizationTests82.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_83 : Data.normalizationTests83.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_84 : Data.normalizationTests84.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_85 : Data.normalizationTests85.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_86 : Data.normalizationTests86.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_87 : Data.normalizationTests87.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_88 : Data.normalizationTests88.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_89 : Data.normalizationTests89.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_90 : Data.normalizationTests90.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_91 : Data.normalizationTests91.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_92 : Data.normalizationTests92.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_93 : Data.normalizationTests93.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_94 : Data.normalizationTests94.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_95 : Data.normalizationTests95.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_96 : Data.normalizationTests96.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_97 : Data.normalizationTests97.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_98 : Data.normalizationTests98.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_99 : Data.normalizationTests99.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_100 : Data.normalizationTests100.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_101 : Data.normalizationTests101.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_102 : Data.normalizationTests102.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_103 : Data.normalizationTests103.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_104 : Data.normalizationTests104.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_105 : Data.normalizationTests105.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_106 : Data.normalizationTests106.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_107 : Data.normalizationTests107.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_108 : Data.normalizationTests108.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_109 : Data.normalizationTests109.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_110 : Data.normalizationTests110.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_111 : Data.normalizationTests111.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_112 : Data.normalizationTests112.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_113 : Data.normalizationTests113.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_114 : Data.normalizationTests114.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_115 : Data.normalizationTests115.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_116 : Data.normalizationTests116.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_117 : Data.normalizationTests117.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_118 : Data.normalizationTests118.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_119 : Data.normalizationTests119.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_120 : Data.normalizationTests120.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_121 : Data.normalizationTests121.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_122 : Data.normalizationTests122.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_123 : Data.normalizationTests123.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_124 : Data.normalizationTests124.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_125 : Data.normalizationTests125.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_126 : Data.normalizationTests126.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_127 : Data.normalizationTests127.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_128 : Data.normalizationTests128.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_129 : Data.normalizationTests129.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_130 : Data.normalizationTests130.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_131 : Data.normalizationTests131.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

theorem nfkc_conforms_132 : Data.normalizationTests132.all conforms = true := by
  first | exact conforms_of_hangul (by decide +kernel) | decide +kernel

/-- `nfkc` gives the Normalization Form KC of every line of the test. -/
theorem nfkc_conforms (group : List (List Nat × List Nat))
    (h : group ∈ Data.normalizationTests) : group.all conforms = true := by
  unfold Data.normalizationTests at h
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_0
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_1
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_2
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_3
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_4
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_5
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_6
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_7
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_8
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_9
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_10
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_11
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_12
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_13
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_14
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_15
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_16
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_17
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_18
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_19
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_20
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_21
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_22
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_23
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_24
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_25
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_26
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_27
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_28
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_29
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_30
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_31
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_32
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_33
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_34
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_35
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_36
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_37
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_38
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_39
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_40
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_41
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_42
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_43
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_44
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_45
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_46
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_47
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_48
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_49
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_50
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_51
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_52
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_53
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_54
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_55
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_56
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_57
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_58
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_59
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_60
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_61
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_62
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_63
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_64
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_65
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_66
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_67
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_68
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_69
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_70
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_71
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_72
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_73
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_74
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_75
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_76
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_77
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_78
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_79
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_80
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_81
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_82
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_83
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_84
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_85
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_86
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_87
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_88
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_89
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_90
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_91
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_92
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_93
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_94
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_95
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_96
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_97
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_98
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_99
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_100
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_101
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_102
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_103
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_104
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_105
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_106
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_107
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_108
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_109
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_110
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_111
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_112
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_113
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_114
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_115
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_116
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_117
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_118
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_119
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_120
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_121
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_122
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_123
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_124
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_125
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_126
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_127
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_128
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_129
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_130
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_131
  obtain rfl | h := List.mem_cons.1 h
  · exact nfkc_conforms_132
  cases h

end Charsets
