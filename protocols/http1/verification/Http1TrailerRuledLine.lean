import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeUri
import Http1BridgeFieldLine
import Http1Reference.ChunkedFacts3

/-! # Where a trailer line is ruled out

`decoder::line_ruled_out` says how many octets of a trailer section had been
read when a line was first ruled out as a field line or a continuation. The
reference judges an unfinished line with `trailerTailOk`; a line passes it
while some further octets can still make it a line of the section. Fewer
octets of a line that passes still pass (`tailOk_prefix`), so the octets that
pass are those before one position: `line_ruled_out_spec` proves the function
returns that position. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts

namespace Http1Bridge.TrailerRuled

set_option autoImplicit false

/-! ## The reference on the prefixes of a line -/

section Ref

variable {prev : Bool}

/-- The octets that pass are those before `d`: the last octets before it pass
and the first `d` octets do not. -/
theorem thresh {M : Bytes} {d : Nat} (hd : 0 < d)
    (hgood : trailerTailOk prev (M.take (d - 1)) = true)
    (hbad : d ≤ M.length → trailerTailOk prev (M.take d) = false) :
    ∀ i, i ≤ M.length → trailerTailOk prev (M.take i) = decide (i < d) := by
  intro i hi
  by_cases hid : i < d
  · rw [decide_eq_true hid]
    have he : M.take (d - 1) = M.take i ++ (M.take (d - 1)).drop i := by
      have h1 : (M.take (d - 1)).take i = M.take i := by
        rw [List.take_take]
        congr 1
        omega
      rw [← h1, List.take_append_drop]
    rw [he] at hgood
    exact tailOk_prefix hgood
  · rw [decide_eq_false hid]
    cases h : trailerTailOk prev (M.take i) with
    | false => rfl
    | true =>
      have he : M.take i = M.take d ++ (M.take i).drop d := by
        have h1 : (M.take i).take d = M.take d := by
          rw [List.take_take]
          congr 1
          omega
        rw [← h1, List.take_append_drop]
      rw [he] at h
      have h2 := tailOk_prefix h
      rw [hbad (by omega)] at h2
      cases h2

/-- An unfinished line that passes has no CR before its last octet. -/
theorem tailOk_crFree {q : Bytes} (h : trailerTailOk prev q = true) : bCR ∉ q.dropLast := by
  by_cases hl : q.getLast? = some bCR
  · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    rw [tailOk_cr, Bool.or_eq_true] at h
    rw [List.dropLast_concat]
    rcases h with h | h
    · rw [List.isEmpty_iff] at h
      simp [h]
    · exact (lineOk_clean h).1
  · intro hm
    have hm' : bCR ∈ q := List.mem_of_mem_dropLast hm
    have hnc : (q.getLast? == some bCR) = false := by simpa using hl
    simp only [trailerTailOk, hnc, Bool.false_eq_true, ite_false] at h
    split at h
    · rw [Bool.and_eq_true] at h
      exact (valueOctet_cls bCR (List.all_eq_true.mp h.2 _ hm')).1 rfl
    · rcases (fieldHeadPrefixOk_iff _).mp h with ht | hf
      · exact absurd (List.all_eq_true.mp ht _ hm') (by decide)
      · exact (fieldHeadOk_clean hf).1 hm'

/-- A CR followed by any octet rules a line out. -/
theorem cr2_bad {M : Bytes} {b : Nat} (hb : M[b]? = some bCR) (hl : b + 2 ≤ M.length) :
    trailerTailOk prev (M.take (b + 2)) = false := by
  cases h : trailerTailOk prev (M.take (b + 2)) with
  | false => rfl
  | true =>
    have hc := tailOk_crFree h
    rw [List.dropLast_take (by omega), show b + 2 - 1 = b + 1 from rfl] at hc
    apply absurd _ hc
    have hb' : b < M.length := by omega
    rw [List.getElem?_eq_getElem hb', Option.some.injEq] at hb
    rw [← hb]
    exact List.mem_iff_getElem.mpr ⟨b, by simp; omega, by simp⟩

theorem line_ne_nil {l : Bytes} (h : trailerLineOk prev l = true) : l ≠ [] := by
  rintro rfl
  simp [trailerLineOk, startsWs, fieldHeadOk] at h

/-- A line that passes passes as an unfinished line. -/
theorem tailOk_line {l : Bytes} (h : trailerLineOk prev l = true) : trailerTailOk prev l = true :=
  tailOk_of_line (x := []) (by simpa using h)

/-- A line that passes followed by the CR of its CRLF passes. -/
theorem tailOk_line_cr {l : Bytes} (h : trailerLineOk prev l = true) :
    trailerTailOk prev (l ++ [bCR]) = true := by
  rw [tailOk_cr, h, Bool.or_true]

/-- A first line of a field with a name and a colon, read with `takeWhile`. -/
theorem fieldHeadOk_split {n w : Bytes} {z : Http1Spec.Byte} (hn : n.all isTchar = true)
    (hz : isTchar z = false) :
    fieldHeadOk (n ++ z :: w) = (!n.isEmpty && z == bColon && w.all isValueOctet) := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append isTchar (z :: w)
    (by intro x t e; cases e; exact hz) n hn
  unfold fieldHeadOk
  rw [h1, h2, Bool.and_assoc]

theorem fieldHeadPrefixOk_split {n w : Bytes} {z : Http1Spec.Byte} (hn : n.all isTchar = true)
    (hz : isTchar z = false) :
    fieldHeadPrefixOk (n ++ z :: w) = (!n.isEmpty && z == bColon && w.all isValueOctet) := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append isTchar (z :: w)
    (by intro x t e; cases e; exact hz) n hn
  unfold fieldHeadPrefixOk
  rw [h1, h2]

theorem fieldHeadOk_name {n : Bytes} (hn : n.all isTchar = true) : fieldHeadOk n = false := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append isTchar ([] : Bytes)
    (by intro x t e; cases e) n hn
  rw [List.append_nil] at h1 h2
  unfold fieldHeadOk
  rw [h2]
  simp

theorem startsWs_append {l : Bytes} (h : l ≠ []) (x : Bytes) :
    startsWs (l ++ x) = startsWs l := by
  cases l with
  | nil => exact absurd rfl h
  | cons y t => rfl

/-- A line that passes, followed by value octets, still passes. -/
theorem line_extend {l w : Bytes} (h : trailerLineOk prev l = true)
    (hw : w.all isValueOctet = true) : trailerLineOk prev (l ++ w) = true := by
  have hne := line_ne_nil h
  unfold trailerLineOk at h ⊢
  rw [startsWs_append hne]
  split
  · rename_i hs
    rw [ite_eq_left hs, Bool.and_eq_true] at h
    simp only [contOk] at h ⊢
    simp only [List.all_append, h.1, h.2, hw, Bool.and_self]
  · rename_i hs
    rw [ite_eq_right hs] at h
    obtain ⟨n, v, rfl, hn, hnt, hv⟩ := (fieldHeadOk_iff _).mp h
    rw [fieldHeadOk_iff]
    exact ⟨n, v ++ w, by simp, hn, hnt, by simp [hv, hw]⟩

/-- A line that passes, followed by an octet that is no value octet and no CR,
is ruled out. -/
theorem line_snoc_bad {l : Bytes} {z : Http1Spec.Byte} (h : trailerLineOk prev l = true)
    (hz : isValueOctet z = false) (hzc : z ≠ bCR) : trailerTailOk prev (l ++ [z]) = false := by
  have hne := line_ne_nil h
  have hc : bCR ∉ l ++ [z] := by
    intro m
    rcases List.mem_append.mp m with m | m
    · exact (lineOk_clean h).1 m
    · exact hzc (List.mem_singleton.mp m).symm
  rw [tailOk_noCR hc, startsWs_append hne]
  unfold trailerLineOk at h
  split
  · rename_i hs
    simp [contOk, hz]
  · rename_i hs
    rw [ite_eq_right hs] at h
    obtain ⟨n, v, rfl, hn, hnt, hv⟩ := (fieldHeadOk_iff _).mp h
    rw [List.append_assoc, List.cons_append, fieldHeadPrefixOk_split hnt colon_not_tchar]
    simp [hz]

/-- What may follow the line in the octets: nothing, the CR that starts its
CRLF, or an octet other than LF and CR after a line that ends with a CR. -/
def After (ended : Bool) (L X : Bytes) : Prop :=
  X = [] ∨ ∃ x, X = [x] ∧ ((ended = true ∧ x = bCR) ∨
    (ended = false ∧ x ≠ bLF ∧ x ≠ bCR ∧ L.getLast? = some bCR))

/-- A line that passes is not ruled out by what may follow it. -/
theorem line_after {ended : Bool} {L X : Bytes} (hX : After ended L X)
    (h : trailerLineOk prev L = true) : trailerTailOk prev (L ++ X) = true := by
  rcases hX with rfl | ⟨x, rfl, ⟨_, rfl⟩ | ⟨_, _, _, hl⟩⟩
  · rw [List.append_nil]
    exact tailOk_line h
  · exact tailOk_line_cr h
  · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    exact absurd (List.mem_append_right ys (List.mem_singleton_self bCR)) (lineOk_clean h).1

/-- No position up to the end rules the octets out. -/
theorem thresh_all {M : Bytes} (h : trailerTailOk prev M = true) (d : Nat) (hd : M.length < d) :
    ∀ i, i ≤ M.length → trailerTailOk prev (M.take i) = decide (i < d) :=
  thresh (by omega) (by rw [List.take_of_length_le (by omega)]; exact h)
    (fun h' => absurd h' (by omega))

theorem take_after {L X : Bytes} {i : Nat} (h : i ≤ L.length) : (L ++ X).take i = L.take i := by
  rw [List.take_append_of_le_length h]

/-- Value octets after the start `L.take k` of a line that passes: the run
of them ends the line, or a CR ends it (ruled out by the octet after the CR),
or another octet (ruled out there). -/
theorem value_run {ended : Bool} {L X : Bytes} (hX : After ended L X) {k : Nat}
    (hk : k ≤ L.length) (hl0 : trailerLineOk prev (L.take k) = true) :
    let d0 := k + ((L.drop k).takeWhile isValueOctet).length
    (d0 = L.length → ∀ d, (L ++ X).length < d →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < d)) ∧
    (L[d0]? = some bCR →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < d0 + 2)) ∧
    (d0 < L.length → L[d0]? ≠ some bCR →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < d0 + 1)) := by
  intro d0
  have hsplit : L.take d0 = L.take k ++ (L.drop k).takeWhile isValueOctet := by
    show L.take (k + _) = _
    rw [List.take_add, Http1Bridge.Field.take_takeWhile]
  have hline : trailerLineOk prev (L.take d0) = true := by
    rw [hsplit]
    exact line_extend hl0 (Http1Spec.Ref.takeWhile_all _ _)
  have hdrop : L.drop d0 = (L.drop k).dropWhile isValueOctet := by
    show L.drop (k + _) = _
    rw [← List.drop_drop, Http1Bridge.Field.dropWhile_eq_drop]
  have hat : L[d0]? = ((L.drop k).dropWhile isValueOctet).head? := by
    rw [← hdrop, List.head?_drop]
  have hd0 : d0 ≤ L.length := by
    have := Http1Bridge.Field.takeWhile_length_le isValueOctet (L.drop k)
    simp only [List.length_drop] at this
    show k + _ ≤ L.length
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro he d hd
    have hL : L.take d0 = L := by rw [he, List.take_length]
    rw [hL] at hline
    exact thresh_all (line_after hX hline) d hd
  · intro hcr
    have hlt : d0 < L.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hcr
      cases hcr
    apply thresh (by omega)
    · rw [show d0 + 2 - 1 = d0 + 1 from rfl, take_after (by omega), List.take_add_one, hcr]
      exact tailOk_line_cr hline
    · intro hl2
      apply cr2_bad _ hl2
      rw [List.getElem?_append_left hlt]
      exact hcr
  · intro hlt hne
    obtain ⟨z, hz⟩ : ∃ z, L[d0]? = some z := ⟨L[d0]'hlt, List.getElem?_eq_getElem hlt⟩
    have hzv : isValueOctet z = false := by
      rw [hat] at hz
      exact Http1Spec.Ref.dropWhile_head? isValueOctet _ z hz
    have hzc : z ≠ bCR := fun e => hne (e ▸ hz)
    apply thresh (by omega)
    · rw [show d0 + 1 - 1 = d0 from rfl, take_after hd0]
      exact tailOk_line hline
    · intro _
      rw [take_after (by omega), List.take_add_one, hz]
      exact line_snoc_bad hline hzv hzc

theorem fieldPrefix_snoc {n : Bytes} {z : Http1Spec.Byte} (hn : n.all isTchar = true)
    (hz : isTchar z = false) :
    fieldHeadPrefixOk (n ++ [z]) = (!n.isEmpty && z == bColon) := by
  rw [fieldHeadPrefixOk_split hn hz]
  simp

theorem lineOk_head {l : Bytes} (h : startsWs l = false) :
    trailerLineOk prev l = fieldHeadOk l := by
  simp [trailerLineOk, h]

theorem startsWs_take {L : Bytes} {j : Nat} (hj : 0 < j) : startsWs (L.take j) = startsWs L := by
  cases L with
  | nil => simp
  | cons y t =>
    cases j with
    | zero => omega
    | succ j => rfl

/-- A continuation line when no field line came before it: ruled out at its
first octet. -/
theorem ws_noprev {L X : Bytes} (hw : startsWs L = true) :
    ∀ i, i ≤ (L ++ X).length → trailerTailOk false ((L ++ X).take i) = decide (i < 1) := by
  obtain ⟨y, t, rfl⟩ : ∃ y t, L = y :: t := by
    cases L with
    | nil => simp [startsWs] at hw
    | cons y t => exact ⟨y, t, rfl⟩
  have hy : isWsp y = true := hw
  apply thresh (by omega)
  · exact tailOk_nil false
  · intro _
    have hc : bCR ∉ [y] := by
      intro m
      rw [List.mem_singleton] at m
      rw [← m] at hy
      exact absurd hy (by decide)
    show trailerTailOk false [y] = false
    rw [tailOk_noCR hc]
    simp [startsWs, hy]

/-- A continuation line after a field line: its value octets. -/
theorem ws_prev {ended : Bool} {L X : Bytes} (hX : After ended L X) (hw : startsWs L = true) :
    let d0 := 1 + ((L.drop 1).takeWhile isValueOctet).length
    (d0 = L.length → ∀ d, (L ++ X).length < d →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk true ((L ++ X).take i) = decide (i < d)) ∧
    (L[d0]? = some bCR →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk true ((L ++ X).take i) = decide (i < d0 + 2)) ∧
    (d0 < L.length → L[d0]? ≠ some bCR →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk true ((L ++ X).take i) = decide (i < d0 + 1)) := by
  obtain ⟨y, t, rfl⟩ : ∃ y t, L = y :: t := by
    cases L with
    | nil => simp [startsWs] at hw
    | cons y t => exact ⟨y, t, rfl⟩
  have hy : isWsp y = true := hw
  apply value_run hX (by simp)
  show trailerLineOk true [y] = true
  simp [trailerLineOk, startsWs, hy, contOk, wsp_value y hy]

/-- A line not starting with whitespace whose octets are all of its name: the
CR after it rules it out; with no CR after it, it is not ruled out. -/
theorem name_all {ended : Bool} {prev : Bool} {L X : Bytes} (hX : After ended L X)
    (hne : L ≠ []) (hw : startsWs L = false) (hc : (L.takeWhile isTchar).length = L.length) :
    (ended = true →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < L.length + 1)) ∧
    (ended = false → ∀ d, (L ++ X).length < d →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < d)) := by
  have hall : L.all isTchar = true := by
    have h := Http1Spec.Ref.takeWhile_all isTchar L
    rwa [← Http1Bridge.Field.take_takeWhile, hc, List.take_length] at h
  have hok : trailerTailOk prev L = true := by
    apply tailOk_of_line (x := [bColon])
    have hs : startsWs (L ++ [bColon]) = false := by rw [startsWs_append hne, hw]
    rw [lineOk_head hs, fieldHeadOk_split hall colon_not_tchar]
    cases L with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hnoCR : bCR ∉ L := fun m => absurd (List.all_eq_true.mp hall _ m) (by decide)
  refine ⟨fun he => ?_, fun he => ?_⟩
  · apply thresh (by omega)
    · rw [show L.length + 1 - 1 = L.length from rfl, take_after (le_refl _), List.take_length]
      exact hok
    · intro hl
      rcases hX with rfl | ⟨x, rfl, ⟨_, rfl⟩ | ⟨he', _⟩⟩
      · simp at hl
      · rw [List.take_of_length_le (le_of_eq (by simp)), tailOk_cr]
        have hs : (trailerLineOk prev L) = false := by
          rw [lineOk_head hw, fieldHeadOk_name hall]
        rw [hs]
        cases L with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      · rw [he] at he'
        cases he'
  · apply thresh_all
    rcases hX with rfl | ⟨x, rfl, ⟨he', _⟩ | ⟨_, _, _, hl⟩⟩
    · rw [List.append_nil]
      exact hok
    · rw [he] at he'
      cases he'
    · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
      exact absurd (List.mem_append_right ys (List.mem_singleton_self bCR)) hnoCR

/-- A line that starts with a CR: the octet after the CR rules it out. -/
theorem first_cr {prev : Bool} {L X : Bytes} (h0 : L[0]? = some bCR) :
    ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < 2) := by
  have hl : 0 < L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h0
    cases h0
  apply thresh (by omega)
  · rw [show 2 - 1 = 0 + 1 from rfl, take_after hl, List.take_add_one, h0, List.take_zero]
    show trailerTailOk prev ([] ++ [bCR]) = true
    rw [tailOk_cr]
    rfl
  · intro hl2
    apply cr2_bad _ hl2
    rw [List.getElem?_append_left hl]
    exact h0

/-- A line whose name is followed by an octet that is no colon, or that has
no name: ruled out at that octet. -/
theorem name_bad {prev : Bool} {L X : Bytes} (hw : startsWs L = false) {z : Http1Spec.Byte}
    (hz : L[(L.takeWhile isTchar).length]? = some z)
    (hzc : z ≠ bColon ∨ (L.takeWhile isTchar).length = 0)
    (hcr : ¬ ((L.takeWhile isTchar).length = 0 ∧ z = bCR)) :
    ∀ i, i ≤ (L ++ X).length →
      trailerTailOk prev ((L ++ X).take i) = decide (i < (L.takeWhile isTchar).length + 1) := by
  generalize hn : L.takeWhile isTchar = n at hz hzc hcr
  have hnt : n.all isTchar = true := hn ▸ Http1Spec.Ref.takeWhile_all isTchar L
  have htake : L.take n.length = n := by rw [← hn, Http1Bridge.Field.take_takeWhile]
  have hlt : n.length < L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hz
    cases hz
  have hzt : isTchar z = false := by
    have hd : L.drop n.length = L.dropWhile isTchar := by
      rw [Http1Bridge.Field.dropWhile_eq_drop, hn]
    have : (L.dropWhile isTchar).head? = some z := by rw [← hd, List.head?_drop]; exact hz
    exact Http1Spec.Ref.dropWhile_head? isTchar L z this
  have hpre : L.take (n.length + 1) = n ++ [z] := by rw [List.take_add_one, htake, hz]; rfl
  have hws : startsWs (n ++ [z]) = false := by
    rw [← hpre, startsWs_take (by omega), hw]
  apply thresh (by omega)
  · rw [show n.length + 1 - 1 = n.length from rfl, take_after hlt.le, htake]
    cases n with
    | nil => exact tailOk_nil prev
    | cons y t =>
      apply tailOk_of_line (x := [bColon])
      have hs : startsWs (y :: t ++ [bColon]) = false := by
        rw [startsWs_append (by simp)]
        rw [startsWs_append (by simp)] at hws
        exact hws
      rw [lineOk_head hs, fieldHeadOk_split hnt colon_not_tchar]
      rfl
  · intro _
    rw [take_after (by omega), hpre]
    by_cases hzcr : z = bCR
    · subst hzcr
      have hn0 : n ≠ [] := by
        intro e
        subst e
        exact hcr ⟨rfl, rfl⟩
      rw [tailOk_cr]
      have hs : startsWs n = false := by
        rw [startsWs_append hn0] at hws
        exact hws
      rw [lineOk_head hs, fieldHeadOk_name hnt]
      cases n with
      | nil => exact absurd rfl hn0
      | cons _ _ => rfl
    · have hc : bCR ∉ n ++ [z] := by
        intro m
        rcases List.mem_append.mp m with m | m
        · exact absurd (List.all_eq_true.mp hnt _ m) (by decide)
        · exact hzcr (List.mem_singleton.mp m).symm
      rw [tailOk_noCR hc]
      simp only [hws, Bool.false_eq_true, ite_false]
      rw [fieldPrefix_snoc hnt hzt]
      rcases hzc with h | h
      · simp [h]
      · rw [List.length_eq_zero_iff] at h
        simp [h]

/-- A field line: its value octets after the name and the colon. -/
theorem name_colon {ended : Bool} {prev : Bool} {L X : Bytes} (hX : After ended L X)
    (hw : startsWs L = false) (hc0 : (L.takeWhile isTchar).length ≠ 0)
    (hcol : L[(L.takeWhile isTchar).length]? = some bColon) :
    let k := (L.takeWhile isTchar).length + 1
    let d0 := k + ((L.drop k).takeWhile isValueOctet).length
    (d0 = L.length → ∀ d, (L ++ X).length < d →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < d)) ∧
    (L[d0]? = some bCR →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < d0 + 2)) ∧
    (d0 < L.length → L[d0]? ≠ some bCR →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < d0 + 1)) := by
  intro k
  have hlt : (L.takeWhile isTchar).length < L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hcol
    cases hcol
  apply value_run hX (show k ≤ L.length by omega)
  have hnt := Http1Spec.Ref.takeWhile_all isTchar L
  have hpre : L.take k = L.takeWhile isTchar ++ [bColon] := by
    show L.take (_ + 1) = _
    rw [List.take_add_one, Http1Bridge.Field.take_takeWhile, hcol]
    rfl
  have hs : startsWs (L.take k) = false := by rw [startsWs_take (by omega), hw]
  rw [lineOk_head hs, hpre,
    fieldHeadOk_split hnt colon_not_tchar]
  have : (L.takeWhile isTchar).isEmpty = false := by
    rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, ← List.length_eq_zero_iff]
    exact hc0
  simp [this]

end Ref

/-! ## The function -/

/-- The prefixes of the section's octets from `start` to `K` are the prefixes
of `(S.take K).drop start`. -/
theorem glue {prev : Bool} {S : Bytes} {start K d : Nat} (hK : K ≤ S.length)
    (P : ∀ i, i ≤ ((S.take K).drop start).length →
      trailerTailOk prev (((S.take K).drop start).take i) = decide (i < d)) :
    ∀ j, start ≤ j → j ≤ K →
      trailerTailOk prev ((S.take j).drop start) = decide (j < start + d) := by
  intro j hsj hjK
  have he : (S.take j).drop start = ((S.take K).drop start).take (j - start) := by
    rw [List.drop_take, List.drop_take, List.take_take]
    congr 1
    omega
  rw [he, P (j - start) (by simp; omega)]
  simp only [decide_eq_decide]
  omega

/-- The spec octets of a position of the line `bytes[0..e]`. -/
theorem at16_line (l : List U8) (e : Nat) (i : Nat) (k : U8) :
    at16 (l.take e) i = UScalar.cast .U16 k ↔ ((specBytes l).take e)[i]? = some (specByte k) := by
  rw [Http1Bridge.Field.at16_eq_iff]
  simp [specBytes, List.map_take]

theorem fieldByte_value : Http1Bridge.fieldByte = isValueOctet := rfl

/-- `decoder::line_ruled_out`: the position where the line `bytes[start..e]`
of a trailer section is first ruled out, as the reference reads it.

`trailerTailOk prev p` says whether the unfinished line `p` can still become a
line of a trailer section (or the empty line that ends it); `prev` says a line
came before it. The function returns `r` past `start` such that, for every
count `j` of octets of the section from `start` up to `K`, the line's first
`j - start` octets pass exactly when `j < r`: the octets before `r` can still
be a line, and from `r` on they cannot. `K` is the end of the line, or one
octet past it when that octet is known: the CR that starts the line's CRLF
when `ended`, or, when not `ended`, an octet other than LF and CR right after
a line that ends with a CR. A line that is not ruled out by then gets
`usize::MAX`. -/
theorem line_ruled_out_spec (bytes : Slice U8) (start e : Usize) (ended prev : Bool) (K : Nat)
    (hse : start.val ≤ e.val) (he : e.val ≤ bytes.val.length)
    (hbig : bytes.val.length + 2 < Usize.max)
    (hnolf : bLF ∉ ((sb bytes).take e.val).drop start.val)
    (hK : K = e.val ∨ (K = e.val + 1 ∧ ∃ x, (sb bytes)[e.val]? = some x ∧
      ((ended = true ∧ x = bCR) ∨
       (ended = false ∧ x ≠ bLF ∧ x ≠ bCR ∧
         (((sb bytes).take e.val).drop start.val).getLast? = some bCR)))) :
    ∃ r, http1.decoder.line_ruled_out bytes start e ended prev = ok r ∧ start.val < r.val ∧
      ∀ j, start.val ≤ j → j ≤ K →
        trailerTailOk prev (((sb bytes).take j).drop start.val) = decide (j < r.val) := by
  have hSl : (sb bytes).length = bytes.val.length := by simp [sb, specBytes]
  generalize hS : sb bytes = S at hnolf hK hSl
  generalize hL : (S.take e.val).drop start.val = L at hnolf hK
  have hLlen : L.length = e.val - start.val := by rw [← hL]; simp; omega
  -- What follows the line.
  obtain ⟨X, hM, hX, hKle⟩ : ∃ X, (S.take K).drop start.val = L ++ X ∧ After ended L X ∧
      K ≤ S.length := by
    rcases hK with rfl | ⟨rfl, x, hx, hc⟩
    · exact ⟨[], by rw [hL, List.append_nil], Or.inl rfl, by omega⟩
    · have hlt : e.val < S.length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hx
        cases hx
      refine ⟨[x], ?_, Or.inr ⟨x, rfl, hc⟩, hlt⟩
      rw [List.take_add_one, hx, ← hL, Option.toList_some,
        List.drop_append_of_le_length (by simp; omega)]
  have hMlen : (L ++ X).length ≤ e.val + 1 - start.val := by
    rcases hX with rfl | ⟨x, rfl, _⟩ <;> simp <;> omega
  have hmax : Usize.max = core.num.Usize.MAX.val := by simp
  -- The result for a threshold `d` after `start`.
  have fin : ∀ (r : Usize) (d : Nat), r.val = start.val + d → 0 < d →
      (∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < d)) →
      start.val < r.val ∧ ∀ j, start.val ≤ j → j ≤ K →
        trailerTailOk prev ((S.take j).drop start.val) = decide (j < r.val) := by
    intro r d hr hd P
    refine ⟨by omega, ?_⟩
    rw [hr]
    rw [← hM] at P
    exact glue hKle P
  have finMax : (∀ d, (L ++ X).length < d →
      ∀ i, i ≤ (L ++ X).length → trailerTailOk prev ((L ++ X).take i) = decide (i < d)) →
      start.val < core.num.Usize.MAX.val ∧ ∀ j, start.val ≤ j → j ≤ K →
        trailerTailOk prev ((S.take j).drop start.val) = decide (j < core.num.Usize.MAX.val) := by
    intro P
    exact fin _ (Usize.max - start.val) (by rw [← hmax]; omega) (by omega)
      (P _ (by omega))
  unfold http1.decoder.line_ruled_out
  simp only [lift, bind_ok]
  by_cases h0 : e ≤ start
  · rw [if_t h0]
    refine ⟨_, rfl, finMax (thresh_all ?_)⟩
    have hL0 : L = [] := by
      rw [← List.length_eq_zero_iff, hLlen]
      have : e.val ≤ start.val := h0
      omega
    subst hL0
    rcases hX with rfl | ⟨x, rfl, ⟨_, rfl⟩ | ⟨_, _, _, hl⟩⟩
    · exact tailOk_nil prev
    · show trailerTailOk prev ([] ++ [bCR]) = true
      rw [tailOk_cr]
      rfl
    · cases hl
  rw [if_f h0]
  have hlt : start.val < e.val := by
    have : ¬ e.val ≤ start.val := h0
    omega
  obtain ⟨line, hline, hlv⟩ := part_spec bytes 0#usize e
  have hlv' : line.val = bytes.val.take e.val := by
    rw [hlv]
    simp [range, he]
  rw [hline, bind_ok, at_eq line, bind_ok]
  have hpos : ∀ (j : Nat) (c : U8), at16 line.val (start.val + j) = UScalar.cast .U16 c ↔
      L[j]? = some (specByte c) := by
    intro j c
    rw [hlv', at16_line, ← hL, List.getElem?_drop]
    rw [← hS]
  obtain ⟨y, t, hyt⟩ : ∃ y t, L = y :: t := by
    cases L with
    | nil => simp at hLlen; omega
    | cons y t => exact ⟨y, t, rfl⟩
  have hfirst : ∀ c : U8, at16 line.val start.val = UScalar.cast .U16 c ↔ y = specByte c := by
    intro c
    rw [← Nat.add_zero start.val, hpos, hyt]
    simp
  have hsp : specByte 32#u8 = bSP := by decide
  have htab : specByte 9#u8 = bHTAB := by decide
  have hcr : specByte 13#u8 = bCR := by decide
  have hcol : specByte 58#u8 = bColon := by decide
  have hwsc : (decide (at16 line.val start.val = UScalar.cast .U16 32#u8) ||
      decide (at16 line.val start.val = UScalar.cast .U16 9#u8)) = startsWs L := by
    rw [hyt]
    simp only [startsWs, isWsp, hfirst, hsp, htab]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [hwsc]
  have hLd : ∀ k, specBytes (line.val.drop (start.val + k)) = L.drop k := by
    intro k
    rw [hlv', ← hL, ← hS, List.drop_drop]
    simp [sb, specBytes, List.map_drop, List.map_take, Nat.add_comm]
  have hne : L ≠ [] := by rw [hyt]; simp
  have hwadd : ∀ (a b : Usize), a.val + b.val ≤ e.val + 2 →
      (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
    intro a b hab
    exact wadd_val a b (by omega)
  by_cases hw : startsWs L = true
  · rw [if_t hw]
    have hy : isWsp y = true := by rw [hyt] at hw; exact hw
    cases prev with
    | false =>
      rw [if_f (by simp)]
      exact ⟨_, rfl, fin _ 1 (hwadd _ _ (by simp; omega)) (by omega) (ws_noprev hw)⟩
    | true =>
      rw [if_t rfl]
      obtain ⟨i2, hi2, hi2v⟩ := scan_spec http1.class.FieldByte.Insts.Fictionet_codecAsciiClass
        (fun b => fieldByte (specByte b)) FieldByte_has line start
      rw [hi2, bind_ok]
      have hrun := ws_prev hX hw
      generalize hd0 : 1 + ((L.drop 1).takeWhile isValueOctet).length = d0 at hrun
      have hi2d : i2.val = d0 := by
        rw [hi2v, cnt_specBytes, ← Nat.add_zero start.val, hLd, List.drop_zero, fieldByte_value,
          ← hd0, hyt]
        simp [wsp_value y hy, Nat.add_comm]
      have hd0L : d0 ≤ L.length := by
        have := Http1Bridge.Field.takeWhile_length_le isValueOctet (L.drop 1)
        simp only [List.length_drop] at this
        omega
      have hbad : (core.num.Usize.wrapping_add start i2).val = start.val + d0 := by
        rw [hwadd _ _ (by omega), hi2d]
      generalize core.num.Usize.wrapping_add start i2 = bad at hbad
      by_cases hend : d0 = L.length
      · rw [if_t (show e ≤ bad by show e.val ≤ bad.val; omega)]
        exact ⟨_, rfl, finMax (hrun.1 hend)⟩
      rw [if_f (show ¬ e ≤ bad by show ¬ e.val ≤ bad.val; omega), at_eq line, bind_ok]
      have hcrq : at16 line.val bad.val = UScalar.cast .U16 13#u8 ↔ L[d0]? = some bCR := by
        rw [hbad, hpos, hcr]
      by_cases hc : L[d0]? = some bCR
      · rw [if_t (hcrq.mpr hc)]
        exact ⟨_, rfl, fin _ (d0 + 2) (by rw [hwadd _ _ (by simp; omega), hbad]; simp; omega)
          (by omega) (hrun.2.1 hc)⟩
      · rw [if_f (fun h => hc (hcrq.mp h))]
        exact ⟨_, rfl, fin _ (d0 + 1) (by rw [hwadd _ _ (by simp; omega), hbad]; simp; omega)
          (by omega) (hrun.2.2 (by omega) hc)⟩
  rw [if_f hw]
  have hw' : startsWs L = false := by simpa using hw
  obtain ⟨tl, htl, htlv⟩ := tail_spec line start
  rw [htl, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass
    (fun b => isTchar (specByte b)) Http1ChunkLine.token_spec tl
  rw [hi2, bind_ok]
  generalize hcdef : (L.takeWhile isTchar).length = c
  have hi2c : i2.val = c := by
    rw [hi2v, htlv, Http1Bridge.Field.tchar_count, ← Nat.add_zero start.val, hLd,
      List.drop_zero, hcdef]
  have hcL : c ≤ L.length := by
    rw [← hcdef]
    exact Http1Bridge.Field.takeWhile_length_le _ _
  have hcolv : (core.num.Usize.wrapping_add start i2).val = start.val + c := by
    rw [hwadd _ _ (by omega), hi2c]
  generalize core.num.Usize.wrapping_add start i2 = colon at hcolv
  by_cases hcE : c = L.length
  · rw [if_t (UScalar.eq_of_val_eq (by rw [hcolv]; omega) : colon = e)]
    have hrun := name_all (prev := prev) hX hne hw' (hcdef.trans hcE)
    cases ended with
    | true =>
      rw [if_t rfl]
      exact ⟨_, rfl, fin _ (L.length + 1) (by rw [hwadd _ _ (by simp)]; simp; omega)
        (by omega) (hrun.1 rfl)⟩
    | false =>
      rw [if_f (by simp)]
      exact ⟨_, rfl, finMax (hrun.2 rfl)⟩
  have hcne : ¬ colon = e := fun h => hcE (by
    have := congrArg UScalar.val h
    omega)
  rw [if_f hcne, at_eq line, bind_ok]
  have hclt : c < L.length := by omega
  obtain ⟨z, hz⟩ : ∃ z, L[c]? = some z := ⟨L[c]'hclt, List.getElem?_eq_getElem hclt⟩
  have hcolq : at16 line.val colon.val = UScalar.cast .U16 58#u8 ↔ z = bColon := by
    rw [hcolv, hpos, hcol, hz]
    simp
  have hcs : colon = start ↔ c = 0 := by
    constructor
    · intro h
      have := congrArg UScalar.val h
      omega
    · intro h
      exact UScalar.eq_of_val_eq (by rw [hcolv, h]; rfl)
  have hz0 : c = 0 → z = y := by
    intro h
    rw [h, hyt] at hz
    simp at hz
    exact hz.symm
  by_cases hc1 : z ≠ bColon ∨ c = 0
  · have hcond : (at16 line.val colon.val != UScalar.cast .U16 58#u8 || decide (colon = start)) =
        true := by
      rcases hc1 with h | h
      · simp [hcolq, h]
      · simp [hcs, h]
    rw [if_t hcond]
    by_cases hc2 : c = 0 ∧ z = bCR
    · have hcond2 : (decide (colon = start) &&
          decide (at16 line.val start.val = UScalar.cast .U16 13#u8)) = true := by
        simp [hcs, hfirst, hcr, hc2.1, ← hz0 hc2.1, hc2.2]
      rw [if_t hcond2]
      have h0' : L[0]? = some bCR := by rw [← hc2.1, hz, hc2.2]
      exact ⟨_, rfl, fin _ 2 (hwadd _ _ (by simp; omega)) (by omega) (first_cr h0')⟩
    · have hcond2 : ¬ ((decide (colon = start) &&
          decide (at16 line.val start.val = UScalar.cast .U16 13#u8)) = true) := by
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, hcs, hfirst, hcr] at h
        exact hc2 ⟨h.1, by rw [hz0 h.1]; exact h.2⟩
      rw [if_f hcond2]
      have hz' : L[(L.takeWhile isTchar).length]? = some z := by rw [hcdef]; exact hz
      have hc1' : z ≠ bColon ∨ (L.takeWhile isTchar).length = 0 := by rw [hcdef]; exact hc1
      have hc2' : ¬ ((L.takeWhile isTchar).length = 0 ∧ z = bCR) := by rw [hcdef]; exact hc2
      have hrun := name_bad (prev := prev) (X := X) hw' hz' hc1' hc2'
      rw [hcdef] at hrun
      exact ⟨_, rfl, fin _ (c + 1) (by rw [hwadd _ _ (by simp; omega), hcolv]; simp; omega)
        (by omega) hrun⟩
  · have hzc : z = bColon := by
      by_contra h
      exact hc1 (Or.inl h)
    have hc0 : c ≠ 0 := fun h => hc1 (Or.inr h)
    have hcond : ¬ ((at16 line.val colon.val != UScalar.cast .U16 58#u8 ||
        decide (colon = start)) = true) := by
      simp [hcolq, hzc, hcs, hc0]
    rw [if_f hcond]
    have hvv : (core.num.Usize.wrapping_add colon 1#usize).val = start.val + (c + 1) := by
      rw [hwadd _ _ (by simp; omega), hcolv]
      simp
      omega
    generalize core.num.Usize.wrapping_add colon 1#usize = value at hvv
    obtain ⟨i5, hi5, hi5v⟩ := scan_spec http1.class.FieldByte.Insts.Fictionet_codecAsciiClass
      (fun b => fieldByte (specByte b)) FieldByte_has line value
    rw [hi5, bind_ok]
    have hrun := name_colon (prev := prev) hX hw' (by rw [hcdef]; exact hc0)
      (by rw [hcdef, hz, hzc])
    dsimp only at hrun
    rw [hcdef] at hrun
    generalize hd0 : c + 1 + ((L.drop (c + 1)).takeWhile isValueOctet).length = d0 at hrun
    have hi5d : value.val + i5.val = start.val + d0 := by
      rw [hi5v, cnt_specBytes, hvv, hLd, fieldByte_value, ← hd0]
      omega
    have hd0L : d0 ≤ L.length := by
      have := Http1Bridge.Field.takeWhile_length_le isValueOctet (L.drop (c + 1))
      simp only [List.length_drop] at this
      omega
    have hbad : (core.num.Usize.wrapping_add value i5).val = start.val + d0 := by
      rw [hwadd _ _ (by omega), hi5d]
    generalize core.num.Usize.wrapping_add value i5 = bad at hbad
    by_cases hend : d0 = L.length
    · rw [if_t (show e ≤ bad by show e.val ≤ bad.val; omega)]
      exact ⟨_, rfl, finMax (hrun.1 hend)⟩
    rw [if_f (show ¬ e ≤ bad by show ¬ e.val ≤ bad.val; omega), at_eq line, bind_ok]
    have hcrq : at16 line.val bad.val = UScalar.cast .U16 13#u8 ↔ L[d0]? = some bCR := by
      rw [hbad, hpos, hcr]
    by_cases hc : L[d0]? = some bCR
    · rw [if_t (hcrq.mpr hc)]
      exact ⟨_, rfl, fin _ (d0 + 2) (by rw [hwadd _ _ (by simp; omega), hbad]; simp; omega)
        (by omega) (hrun.2.1 hc)⟩
    · rw [if_f (fun h => hc (hcrq.mp h))]
      exact ⟨_, rfl, fin _ (d0 + 1) (by rw [hwadd _ _ (by simp; omega), hbad]; simp; omega)
        (by omega) (hrun.2.2 (by omega) hc)⟩

#print axioms line_ruled_out_spec

theorem line_ruled_out_eq (bytes : Slice U8) (start «end» : Usize) (ended prev : Bool) :
    http1.decoder.line_ruled_out bytes start «end» ended prev = (do
      if «end» <= start then ok core.num.Usize.MAX
      else
        let line ← http1.class.part bytes 0#usize «end»
        let first ← http1.class.at line start
        let i ← lift (UScalar.cast .U16 32#u8)
        let i1 ← lift (UScalar.cast .U16 9#u8)
        if (first = i) || (first = i1) then
          if prev then
            let i2 ← http1.class.scan
              http1.class.FieldByte.Insts.Fictionet_codecAsciiClass line start
            let bad ← lift (core.num.Usize.wrapping_add start i2)
            if bad >= «end» then ok core.num.Usize.MAX
            else
              let i3 ← http1.class.at line bad
              let i4 ← lift (UScalar.cast .U16 13#u8)
              if i3 = i4 then ok (core.num.Usize.wrapping_add bad 2#usize)
              else ok (core.num.Usize.wrapping_add bad 1#usize)
          else ok (core.num.Usize.wrapping_add start 1#usize)
        else
          let s ← http1.class.tail line start
          let i2 ← fictionet_codec.ascii.leading_short
            fictionet_codec.ascii.Token.Insts.Fictionet_codecAsciiClass s
          let colon ← lift (core.num.Usize.wrapping_add start i2)
          if colon = «end» then
            if ended then ok (core.num.Usize.wrapping_add «end» 1#usize)
            else ok core.num.Usize.MAX
          else
            let i3 ← http1.class.at line colon
            let i4 ← lift (UScalar.cast .U16 58#u8)
            if (i3 != i4) || (colon = start) then
              let i5 ← lift (UScalar.cast .U16 13#u8)
              if (colon = start) && (first = i5) then
                ok (core.num.Usize.wrapping_add start 2#usize)
              else ok (core.num.Usize.wrapping_add colon 1#usize)
            else
              let value ← lift (core.num.Usize.wrapping_add colon 1#usize)
              let i5 ← http1.class.scan
                http1.class.FieldByte.Insts.Fictionet_codecAsciiClass line value
              let bad ← lift (core.num.Usize.wrapping_add value i5)
              if bad >= «end» then ok core.num.Usize.MAX
              else
                let i6 ← http1.class.at line bad
                let i7 ← lift (UScalar.cast .U16 13#u8)
                if i6 = i7 then ok (core.num.Usize.wrapping_add bad 2#usize)
                else ok (core.num.Usize.wrapping_add bad 1#usize)) := rfl

end Http1Bridge.TrailerRuled
