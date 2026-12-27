import Http1RfcField
import Http1BridgeFieldCursor

/-! # The known fields of an accepted field section

What `head::field_section` leaves for the readers of `field.rs`, over a
section the strict recipient accepts (`field_section_recv`): for each known
field (Host, Content-Length, Transfer-Encoding, Connection, Expect, Upgrade,
TE), the number of its lines is the number of fields of that name
(`countOf`, RFC 9110 5.2), the first of them is recorded exactly when the
field is present, and the chain of rows from it holds the field's combined
value (`combinedValue`, RFC 9110 5.3; `Joined` of the cursor bridge).

`section_known` says so; `Http1RfcHead` uses it to put `field_section`
together with each field reader. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Head (SectionIs RowsAre group InField plusOne later nextAfter wordAt isField)

set_option autoImplicit false

namespace Http1Rfc

/-! ## Combined values -/

/-- Each value after a comma: what follows the comma before the first line of
a combined value. -/
def joinVals : List Bytes → Bytes
  | [] => []
  | v :: vs => bComma :: v ++ joinVals vs

theorem foldl_join (vs : List Bytes) :
    ∀ acc : Bytes, vs.foldl (fun a w => a ++ [bComma] ++ w) acc = acc ++ joinVals vs := by
  induction vs with
  | nil => intro acc; simp [joinVals]
  | cons w ws ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp [joinVals]

theorem combined_join (fs : List Field) (N v : Bytes) (h : combinedValue fs N = some v) :
    bComma :: v = joinVals (valuesOf fs N) := by
  unfold combinedValue at h
  cases hv : valuesOf fs N with
  | nil => rw [hv] at h; cases h
  | cons w ws =>
    rw [hv] at h
    simp only [Option.some.injEq] at h
    subst h
    rw [foldl_join]
    rfl

theorem combined_none (fs : List Field) (N : Bytes) :
    combinedValue fs N = none ↔ valuesOf fs N = [] := by
  unfold combinedValue
  cases valuesOf fs N <;> simp

/-! ## Lists by index -/

theorem filter_map_index {α β : Type} (p : α → Bool) (f : α → β) :
    ∀ (fs : List α) (P : Nat → Bool) (V : Nat → β),
      (∀ k (h : k < fs.length), p fs[k] = P k ∧ f fs[k] = V k) →
      (fs.filter p).map f = ((List.range fs.length).filter P).map V
  | [], _, _, _ => rfl
  | a :: fs, P, V, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := filter_map_index p f fs (fun k => P (k + 1)) (fun k => V (k + 1))
      (fun k hk => by
        have h1 := h (k + 1) (by simp; omega)
        rw [List.getElem_cons_succ] at h1
        exact h1)
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons, List.filter_map,
      ← h0.1]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih, List.map_map]
      rfl
    · simp only [↓reduceIte, List.map_cons, h0.2]
      rw [ih, List.map_map]
      rfl

theorem later_index (g : List Nat) (hg : g.Pairwise (· < ·)) :
    ∀ (i k : Nat), g[i]? = some k → later g k = g[i + 1]? := by
  induction g with
  | nil => intro i k h; simp at h
  | cons a g ih =>
    intro i k h
    have hall : ∀ m ∈ g, a < m := (List.pairwise_cons.mp hg).1
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      unfold later
      rw [List.filter_cons]
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.getElem?_cons_succ, Nat.zero_add]
      rw [List.filter_eq_self.mpr fun m hm => by simpa using hall m hm]
      cases g <;> rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at h ⊢
      have hk : a < k := hall k (List.mem_of_getElem? h)
      unfold later
      rw [List.filter_cons]
      have : ¬ k < a := by omega
      simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (List.pairwise_cons.mp hg).2 i k h

/-! ## The chain of rows -/

theorem tail_chain (sec : List U8) (rows : List http1.lines.Row) (val : Nat → Bytes) :
    ∀ (ks : List Nat),
      (∀ i k, ks[i]? = some k → ∃ row, rows[k]? = some row ∧ row.next.val = plusOne ks[i + 1]? ∧
        row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ sec.length ∧
        Http1Bridge.Field.seg sec row.value_start.val row.value_end.val = val k) →
      Http1Bridge.Field.Tail sec rows (plusOne ks.head?) (joinVals (ks.map val))
  | [], _ => Http1Bridge.Field.Tail.last
  | k :: ks, h => by
    obtain ⟨row, hr, hn, h1, h2, hv⟩ := h 0 k rfl
    have ih := tail_chain sec rows val ks (fun i k' hk => by simpa using h (i + 1) k' (by simpa using hk))
    have hn' : row.next.val = plusOne ks.head? := by
      rw [hn]
      cases ks <;> rfl
    have := Http1Bridge.Field.Tail.line hr h1 h2 (hn' ▸ ih)
    rw [hv] at this
    exact this

/-! ## Known names -/

theorem ciEq_same {n a b : Bytes} (h : ciEq n a = true) : ciEq n b = ciEq a b := by
  unfold ciEq at h ⊢
  rw [beq_iff_eq.mp h]

theorem lower_eq_valuesOf (fs : List Field) {a b : Bytes} (h : lowerBytes a = lowerBytes b) :
    valuesOf fs a = valuesOf fs b := by
  unfold valuesOf ciEq
  rw [h]

/-! ## The section -/

/-- What each of the first `n` lines of an accepted section is, in the terms
of `field_section_spec`: a field line whose row records the known field of
its name, keeps the `next` it had, and holds its value. -/
structure LinesAre (sec : List U8) (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (fs : List Field) : Prop where
  length : ∀ k, k < fs.length → s k = .Field
  known : ∀ k (h : k < fs.length), (r k).known = Http1Bridge.Field.knownRef fs[k].name
  next : ∀ k, k < fs.length → (r k).next.val = 0
  le : ∀ k, k < fs.length → (r k).value_start.val ≤ (r k).value_end.val
  fits : ∀ k, k < fs.length → (r k).value_end.val ≤ sec.length
  value : ∀ k (h : k < fs.length),
    Http1Bridge.Field.seg sec (r k).value_start.val (r k).value_end.val = fs[k].value

/-- Where the names of the field lines `fs` are: row `k` names `fs[k].name` from
its start. -/
structure NamesAre (sec : List U8) (r : Nat → http1.lines.Row) (fs : List Field) : Prop where
  names : ∀ k (h : k < fs.length), (r k).start.val ≤ (r k).name_end.val ∧
    (r k).name_end.val ≤ sec.length ∧
    Http1Bridge.Field.seg sec (r k).start.val (r k).name_end.val = fs[k].name

/-- The known field `j` (1 to 7) of an accepted section named `N`: its lines
are counted, its first line recorded when it is present, and the rows from
that line hold its combined value. -/
theorem section_known (sec : Slice U8) (rows0 rows : Slice http1.lines.Row)
    (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row) (out : http1.head.Section)
    (fs : List Field) (hsi : SectionIs s r fs.length out) (hra : RowsAre rows0 rows s r fs.length)
    (hl : LinesAre sec.val s r fs) (j : Nat) (N : Bytes) (hj0 : j ≠ 0) (hj8 : j < 8)
    (hN : ∀ nm, (Http1Bridge.Field.knownRef nm).val = j ↔ ciEq nm N = true) :
    (wordAt out.lines j).val = countOf fs N ∧
      ((wordAt out.first j).val = 0 ↔ combinedValue fs N = none) ∧
      (∀ v, combinedValue fs N = some v →
        Http1Bridge.Field.Joined sec rows (wordAt out.first j).val v) ∧
      (∀ x, valuesOf fs N = [x] → ∃ k row, (wordAt out.first j).val = k + 1 ∧
        rows.val[k]? = some row ∧ row.value_start.val ≤ row.value_end.val ∧
        row.value_end.val ≤ sec.val.length ∧
        Http1Bridge.Field.seg sec.val row.value_start.val row.value_end.val = x) ∧
      ∃ ks : List Nat, (wordAt out.first j).val = plusOne ks.head? ∧
        valuesOf fs N = ks.map (fun k => (fs[k]?.map (·.value)).getD []) ∧
        ∀ i k, ks[i]? = some k → ∃ row, rows.val[k]? = some row ∧
          row.next.val = plusOne ks[i + 1]? ∧
          row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ sec.val.length ∧
          Http1Bridge.Field.seg sec.val row.value_start.val row.value_end.val =
            (fs[k]?.map (·.value)).getD [] := by
  have hin : ∀ k (h : k < fs.length), InField s r j k = ciEq fs[k].name N := by
    intro k h
    unfold InField
    rw [hl.length k h, hl.known k h]
    have := hN fs[k].name
    simp only [isField, Bool.true_and, hj8, decide_true, Bool.and_true]
    have hj0' : (j != 0) = true := by simpa using hj0
    rw [hj0', Bool.and_true]
    cases hc : ciEq fs[k].name N
    · simp only [beq_eq_false_iff_ne, ne_eq]
      intro he
      exact absurd (this.mp he) (by simp [hc])
    · simpa using this.mpr hc
  have hvals : valuesOf fs N = (group s r j fs.length).map (fun k => (fs[k]?.map (·.value)).getD []) := by
    unfold valuesOf group
    exact filter_map_index _ _ fs _ _ fun k h => ⟨(hin k h).symm, by simp [h]⟩
  have hpair : (group s r j fs.length).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hchain : ∀ i k, (group s r j fs.length)[i]? = some k → ∃ row, rows.val[k]? = some row ∧
      row.next.val = plusOne (group s r j fs.length)[i + 1]? ∧
      row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ sec.val.length ∧
      Http1Bridge.Field.seg sec.val row.value_start.val row.value_end.val =
        (fs[k]?.map (·.value)).getD [] := by
    intro i k hk
    have hkm : k ∈ group s r j fs.length := List.mem_of_getElem? hk
    obtain ⟨hkn, hkin⟩ := (Http1Bridge.Head.group_mem s r j fs.length k).mp hkm
    obtain ⟨row, hr, hrow, hnext⟩ := hra.read k hkn
    refine ⟨row, hr, ?_, ?_, ?_, ?_⟩
    · rw [hnext]
      unfold nextAfter
      have hk' : (r k).known.val = j := by
        unfold InField at hkin
        simp only [Bool.and_eq_true, beq_iff_eq] at hkin
        exact hkin.1.1.2
      rw [hk']
      simp only [hkin, ↓reduceIte]
      rw [later_index _ hpair i k hk]
      cases hm : (group s r j fs.length)[i + 1]? with
      | none => simp only [plusOne]; exact hl.next k hkn
      | some m => rfl
    · rw [hrow]; exact hl.le k hkn
    · rw [hrow]; exact hl.fits k hkn
    · rw [hrow]
      simp only [List.getElem?_eq_getElem hkn, Option.map_some, Option.getD_some]
      exact hl.value k hkn
  refine ⟨?_, ?_, ?_, ?_, ⟨group s r j fs.length, hsi.first j hj8, hvals, hchain⟩⟩
  · rw [hsi.lines j hj8, countOf, hvals, List.length_map]
  · rw [hsi.first j hj8, combined_none, hvals, List.map_eq_nil_iff, Http1Bridge.Head.plusOne_eq_zero,
      List.head?_eq_none_iff]
  · intro v hv
    have hj := combined_join fs N v hv
    unfold Http1Bridge.Field.Joined
    rw [hsi.first j hj8, hj, hvals]
    exact tail_chain _ _ _ _ hchain
  · intro x hx
    rw [hvals, List.map_eq_singleton_iff] at hx
    obtain ⟨k, hg, hk⟩ := hx
    have hkm : k ∈ group s r j fs.length := by rw [hg]; exact List.mem_singleton_self k
    obtain ⟨hkn, -⟩ := (Http1Bridge.Head.group_mem s r j fs.length k).mp hkm
    obtain ⟨row, hr, hrow, -⟩ := hra.read k hkn
    refine ⟨k, row, by rw [hsi.first j hj8, hg]; rfl, hr, ?_, ?_, ?_⟩
    · rw [hrow]; exact hl.le k hkn
    · rw [hrow]; exact hl.fits k hkn
    · rw [hrow, ← hk]
      simp only [List.getElem?_eq_getElem hkn, Option.map_some, Option.getD_some]
      exact hl.value k hkn

end Http1Rfc
