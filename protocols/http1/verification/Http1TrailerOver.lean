import Http1TrailerScanner

/-! # Where a trailer section first passed a limit

`Scanner::over_at` (`overAt` on the model's state) says how many octets of a
section had been read when it first passed its limit or the unfinished
line's. For a trailer section the scanner reads after it settled nothing up
to its last octet (`NoDec` of all but the last octet looked at), `overAt` is
the threshold of the reference's `tlq` (`tooLarge` of `partOf`) over the
prefixes of the octets (`over_at_tl`), up to the octets read, or one more when
the scanner saw the octet after a last CR that turned out bare, past the
section's limit. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts Http1BridgeLinesModel Http1BridgeLines
open Http1Bridge (sb)
open Http1Rfc.TrailerOctets Http1TrailerScanner

namespace Http1TrailerOver

set_option autoImplicit false

variable {server : Bool} {mt ml : Nat}

open Http1Spec.Ref.HeadFacts Http1Spec.Ref.ChunkedFacts Http1Rfc.TrailerRef

/-! ## The reference's limits on a section before its empty line -/

/-- `tlq` on octets cut into lines `ls`, none empty, and the unfinished line
`t`: the octets counted (all but a CR alone on its line) over `maxTrailer`, a
whole line over `maxFieldLine`, or the unfinished line over it. -/
theorem tlq_split (b : BodyLimits) {q : Bytes} {ls : List Bytes} {t : Bytes}
    (hs : split q = some (ls, t)) (hne : ∀ l ∈ ls, l ≠ []) :
    tlq b q = (decide (q.length - (if t = [bCR] then 1 else 0) > b.maxTrailer) ||
      Http1Rfc.Lines.overLines b.maxFieldLine false ls ||
      Http1Rfc.Lines.lineOverS b.maxFieldLine (ls.any Http1Rfc.Lines.proper1) t) := by
  obtain ⟨hq, ht, hL⟩ := sect_lines hs hne
  have hsh := split_shape q ls t hs
  have hg : GoodLines ls := fun l hl => ⟨hne l hl, hsh.2.2 l hl⟩
  unfold tlq
  rw [hq, part_unfinished hL ht]
  unfold unfPart tooLarge
  by_cases htc : t = [bCR]
  · subst htc
    have h0 : Http1Rfc.Lines.lineOverS b.maxFieldLine (ls.any Http1Rfc.Lines.proper1) [bCR] = false := by
      simp [Http1Rfc.Lines.lineOverS, clean]
    obtain ⟨f, hf⟩ := Http1Rfc.Lines.fuel_pos ls [] hg
    have e := Http1Rfc.Lines.fieldLineTooLongB_lines b.maxFieldLine ls [] hg
    rw [List.append_nil] at e hf
    rw [hf, Http1Rfc.Lines.go_open _ _ _ [] (by simp)] at e
    simp only [beq_self_eq_true, ↓reduceIte, e, h0, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, Bool.or_false]
    simp [Http1Rfc.Lines.lineOverS, clean]
  · have hb : (t == [bCR]) = false := by simpa using htc
    obtain ⟨f, hf⟩ := Http1Rfc.Lines.fuel_pos ls t hg
    have e := Http1Rfc.Lines.fieldLineTooLongB_lines b.maxFieldLine ls t hg
    rw [hf, Http1Rfc.Lines.go_open _ _ _ t ht] at e
    simp only [hb, Bool.false_eq_true, ↓reduceIte, e, htc, Nat.sub_zero, Bool.or_assoc]

/-- A line's end that settles nothing: the line is not empty, within the line
limit, and the section within its limit. -/
theorem closeVerdict_none {ls0 : List Bytes} {l : Bytes} {n : Nat}
    (h : closeVerdict (trLB server mt ml) ls0 l n = none) :
    l ≠ [] ∧ Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls0 l = false ∧
      size (trLB server mt ml) (ls0 ++ [l]) [] ≤ mt := by
  unfold closeVerdict at h
  rw [tr_started] at h
  simp only [↓reduceIte] at h
  by_cases hl : l.isEmpty = true
  · rw [ite_t hl] at h; cases h
  · rw [ite_f hl] at h
    refine ⟨by simpa using hl, ?_, ?_⟩
    · cases hlo : Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls0 l
      · rfl
      · rw [ite_t hlo] at h; cases h
    · by_contra hsz
      have hlo : Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls0 l = false := by
        cases hlo : Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls0 l
        · rfl
        · rw [ite_t hlo] at h; cases h
      rw [hlo, ite_f (by simp), ite_t (by rw [tr_maxSection]; omega)] at h
      cases h

/-- Octets that settle nothing are within the section's limit. -/
theorem size_le {q : Bytes} {ls : List Bytes} {t : Bytes} (hs : split q = some (ls, t))
    (hv : verdictAt (trLB server mt ml) q = none) :
    q.length - (if t = [bCR] then 1 else 0) ≤ mt := by
  have hlen := split_length q ls t hs
  unfold verdictAt at hv
  rw [hs] at hv
  simp only at hv
  split at hv
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc
    obtain ⟨ht0, hls⟩ := hc
    subst ht0
    obtain ⟨L, l, rfl⟩ : ∃ L l, ls = L ++ [l] := by
      rcases List.eq_nil_or_concat ls with h0 | ⟨L, l, h1⟩
      · simp [h0] at hls
      · exact ⟨L, l, by simpa using h1⟩
    have hg : (L ++ [l]).getLast! = l := by simp [List.getLast!_eq_getLast?_getD]
    simp only [List.dropLast_concat, hg] at hv
    have := (closeVerdict_none hv).2.2
    rw [tr_size] at this
    simp at this hlen ⊢
    omega
  · unfold openVerdict at hv
    rw [tr_started] at hv
    simp only [Bool.true_or, ↓reduceIte] at hv
    split at hv
    · cases hv
    · rename_i hsz
      rw [tr_size, tr_maxSection] at hsz
      by_cases htc : t = [bCR]
      · subst htc; simp at hsz hlen ⊢; omega
      · have : (t == [bCR]) = false := by simpa using htc
        rw [this] at hsz
        simp only [htc, ↓reduceIte]
        simp at hsz; omega

/-! ## The unfinished line as octets come -/

theorem clean_take (t : Bytes) (i : Nat) : clean (t.take i) = min i (clean t) := by
  unfold clean
  induction t generalizing i with
  | nil => simp
  | cons y r ih =>
    cases i with
    | zero => simp
    | succ i =>
      by_cases hy : y = bCR
      · subst hy; simp
      · have hy' : (y != bCR) = true := by simpa using hy
        simp only [List.take_succ_cons, List.takeWhile_cons, hy', ↓reduceIte, List.length_cons]
        have := ih i
        omega

theorem startsWs_take (t : Bytes) (i : Nat) (hi : 1 ≤ i) : startsWs (t.take i) = startsWs t := by
  cases t with
  | nil => simp
  | cons y r =>
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rfl

/-- The unfinished line's first `i` octets are over the line limit when the
line is and `i` passes the limit. -/
theorem lineOverS_take (m : Nat) (seen : Bool) (t : Bytes) (i : Nat) :
    Http1Rfc.Lines.lineOverS m seen (t.take i) =
      (Http1Rfc.Lines.lineOverS m seen t && decide (m + 1 ≤ i)) := by
  unfold Http1Rfc.Lines.lineOverS
  rw [clean_take]
  by_cases hi : 1 ≤ i
  · rw [startsWs_take t i hi]
    by_cases h1 : clean t > m <;> by_cases h2 : m + 1 ≤ i
    · simp [h1, h2]; omega
    · simp [h2]; omega
    · simp [h1]
    · simp [h2]; omega
  · have : i = 0 := by omega
    subst this
    simp

theorem lineOverS_snoc_cr (m : Nat) (seen : Bool) (l : Bytes) (hl : l ≠ []) :
    Http1Rfc.Lines.lineOverS m seen (l ++ [bCR]) = Http1Rfc.Lines.lineOverS m seen l := by
  unfold Http1Rfc.Lines.lineOverS
  have hc : clean (l ++ [bCR]) = clean l := by
    have := beforeCr_snoc_cr l
    unfold beforeCr at this
    unfold clean
    rw [this]
  rw [hc, startsWs_append _ hl]

theorem toNat_cr (y : Http1Spec.Byte) : y.toNat = 13 ↔ y = bCR := by
  revert y; decide

/-- When the octets end a line, it is not empty and within the line limit. -/
def EndOk (B : LB) (q : Bytes) : Prop :=
  ∀ ls' l, split q = some (ls' ++ [l], []) → l ≠ [] ∧ Http1BridgeLinesFacts.lineOver B ls' l = false

/-- Octets that settle nothing before their last, whose last line ended (if
it did) not empty and within the line limit: no line is empty and none is over
the line limit. -/
theorem lines_ok : ∀ q : Bytes, NoDec (trLB server mt ml) q (q.length - 1) →
    EndOk (trLB server mt ml) q → ∀ ls t, split q = some (ls, t) →
      (∀ l ∈ ls, l ≠ []) ∧ Http1Rfc.Lines.overLines ml false ls = false := by
  intro q
  induction q using snoc_ind with
  | h0 =>
    intro _ _ ls t h
    rw [split_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, rfl⟩
  | h1 p x ih =>
    intro hN hE ls t h
    have hNp : NoDec (trLB server mt ml) p (p.length - 1) := by
      intro k h1 h2
      have := hN k h1 (by simp; omega)
      rwa [List.take_append_of_le_length (by omega)] at this
    have hvp : 1 ≤ p.length → verdictAt (trLB server mt ml) p = none := by
      intro h1
      have := hN p.length h1 (by simp)
      rwa [List.take_append_of_le_length (le_refl _), List.take_length] at this
    rw [split_snoc] at h
    cases hs : split p with
    | none => rw [hs] at h; cases h
    | some pr =>
      obtain ⟨ls0, t0⟩ := pr
      rw [hs] at h
      have hEp : EndOk (trLB server mt ml) p := by
        intro ls' l hsp
        rw [hs] at hsp
        simp only [Option.some.injEq, Prod.mk.injEq] at hsp
        obtain ⟨rfl, rfl⟩ := hsp
        have hlen := split_length p _ _ hs
        have h1 : 1 ≤ p.length := by
          rw [hlen, List.length_append, List.length_singleton, off_snoc_length]; simp
        have hv := hvp h1
        unfold verdictAt at hv
        rw [hs] at hv
        simp only at hv
        rw [ite_t (by simp)] at hv
        have hg : (ls' ++ [l]).getLast! = l := by simp [List.getLast!_eq_getLast?_getD]
        simp only [List.dropLast_concat, hg] at hv
        have := closeVerdict_none hv
        exact ⟨this.1, this.2.1⟩
      obtain ⟨hne0, hov0⟩ := ih hNp hEp ls0 t0 hs
      by_cases hx : x = bLF
      · subst hx
        by_cases hc : t0.getLast? = some bCR
        · rw [splitStep_crlf _ _ hc] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hl := hE ls0 t0.dropLast (by rw [split_snoc, hs, splitStep_crlf _ _ hc])
          rw [tr_lineOver] at hl
          refine ⟨?_, ?_⟩
          · intro l hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hne0 l hm
            · simp only [List.mem_singleton] at hm; subst hm; exact hl.1
          · rw [Http1Rfc.Lines.overLines_snoc, hov0]
            simpa using hl.2
        · rw [splitStep_bare _ _ hc] at h; cases h
      · rw [splitStep_other _ _ _ hx] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hne0, hov0⟩

/-- `over_at_tl` for a scanner that looked at fewer than `Usize.max` octets. -/
theorem over_at_tl_of_lt (W : Bytes) (s : MS) (hpos : s.pos ≤ W.length) (ls : List Bytes) (t : Bytes)
    (hsplit : split (W.take s.pos) = some (ls, t)) (hline : s.line = s.pos - t.length)
    (hph : PhaseOk t s) (hls : LsOk (trLB server mt ml) ls s)
    (hnd : NoDec (trLB server mt ml) W (s.pos - 1))
    (hlast : ∀ ls' l, split (W.take s.pos) = some (ls' ++ [l], []) →
      l ≠ [] ∧ Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls' l = false)
    (b : BodyLimits) (hbt : b.maxTrailer = mt) (hbl : b.maxFieldLine = ml)
    (K : Nat) (hK : K = s.pos ∨ (K = s.pos + 1 ∧ s.phase = .bare ∧
      (W.take s.pos).getLast? = some bCR ∧ s.sect + mt + 1 ≤ s.pos ∧
      ∃ x, W[s.pos]? = some x ∧ x ≠ bLF ∧ x ≠ bCR))
    (hmax : s.pos < Usize.max) :
    ∀ j, j ≤ K → tlq b (W.take j) = decide (overAt (trLB server mt ml) W s ≤ j) := by
  intro j hj
  have hsh := split_shape _ _ _ hsplit
  have hqlen : (W.take s.pos).length = s.pos := by simp; omega
  have hlen := split_length _ _ _ hsplit
  rw [hqlen, off_length_eq] at hlen
  have hlineJ : s.line = (joinLines ls).length := by omega
  have hNq : NoDec (trLB server mt ml) (W.take s.pos) ((W.take s.pos).length - 1) := by
    rw [hqlen]; exact (noDec_take _ W s.pos (s.pos - 1) (by omega)).mpr hnd
  obtain ⟨hne, hov⟩ := lines_ok _ hNq hlast ls t hsplit
  obtain ⟨-, -, hsect, hprop, -, -⟩ := hls
  rw [tr_sec] at hsect
  have hlo : Http1BridgeLinesModel.lineOver (trLB server mt ml) s (length s) (octet W s.line) =
      Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) t := by
    rw [lineOver_open _ W s ls t hsplit hpos hline hph hprop (by omega), tr_lineOver]
  have hpre : ∀ j, j ≤ s.pos → W.take j = (W.take s.pos).take j := fun j hj => by
    rw [List.take_take, Nat.min_eq_left hj]
  -- the prefixes that end in the unfinished line
  have hR1 : ∀ j, s.line ≤ j → j ≤ s.pos →
      split (W.take j) = some (ls, t.take (j - s.line)) := by
    intro j h1 h2
    have e : W.take j = joinLines ls ++ t.take (j - s.line) := by
      rw [hpre j h2, hsh.1, List.take_append, List.take_of_length_le (by omega), hlineJ]
    rw [e]
    have := split_append_run (joinLines ls) (t.take (j - s.line)) ls []
      (Http1Rfc.Lines.split_joinLines ls hsh.2.2) (fun hm => hsh.2.1 (List.mem_of_mem_take hm))
    simpa using this
  have hR2 : ∀ j, s.line ≤ j → j ≤ s.pos → tlq b (W.take j) =
      (decide (j - (if t.take (j - s.line) = [bCR] then 1 else 0) > mt) ||
        (Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) t &&
          decide (ml + 1 ≤ j - s.line))) := by
    intro j h1 h2
    rw [tlq_split b (hR1 j h1 h2) hne, hbt, hbl, hov, lineOverS_take, List.length_take,
      Nat.min_eq_left (by omega)]
    simp
  have hmono : ∀ i m, i ≤ m → tlq b (W.take m) = false → tlq b (W.take i) = false := by
    intro i m him h
    cases hi : tlq b (W.take i) with
    | false => rfl
    | true =>
      have := tlq_mono b hi ((W.take m).drop i)
      rw [← take_prefix_eq W him, h] at this
      cases this
  -- before the unfinished line: within the limits
  have hlineMt : s.line < s.pos → s.line ≤ mt := by
    intro hlt
    rcases Nat.eq_zero_or_pos s.line with h0 | h0
    · omega
    have := size_le (hR1 s.line le_rfl hlt.le) (hnd s.line h0 (by omega))
    simp at this
    omega
  have hlineF : s.line < s.pos → tlq b (W.take s.line) = false := by
    intro hlt
    rw [hR2 s.line le_rfl hlt.le]
    have := hlineMt hlt
    simp
    omega
  -- the octets end a line: within the limits one octet before
  have hEnd : s.line = s.pos → 1 ≤ s.pos → s.pos - 1 ≤ mt ∧ tlq b (W.take (s.pos - 1)) = false := by
    intro hlp h1
    have ht : t = [] := by
      apply List.eq_nil_of_length_eq_zero; omega
    subst ht
    obtain ⟨ls0, l, rfl⟩ : ∃ ls0 l, ls = ls0 ++ [l] := by
      rcases List.eq_nil_or_concat ls with h0 | ⟨L, l, h1⟩
      · subst h0; simp [joinLines] at hlineJ; omega
      · exact ⟨L, l, by simpa using h1⟩
    have hl : l ≠ [] := hne l (by simp)
    have hlLF : bLF ∉ l := hsh.2.2 l (by simp)
    have hj : joinLines (ls0 ++ [l]) = joinLines ls0 ++ (l ++ [bCR]) ++ [bLF] := by
      rw [joinLines_app]; simp [joinLines, CRLF]
    have hjlen := congrArg List.length hj
    simp only [List.length_append, List.length_singleton] at hjlen
    have hq : W.take s.pos = joinLines ls0 ++ (l ++ [bCR]) ++ [bLF] := by
      rw [hsh.1, List.append_nil, hj]
    have hq1 : W.take (s.pos - 1) = joinLines ls0 ++ (l ++ [bCR]) := by
      rw [hpre _ (by omega), hq, List.take_append_of_le_length (by simp; omega),
        List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)]
    have hs1 : split (W.take (s.pos - 1)) = some (ls0, l ++ [bCR]) := by
      rw [hq1]
      have := split_append_run (joinLines ls0) (l ++ [bCR]) ls0 []
        (Http1Rfc.Lines.split_joinLines ls0 (fun x hx => hsh.2.2 x (by simp [hx])))
        (by simp [hlLF]; decide)
      simpa using this
    have hne1 : ¬ (l ++ [bCR] = [bCR]) := by
      intro h; apply hl; simpa using h
    have hsz : s.pos - 1 ≤ mt := by
      rcases Nat.eq_zero_or_pos (s.pos - 1) with h0 | h0
      · omega
      have := size_le hs1 (hnd (s.pos - 1) h0 le_rfl)
      rw [ite_f hne1] at this
      simp at this
      omega
    refine ⟨hsz, ?_⟩
    have hov0 : Http1Rfc.Lines.overLines ml false ls0 = false := by
      rw [Http1Rfc.Lines.overLines_snoc] at hov
      simp at hov
      exact hov.1
    have hlast0 := (hlast ls0 l (by rw [hsplit])).2
    rw [tr_lineOver] at hlast0
    rw [tlq_split b hs1 (fun x hx => hne x (by simp [hx])), ite_f hne1, hbt, hbl, hov0,
      lineOverS_snoc_cr _ _ _ hl, hlast0]
    simp
    omega
  -- the first octet of the unfinished line
  have hcr : ∀ i, s.line < s.pos → 1 ≤ i → i ≤ t.length →
      (t.take i = [bCR] ↔ (i = 1 ∧ octet W s.line = 13)) := by
    intro i hlt h1 h2
    obtain ⟨y, r, rfl⟩ : ∃ y r, t = y :: r := by
      cases t with
      | nil => simp at hlen; omega
      | cons y r => exact ⟨y, r, rfl⟩
    have hy : W[s.line]? = some y := by
      have e : (W.take s.pos)[s.line]? = some y := by
        rw [hsh.1, List.getElem?_append_right (by omega)]
        simp [hlineJ]
      rw [List.getElem?_take] at e
      simpa [show s.line < s.pos from hlt] using e
    rw [octet_some W _ y hy, toNat_cr]
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    cases k with
    | zero => simp
    | succ k =>
      constructor
      · intro h
        have := congrArg List.length h
        rw [List.length_take, Nat.min_eq_left h2] at this
        simp at this
      · intro h; omega
  have hsec : secAt (trLB server mt ml) W s =
      if mt + 1 ≤ s.pos then (if s.line = mt ∧ octet W s.line = 13 then mt + 2 else mt + 1)
      else Usize.max := by
    unfold secAt
    simp [hsect]
  have hover : decide (overAt (trLB server mt ml) W s ≤ j) =
      ((Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) t &&
          decide (s.line + ml + 1 ≤ j)) || decide (secAt (trLB server mt ml) W s ≤ j)) := by
    unfold overAt
    rw [hlo]
    cases Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) t <;> simp [min_le_iff]
  rw [hover, hsec]
  have hL0 : t = [] → Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) t = false := by
    intro ht; subst ht; simp [Http1Rfc.Lines.lineOverS, clean]
  by_cases hjn : j ≤ s.pos
  · by_cases hjl : j ≤ s.line ∧ j < s.pos
    · -- a prefix that ends before the unfinished line
      have hF : tlq b (W.take j) = false := by
        by_cases hlt : s.line < s.pos
        · exact hmono j s.line hjl.1 (hlineF hlt)
        · exact hmono j (s.pos - 1) (by omega) (hEnd (by omega) (by omega)).2
      have hjm : j ≤ mt := by
        by_cases hlt : s.line < s.pos
        · have := hlineMt hlt; omega
        · have := (hEnd (by omega) (by omega)).1; omega
      rw [hF]
      generalize Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) t = L
      generalize octet W s.line = o
      cases L <;> split_ifs <;> simp <;> omega
    · by_cases hlp : s.line = s.pos
      · -- the octets end a line
        have hj : j = s.pos := by omega
        subst hj
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hR2 _ (by omega) le_rfl, hL0 ht]
        simp only [hlp, Nat.sub_self, List.take_zero, List.nil_eq, List.cons_ne_self,
          ↓reduceIte, Nat.sub_zero, Bool.false_and, Bool.or_false]
        generalize octet W s.line = o
        split_ifs <;> simp <;> omega
      · -- a prefix that ends in the unfinished line
        have hlj : s.line < j := by omega
        have hlt : s.line < s.pos := by omega
        rw [hR2 j hlj.le hjn]
        have hc := hcr (j - s.line) hlt (by omega) (by omega)
        have hite : (if t.take (j - s.line) = [bCR] then 1 else 0) =
            (if j = s.line + 1 ∧ octet W s.line = 13 then 1 else 0) := by
          by_cases h : j = s.line + 1 ∧ octet W s.line = 13
          · rw [ite_t h, ite_t (hc.mpr ⟨by omega, h.2⟩)]
          · rw [ite_f h, ite_f (fun h' => h (by have := hc.mp h'; omega))]
        rw [hite]
        have hlm := hlineMt hlt
        have hsz : j < s.pos → j - (if j = s.line + 1 ∧ octet W s.line = 13 then 1 else 0) ≤ mt := by
          intro hjp
          have := size_le (hR1 j hlj.le hjn) (hnd j (by omega) (by omega))
          rw [hite, List.length_take, Nat.min_eq_left (by omega)] at this
          exact this
        generalize Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) t = L
        generalize octet W s.line = o at hsz ⊢
        clear hite hc
        cases L <;> split_ifs at hsz ⊢ <;> simp
        all_goals first
          | omega
          | (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  · -- the octet after a bare CR
    have hj' : j = s.pos + 1 := by
      rcases hK with hK | hK <;> omega
    rcases hK with hK | ⟨-, -, -, hsk, x, hx, hxl, hxc⟩
    · omega
    subst hj'
    rw [hsect] at hsk
    have htake : W.take (s.pos + 1) = W.take s.pos ++ [x] := by
      rw [List.take_add_one, hx]; rfl
    have hs : split (W.take (s.pos + 1)) = some (ls, t ++ [x]) := by
      rw [htake, split_snoc, hsplit, splitStep_other _ _ _ hxl]
    have hn1 : ¬ (t ++ [x] = [bCR]) := by
      intro h; apply hxc
      have := congrArg List.getLast? h
      simpa using this
    rw [tlq_split b hs hne, ite_f hn1, hbt]
    have hl : (W.take (s.pos + 1)).length = s.pos + 1 := by
      rw [htake]; simp; omega
    rw [hl]
    have h1 : decide (s.pos + 1 - 0 > mt) = true := by simp; omega
    rw [h1]
    generalize Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) t = L
    generalize octet W s.line = o
    cases L <;> split_ifs <;> simp <;> omega

/-- `overAt` on a scanner that looked at the octets `W.take s.pos` of a trailer
section, with nothing settled before its last octet and, when that octet ends a
line, the line not empty and within the line limit: the threshold of `tlq` over
the prefixes up to `K` octets. -/
theorem over_at_tl (W : Bytes) (s : MS) (hpos : s.pos ≤ W.length) (ls : List Bytes) (t : Bytes)
    (hsplit : split (W.take s.pos) = some (ls, t)) (hline : s.line = s.pos - t.length)
    (hph : PhaseOk t s) (hls : LsOk (trLB server mt ml) ls s)
    (hnd : NoDec (trLB server mt ml) W (s.pos - 1))
    (hlast : ∀ ls' l, split (W.take s.pos) = some (ls' ++ [l], []) →
      l ≠ [] ∧ Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls' l = false)
    (b : BodyLimits) (hbt : b.maxTrailer = mt) (hbl : b.maxFieldLine = ml)
    (K : Nat) (hK : K = s.pos ∨ (K = s.pos + 1 ∧ s.phase = .bare ∧
      (W.take s.pos).getLast? = some bCR ∧ s.sect + mt + 1 ≤ s.pos ∧
      ∃ x, W[s.pos]? = some x ∧ x ≠ bLF ∧ x ≠ bCR)) :
    ∀ j, j ≤ K → tlq b (W.take j) = decide (overAt (trLB server mt ml) W s ≤ j) := by
  sorry

end Http1TrailerOver
