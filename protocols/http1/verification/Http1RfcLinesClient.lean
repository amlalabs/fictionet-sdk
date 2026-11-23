import Http1RfcLinesServer5

/-! # The lines of a response head, in the words of the RFC spec

`Http1BridgeLinesFacts.ref` with the bounds `decoder.rs` gives the scanner for
a response head (`cltLB`: no empty line ignored, no request-line words, one
limit on the whole head, no limit on a single line), set against the head the
RFC reference reads (`headOf ch false`):

* `clt_done`: when the reference ends the head after `n` octets, those octets
  hold a complete head whose start-line and field lines are the lines the
  reference kept, and the rest follows;
* `clt_complete`: a complete head of at most `maxHeader + 1` octets is one the
  reference ends where it ends;
* `clt_unsettled_le`: octets no prefix of which settles the head are at most
  `maxHeader` long. -/

namespace Http1Rfc.Lines

open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts Http1BridgeLinesFacts

set_option autoImplicit false

/-- The bounds `decoder.rs` gives the scanner for a response head (`fn bounds`
with server false and head true); `maxLine` is the `usize::MAX` there. -/
def cltLB (lim : Limits) (maxLine : Nat) : LB :=
  ⟨true, 0, false, 0, 0, true, lim.maxHeader, true, maxLine, true⟩

@[simp] theorem clt_startLine (lim : Limits) (m : Nat) : (cltLB lim m).startLine = true := rfl
@[simp] theorem clt_empties (lim : Limits) (m : Nat) : (cltLB lim m).empties = 0 := rfl
@[simp] theorem clt_words (lim : Limits) (m : Nat) : (cltLB lim m).words = false := rfl
@[simp] theorem clt_whole (lim : Limits) (m : Nat) : (cltLB lim m).whole = true := rfl
@[simp] theorem clt_maxSection (lim : Limits) (m : Nat) : (cltLB lim m).maxSection = lim.maxHeader := rfl
@[simp] theorem clt_countsEnd (lim : Limits) (m : Nat) : (cltLB lim m).countsEnd = true := rfl
@[simp] theorem clt_maxLine (lim : Limits) (m : Nat) : (cltLB lim m).maxLine = m := rfl
@[simp] theorem clt_lfFirst (lim : Limits) (m : Nat) : (cltLB lim m).lfFirst = true := rfl

theorem skipped_clt (lim : Limits) (m : Nat) (ls : List Bytes) : skipped (cltLB lim m) ls = 0 := by
  simp [skipped]

theorem started_clt (lim : Limits) (m : Nat) (ls : List Bytes) :
    started (cltLB lim m) ls = decide (0 < ls.length) := by
  simp [started, skipped_clt]

theorem fieldLines_clt (lim : Limits) (m : Nat) (ls : List Bytes) :
    fieldLines (cltLB lim m) ls = ls.drop 1 := by
  simp [fieldLines, skipped_clt]

theorem sec_clt (lim : Limits) (m : Nat) (ls : List Bytes) : sec (cltLB lim m) ls = 0 := by
  simp [sec, skipped_clt, off]

theorem size_clt (lim : Limits) (m : Nat) (ls : List Bytes) (t : Bytes) :
    size (cltLB lim m) ls t = off ls ls.length + t.length := by
  simp [size, sec_clt]

/-! ## Octets no prefix of which settles the head -/

/-- What holds of octets no prefix of which settles a response head: they cut
into lines, every field line is not empty, and they are within the limit. -/
def ClSt (lim : Limits) (q : Bytes) : Prop :=
  ∃ ls t, split q = some (ls, t) ∧ (∀ l ∈ ls.drop 1, l ≠ []) ∧ q.length ≤ lim.maxHeader

theorem clst_nil (lim : Limits) : ClSt lim [] :=
  ⟨[], [], split_nil, by simp, by simp⟩

theorem closeVerdict_clt_none (lim : Limits) (m : Nat) (ls0 : List Bytes) (l : Bytes) (n : Nat)
    (h : closeVerdict (cltLB lim m) ls0 l n = none) :
    (0 < ls0.length → l ≠ []) ∧ size (cltLB lim m) (ls0 ++ [l]) [] ≤ lim.maxHeader := by
  unfold closeVerdict at h
  rw [started_clt, started_clt] at h
  by_cases hp : 0 < ls0.length
  · simp only [hp, decide_true, ↓reduceIte] at h
    by_cases he : l.isEmpty = true
    · simp [he] at h
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ho : lineOver (cltLB lim m) ls0 l = true
      · simp [ho] at h
      · simp only [ho, Bool.false_eq_true, ↓reduceIte, clt_maxSection] at h
        by_cases hz : size (cltLB lim m) (ls0 ++ [l]) [] > lim.maxHeader
        · simp [hz] at h
        · refine ⟨fun _ e => he (by simp [e]), by omega⟩
  · have h0 : ls0.length = 0 := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append,
      List.length_singleton, h0, Nat.zero_add, Nat.zero_lt_one, decide_true, Bool.not_true,
      clt_words, clt_maxSection] at h
    by_cases hz : size (cltLB lim m) (ls0 ++ [l]) [] > lim.maxHeader
    · simp [hz] at h
    · exact ⟨fun h' => absurd h' hp, by omega⟩

theorem clst_snoc (lim : Limits) (m : Nat) (q : Bytes) (x : Byte) (h : ClSt lim q)
    (hv : verdictAt (cltLB lim m) (q ++ [x]) = none) : ClSt lim (q ++ [x]) := by
  obtain ⟨ls, t, hsp, hfl, hq⟩ := h
  by_cases hx : x = bLF
  · subst hx
    by_cases hc : t.getLast? = some bCR
    · rw [verdictAt_crlf _ q ls t hsp hc] at hv
      have hsp' : split (q ++ [bLF]) = some (ls ++ [t.dropLast], []) := by
        rw [split_snoc, hsp, splitStep_crlf _ _ hc]
      obtain ⟨hne, hsz⟩ := closeVerdict_clt_none lim m ls t.dropLast _ hv
      have hlen : (q ++ [bLF]).length = size (cltLB lim m) (ls ++ [t.dropLast]) [] := by
        rw [size_clt]
        simp only [List.length_append, List.length_singleton, List.length_nil, Nat.add_zero]
        rw [off_snoc_length, split_length q ls t hsp]
        have : t.dropLast.length + 1 = t.length := by
          obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hc; simp
        omega
      refine ⟨_, _, hsp', ?_, by omega⟩
      cases ls with
      | nil => simp
      | cons l0 ls =>
        intro l hl
        simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.mem_append,
          List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact hfl l (by simpa using hl)
        · exact hne (by simp)
    · rw [verdictAt_bare _ q ls t hsp hc] at hv
      cases hv
  · rw [verdictAt_other _ q x ls t hsp hx] at hv
    refine ⟨ls, t ++ [x], by rw [split_snoc, hsp, splitStep_other _ _ _ hx], hfl, ?_⟩
    have hlen := split_length q ls t hsp
    unfold openVerdict at hv
    simp only [clt_whole, Bool.or_true, ↓reduceIte, size_clt, clt_maxSection] at hv
    split at hv
    · cases hv
    · rename_i hz
      simp at hz ⊢; omega

theorem clst_take (lim : Limits) (m : Nat) (w : Bytes) : ∀ n, n ≤ w.length →
    NoDec (cltLB lim m) w n → ClSt lim (w.take n)
  | 0, _, _ => by simpa using clst_nil lim
  | n + 1, hn, hd => by
    have ih := clst_take lim m w n (by omega) (fun k h1 h2 => hd k h1 (by omega))
    rw [take_succ_eq w n (by omega)]
    exact clst_snoc lim m _ _ ih (by
      have := hd (n + 1) (by omega) (Nat.le_refl _)
      rwa [take_succ_eq w n (by omega)] at this)

/-- Octets no prefix of which settles a response head are at most `maxHeader`
long. -/
theorem clt_unsettled_le (lim : Limits) (m : Nat) (w : Bytes) (n : Nat) (hn : n ≤ w.length)
    (hd : NoDec (cltLB lim m) w n) : n ≤ lim.maxHeader := by
  obtain ⟨-, -, -, -, h⟩ := clst_take lim m w n hn hd
  simp at h
  omega

/-! ## The end of a response head -/

theorem headOf_client (ch : Choices) (h0 : ch.emptyLinesBeforeResponse = 0) (w : Bytes) :
    headOf ch false w = scanHead w := by
  simp [headOf, Choices.emptyLinesBefore, h0, dropEmptyLines]

/-- The reference ends a response head after `n` octets: those are the octets
it read, they hold a complete head whose start-line and field lines are the
lines it kept, and the rest of `w` follows. -/
theorem clt_done (lim : Limits) (m : Nat) (ch : Choices) (h0 : ch.emptyLinesBeforeResponse = 0)
    (w : Bytes) (n : Nat) (h : (ref (cltLB lim m) w).out = .done n) :
    n ≤ w.length ∧ settledAt (cltLB lim m) w = n ∧
      ∃ o st, (ref (cltLB lim m) w).start = some (o, st) ∧
        headOf ch false w = .complete st ((ref (cltLB lim m) w).fields.map Prod.snd) (w.drop n) := by
  cases hf : first (cltLB lim m) w with
  | none =>
    rw [ref_none hf] at h
    rcases endVerdict_cases (cltLB lim m) w with e | e <;> rw [e] at h <;> cases h
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ref_some hf] at h ⊢
    simp only at h ⊢
    subst h
    rw [settledAt_some hf]
    obtain ⟨h1, h2, h3, h4⟩ := (first_some_iff _ w k _).mp hf
    have hk1 : k - 1 + 1 = k := by omega
    have ht := take_succ_eq w (k - 1) (by omega)
    rw [hk1] at ht
    generalize hq : w.take (k - 1) = q at ht
    generalize hx : w[k - 1]'(by omega) = x at ht
    have hcl := clst_take lim m w (k - 1) (by omega) (fun i hi1 hi2 => h4 i hi1 (by omega))
    rw [hq] at hcl
    obtain ⟨ls, t, hsp, hfl, -⟩ := hcl
    have hql : q.length + 1 = k := by
      have := congrArg List.length ht
      simp at this; omega
    rw [ht] at h3
    -- only an empty line, after the start-line, ends a head
    by_cases hxl : x = bLF
    · subst hxl
      by_cases hc : t.getLast? = some bCR
      · rw [verdictAt_crlf _ q ls t hsp hc] at h3
        unfold closeVerdict at h3
        rw [started_clt] at h3
        by_cases hp : 0 < ls.length
        · simp only [hp, decide_true, ↓reduceIte] at h3
          by_cases he : t.dropLast.isEmpty = true
          · simp only [he, ↓reduceIte, clt_whole, Bool.not_true, Bool.false_and, Bool.false_eq_true,
              Option.some.injEq, Out.done.injEq] at h3
            have htc : t = [bCR] := by
              obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hc
              simp only [List.dropLast_concat, List.isEmpty_iff] at he
              subst he; rfl
            subst htc
            have hsp2 : split (q ++ [bLF]) = some (ls ++ [[]], []) := by
              rw [split_snoc, hsp, splitStep_crlf _ _ (by simp)]
              rfl
            obtain ⟨hqe, -, hlf⟩ := split_shape q ls [bCR] hsp
            obtain ⟨st, fls, rfl⟩ : ∃ st fls, ls = st :: fls := by
              cases ls with
              | nil => simp at hp
              | cons st fls => exact ⟨st, fls, rfl⟩
            have hg : GoodLines fls := fun l hl =>
              ⟨hfl l (by simpa using hl), hlf l (List.mem_cons_of_mem _ hl)⟩
            have hst : bLF ∉ st := hlf st (by simp)
            have hc0 : headOf ch false (q ++ [bLF]) = .complete st fls [] := by
              rw [headOf_client ch h0, scanHead_complete_iff]
              refine ⟨hst, hg, ?_⟩
              rw [hqe, joinLines_cons]
              simp
            have hw : w = (q ++ [bLF]) ++ w.drop k := by
              rw [← ht, List.take_append_drop]
            have hn : n = k := by omega
            subst hn
            rw [ht]
            refine ⟨h2, rfl, 0, st, ?_, ?_⟩
            · rw [linesAt_done (cltLB lim m) hsp2 (by rw [started_clt]; simp)
                (Or.inl ⟨_, rfl⟩)]
              simp [placed, started_clt, skipped_clt, off]
            · rw [linesAt_done (cltLB lim m) hsp2 (by rw [started_clt]; simp) (Or.inl ⟨_, rfl⟩),
                placed_fields, fieldLines_clt]
              have := headOf_complete_append ch false (q ++ [bLF]) (w.drop n) st fls [] hc0
              rw [← hw, List.nil_append] at this
              simpa using this
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at h3
            split at h3
            · cases h3
            · split at h3 <;> cases h3
        · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, clt_words] at h3
          split at h3
          · cases h3
          · split at h3 <;> cases h3
      · rw [verdictAt_bare _ q ls t hsp hc] at h3
        simp only [Option.some.injEq] at h3
        unfold bareVerdict at h3
        revert h3
        split
        · split <;> simp
        · split <;> simp
    · rw [verdictAt_other _ q x ls t hsp hxl] at h3
      unfold openVerdict at h3
      revert h3
      split
      · split <;> simp
      · split
        · cases flaw _ _ <;> simp
        · simp

/-! ## A complete response head is one the reference ends where it ends -/

theorem split_joinLines : ∀ (ls : List Bytes), (∀ l ∈ ls, bLF ∉ l) →
    split (joinLines ls) = some (ls, [])
  | ls, h => by
    induction ls using snoc_ind with
    | h0 => rfl
    | h1 ls l ih =>
      have hl : bLF ∉ l := h l (by simp)
      have ih' := ih (fun x hx => h x (by simp [hx]))
      have hj : joinLines (ls ++ [l]) = (joinLines ls ++ (l ++ [bCR])) ++ [bLF] := by
        rw [joinLines_app]; simp [joinLines, CRLF]
      rw [hj, split_snoc, split_append_run _ _ _ _ ih' (by simp [hl]; decide),
        List.nil_append, splitStep_crlf _ _ (by simp)]
      simp

theorem split_prefix_lines {P u : Bytes} {ls1 ls2 : List Bytes} {t1 t2 : Bytes}
    (h1 : split P = some (ls1, t1)) (h2 : split (P ++ u) = some (ls2, t2)) : ls1 <+: ls2 := by
  induction u using snoc_ind generalizing ls2 t2 with
  | h0 =>
    rw [List.append_nil, h1] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    rw [h2.1]
    exact List.prefix_refl _
  | h1 u x ih =>
    rw [← List.append_assoc, split_snoc] at h2
    cases hs : split (P ++ u) with
    | none => rw [hs] at h2; cases h2
    | some p =>
      obtain ⟨ls, t⟩ := p
      have := ih hs
      rw [hs] at h2
      by_cases hx : x = bLF
      · subst hx
        by_cases hc : t.getLast? = some bCR
        · rw [splitStep_crlf _ _ hc] at h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          rw [← h2.1]
          exact this.trans (List.prefix_append _ _)
        · rw [splitStep_bare _ _ hc] at h2; cases h2
      · rw [splitStep_other _ _ _ hx] at h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        rw [← h2.1]
        exact this

/-- A complete response head of at most `maxHeader + 1` octets, with field
lines within `m`, is one the reference ends where it ends. -/
theorem clt_complete (lim : Limits) (m : Nat) (ch : Choices) (h0 : ch.emptyLinesBeforeResponse = 0)
    (w st : Bytes) (fls : List Bytes) (ah : Bytes)
    (hc : headOf ch false w = .complete st fls ah)
    (hL : w.length - ah.length ≤ lim.maxHeader + 1) (hm : lim.maxHeader + 1 ≤ m) :
    (ref (cltLB lim m) w).out = .done (w.length - ah.length) := by
  rw [headOf_client ch h0, scanHead_complete_iff] at hc
  obtain ⟨hst, hg, hw⟩ := hc
  -- the head is the lines of the start-line, the field lines and the empty line
  obtain ⟨LS, hLS⟩ : ∃ LS : List Bytes, LS = st :: fls ++ [[]] := ⟨_, rfl⟩
  have hnolf : ∀ l ∈ LS, bLF ∉ l := by
    intro l hl
    rw [hLS] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hst
    · rcases List.mem_append.mp hl with hl | hl
      · exact (hg l hl).2
      · rw [List.mem_singleton] at hl; subst hl; simp
  have hH : joinLines LS = st ++ bCR :: bLF :: (joinLines fls ++ [bCR, bLF]) := by
    rw [hLS, List.cons_append, joinLines_cons, joinLines_app]
    simp [joinLines, CRLF]
  have hwH : w = joinLines LS ++ ah := by rw [hw, hH]; simp
  generalize hLv : w.length - ah.length = L at hL ⊢
  have hHL : (joinLines LS).length = L := by rw [← hLv, hwH]; simp
  have hspH := split_joinLines LS hnolf
  have htake : ∀ k, k ≤ L → w.take k = (joinLines LS).take k := by
    intro k hk
    rw [hwH, List.take_append_of_le_length (by omega)]
  -- the head's last octet settles it
  have hL1 : 1 ≤ L := by rw [← hHL, hH]; simp; omega
  have hlast : verdictAt (cltLB lim m) (w.take L) = some (.done L) := by
    rw [htake L (Nat.le_refl _), ← hHL, List.take_length]
    have hq : joinLines LS = (joinLines (st :: fls) ++ [bCR]) ++ [bLF] := by
      rw [hLS, joinLines_app]; simp [joinLines, CRLF]
    have hnolf' : ∀ l ∈ st :: fls, bLF ∉ l := fun l hl =>
      hnolf l (by simp only [hLS]; exact List.mem_append_left _ hl)
    have hsq := split_append_run _ [bCR] _ _ (split_joinLines (st :: fls) hnolf') (by decide)
    rw [hq, verdictAt_crlf _ _ _ _ hsq (by simp)]
    unfold closeVerdict
    rw [started_clt]
    simp [hHL] at *
  -- no octet before it does
  have hnd : NoDec (cltLB lim m) w (L - 1) := by
    intro k hk1 hk2
    rw [htake k (by omega)]
    generalize hP : (joinLines LS).take k = P
    have hPl : P.length = k := by rw [← hP, List.length_take]; omega
    have hPH : P ++ (joinLines LS).drop k = joinLines LS := by rw [← hP, List.take_append_drop]
    have hspP : ∃ ls' t', split P = some (ls', t') := by
      cases hs : split P with
      | none =>
        have := split_append_none P ((joinLines LS).drop k) hs
        rw [hPH, hspH] at this
        cases this
      | some p => exact ⟨p.1, p.2, rfl⟩
    obtain ⟨ls', t', hsp⟩ := hspP
    have hpre := split_prefix_lines hsp (by rw [hPH]; exact hspH)
    obtain ⟨hPe, -, -⟩ := split_shape P ls' t' hsp
    have hsz : off ls' ls'.length + t'.length = k := by
      rw [← hPl, split_length P ls' t' hsp]
    unfold verdictAt
    rw [hsp]
    simp only
    split
    · -- the last octet ends a line
      rename_i hcl
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hcl
      obtain ⟨rfl, hne⟩ := hcl
      obtain ⟨ls0, l, rfl⟩ : ∃ ls0 l, ls' = ls0 ++ [l] := ⟨ls'.dropLast, ls'.getLast hne,
        (List.dropLast_concat_getLast hne).symm⟩
      simp only [List.dropLast_concat, List.getLast!_eq_getLast?_getD, List.getLast?_concat,
        Option.getD_some]
      have hsz' : size (cltLB lim m) (ls0 ++ [l]) [] = k := by
        rw [size_clt]; simp only [List.length_nil, Nat.add_zero] at hsz ⊢; exact hsz
      have hlL : l.length ≤ L := by
        rw [← hHL]
        have hm : l ∈ LS := hpre.subset (by simp)
        have := split_length (joinLines LS) LS [] hspH
        rw [off_length_eq] at this
        -- a line of the head is no longer than the head
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        have h1 : (joinLines LS).length = (joinLines (LS.take i)).length +
            (joinLines (LS.drop i)).length := by
          conv => lhs; rw [← List.take_append_drop i LS]
          rw [joinLines_app, List.length_append]
        rw [List.drop_eq_getElem_cons hi, joinLines_cons] at h1
        simp at h1
        omega
      unfold closeVerdict
      rw [started_clt, started_clt]
      by_cases hp : 0 < ls0.length
      · simp only [hp, decide_true, ↓reduceIte]
        by_cases he : l.isEmpty = true
        · exfalso
          have hl0 : l = [] := by simpa using he
          subst hl0
          -- an empty line among the head's lines is its last
          obtain ⟨u, hu⟩ := hpre
          by_cases hun : u = []
          · subst hun
            simp only [List.append_nil] at hu
            have : P = joinLines LS := by rw [hPe, hu]; simp
            rw [← hPl, this, hHL] at hk2
            omega
          · have hidx : (ls0 ++ [[]]).length - 1 < fls.length + 1 := by
              have hlen := congrArg List.length hu
              rw [hLS] at hlen
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen
              have hu1 : u.length ≥ 1 := by
                cases u with
                | nil => exact absurd rfl hun
                | cons _ _ => simp
              simp only [List.length_append, List.length_singleton]
              omega
            have hget : LS[(ls0 ++ [[]]).length - 1]? = some [] := by
              rw [← hu, List.getElem?_append_left (by simp)]
              simp
            rw [hLS] at hget
            have hi1 : 1 ≤ (ls0 ++ [[]]).length - 1 := by simp; omega
            rw [List.getElem?_append_left (by simp only [List.length_cons]; exact hidx)] at hget
            obtain ⟨j, hj⟩ : ∃ j, (ls0 ++ [[]]).length - 1 = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
              (by omega)).symm⟩
            rw [hj, List.getElem?_cons_succ] at hget
            exact (hg [] (List.mem_of_getElem? hget)).1 rfl
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          have hlo : lineOver (cltLB lim m) ls0 l = false := by
            unfold lineOver clean
            have h := takeWhile_length_le (fun x => x != bCR) l
            simp only [clt_maxLine]
            rw [Bool.and_eq_false_iff]
            left
            simp only [decide_eq_false_iff_not, gt_iff_lt, Nat.not_lt]
            omega
          simp only [hlo, Bool.false_eq_true, ↓reduceIte, clt_maxSection, hsz']
          simp only [gt_iff_lt, ite_eq_right_iff, reduceCtorEq, imp_false, Nat.not_lt]
          omega
      · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_append,
          List.length_singleton, clt_words, clt_maxSection, hsz']
        simp only [show 0 < ls0.length + 1 by omega, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        simp only [gt_iff_lt, ite_eq_right_iff, reduceCtorEq, imp_false, Nat.not_lt]
        omega
    · -- within a line
      unfold openVerdict
      simp only [clt_whole, Bool.or_true, ↓reduceIte, size_clt, clt_maxSection, hsz]
      simp only [gt_iff_lt, ite_eq_right_iff, reduceCtorEq, imp_false, Nat.not_lt]
      omega
  have hf : first (cltLB lim m) w = some (L, .done L) := by
    have := first_of_noDec (cltLB lim m) w (L - 1) (.done L) hnd (by rw [hwH]; simp; omega)
      (by rw [show L - 1 + 1 = L by omega]; exact hlast)
    rwa [show L - 1 + 1 = L by omega] at this
  rw [ref_some hf]

end Http1Rfc.Lines
