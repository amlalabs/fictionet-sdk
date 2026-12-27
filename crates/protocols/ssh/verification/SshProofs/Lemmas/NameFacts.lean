import SshWire

import SshWire.Theorems
/-! # Names: facts about the spec

Spec-only facts used by the proofs of the name checks of
`crates/protocols/ssh/src/ssh.rs` (`SshCodec.lean`). This file imports no
translation.

`nrun` reads a name octet by octet the way `name_octet` does; `nameOk` is
whether what it reads is a whole name (`name_whole`). `nameOk_eq` says this
is exactly `validAlgName` (RFC 4251 section 6) on a name without a comma, and
`namesLoop_one` and `namesLoop_list` lift it to what the loop of
`check_names` reads: one name, or a comma-separated list of them. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SshNameFacts

open Ssh Ssh.WireProps

/-! ## Lists -/

theorem exists_first {α : Type} [DecidableEq α] (a : α) (l : List α) (h : a ∈ l) :
    ∃ x y, l = x ++ a :: y ∧ a ∉ x := by
  induction l with
  | nil => simp at h
  | cons b r ih =>
    by_cases hb : b = a
    · exact ⟨[], r, by simp [hb], by simp⟩
    · have hr : a ∈ r := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e.symm hb
        · exact e
      obtain ⟨x, y, hxy, hx⟩ := ih hr
      exact ⟨b :: x, y, by simp [hxy], by simp [Ne.symm hb, hx]⟩

theorem splitOnByte_two (sep : UInt8) (q : Bytes) (h : sep ∈ q) :
    ∃ a b rest, splitOnByte sep q = a :: b :: rest := by
  obtain ⟨x, y, rfl, hx⟩ := exists_first sep q h
  rw [splitOnByte_sep sep x y hx]
  cases hs : splitOnByte sep y with
  | nil => exact absurd hs (splitOnByte_ne_nil sep y)
  | cons b rest => exact ⟨x, b, rest, rfl⟩

/-- The labels of a byte string and the separators between them take its
length plus one. -/
theorem splitOnByte_sum (sep : UInt8) (d : Bytes) :
    ((splitOnByte sep d).map (fun l => l.length + 1)).sum = d.length + 1 := by
  induction d with
  | nil => rfl
  | cons b r ih =>
    simp only [splitOnByte]
    by_cases hb : b = sep
    · rw [ite_pos' hb]
      simp only [List.map_cons, List.length_nil, List.sum_cons, List.length_cons]
      omega
    · rw [ite_neg' hb]
      cases hs : splitOnByte sep r with
      | nil => exact absurd hs (splitOnByte_ne_nil sep r)
      | cons x xs =>
        rw [hs] at ih
        simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
        omega

/-! ## Octets -/

/-- An ASCII letter or digit. -/
def alnum (c : UInt8) : Bool := isAlpha c || isDigit c

theorem alnum_46 : alnum 46 = false := by decide
theorem alnum_45 : alnum 45 = false := by decide
theorem alnum_64 : alnum 64 = false := by decide

theorem visible_guard (c : UInt8) (hc : isVisible c = true) : ¬ (c < 33 ∨ 126 < c) := by
  simp only [isVisible, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hc
  rw [UInt8.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt]
  have e1 : (33 : UInt8).toNat = 33 := rfl
  have e2 : (126 : UInt8).toNat = 126 := rfl
  omega

theorem guard_visible (c : UInt8) (hc : ¬ (c < 33 ∨ 126 < c)) : isVisible c = true := by
  simp only [isVisible, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  rw [UInt8.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt] at hc
  have e1 : (33 : UInt8).toNat = 33 := rfl
  have e2 : (126 : UInt8).toNat = 126 := rfl
  omega

/-! ## The domain after the at-sign -/

/-- What the domain part carries: the octets of the label being read, and
the last octet. -/
structure DSt where
  label : Nat
  last : UInt8

def dstep (d : DSt) (c : UInt8) : Option DSt :=
  if c = 46 then
    if d.label = 0 ∨ alnum d.last = false then none else some ⟨0, c⟩
  else if alnum c = true ∨ (c = 45 ∧ 0 < d.label) then some ⟨d.label + 1, c⟩
  else none

def drun : DSt → Bytes → Option DSt
  | d, [] => some d
  | d, c :: r => (dstep d c).bind (fun d' => drun d' r)

def dwhole (d : DSt) : Bool :=
  (decide (0 < d.label) && alnum d.last) || (decide (d.label = 0) && d.last == 46)

def dOk (p : UInt8) (q : Bytes) : Bool := ((drun ⟨0, p⟩ q).map dwhole).getD false

/-- The first octet of a label is a letter or digit, and every octet a
letter, digit or hyphen. -/
def labOk (L : Bytes) : Bool :=
  (match L.head? with | some c => alnum c | none => false) && L.all (fun c => alnum c || c == 45)

theorem drun_append (d : DSt) (x y : Bytes) :
    drun d (x ++ y) = (drun d x).bind (fun t => drun t y) := by
  induction x generalizing d with
  | nil => rfl
  | cons c r ih =>
    simp only [List.cons_append, drun]
    cases dstep d c with
    | none => rfl
    | some d' => exact ih d'

/-- An octet that is no letter, digit, hyphen or dot stops the domain. -/
theorem drun_bad (d : DSt) (q : Bytes) (c : UInt8) (hc : c ∈ q) (h46 : c ≠ 46) (h45 : c ≠ 45)
    (ha : alnum c = false) : drun d q = none := by
  induction q generalizing d with
  | nil => simp at hc
  | cons b r ih =>
    simp only [drun]
    rcases List.mem_cons.mp hc with e | hr
    · subst e
      have : dstep d c = none := by
        unfold dstep
        rw [ite_neg' h46, ite_neg' (by simp [ha, h45])]
      rw [this]; rfl
    · cases dstep d b with
      | none => rfl
      | some d' => exact ih d' hr

/-- Inside a label, after its first octet: letters, digits and hyphens. -/
theorem drun_inside (d : DSt) (L : Bytes) (h46 : (46 : UInt8) ∉ L) (hpos : 0 < d.label) :
    drun d L = if L.all (fun c => alnum c || c == 45) then
      some ⟨d.label + L.length, (d.last :: L).getLast (List.cons_ne_nil _ _)⟩ else none := by
  induction L generalizing d with
  | nil => simp [drun]
  | cons c r ih =>
    simp only [List.mem_cons, not_or] at h46
    have hc : c ≠ 46 := Ne.symm h46.1
    simp only [drun]
    by_cases hok : (alnum c || c == 45) = true
    · have hstep : dstep d c = some ⟨d.label + 1, c⟩ := by
        unfold dstep
        rw [ite_neg' hc]
        rw [ite_pos' (by
          simp only [Bool.or_eq_true, beq_iff_eq] at hok
          rcases hok with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hpos⟩)]
      rw [hstep, Option.bind_some, ih ⟨d.label + 1, c⟩ h46.2 (by simp)]
      by_cases hr : (r.all fun c => alnum c || c == 45) = true
      · have hall : ((c :: r).all fun c => alnum c || c == 45) = true := by
          simp only [List.all_cons, hok, hr, Bool.and_self]
        rw [ite_pos' hr, ite_pos' hall]
        simp only [Option.some.injEq, DSt.mk.injEq, List.length_cons]
        refine ⟨by omega, ?_⟩
        rw [List.getLast_cons (List.cons_ne_nil _ _)]
      · have hall : ¬ ((c :: r).all fun c => alnum c || c == 45) = true := by
          simp only [List.all_cons, hok, Bool.true_and]; exact hr
        rw [ite_neg' hr, ite_neg' hall]
    · have hstep : dstep d c = none := by
        unfold dstep
        rw [ite_neg' hc]
        rw [ite_neg' (by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hok
          rintro (h | ⟨h, -⟩)
          · exact hok.1 h
          · exact hok.2 h)]
      have hall : ¬ ((c :: r).all fun c => alnum c || c == 45) = true := by
        simp only [List.all_cons, Bool.and_eq_true, not_and]; intro h; exact absurd h hok
      rw [hstep, ite_neg' hall]
      rfl

/-- A label from its start, after an octet that is no letter or digit. -/
theorem drun_label (p : UInt8) (L : Bytes) (h46 : (46 : UInt8) ∉ L) (hL : L ≠ []) :
    drun ⟨0, p⟩ L = if labOk L then some ⟨L.length, L.getLast hL⟩ else none := by
  cases L with
  | nil => exact absurd rfl hL
  | cons c r =>
    simp only [List.mem_cons, not_or] at h46
    have hc : c ≠ 46 := Ne.symm h46.1
    simp only [drun]
    by_cases ha : alnum c = true
    · have hstep : dstep ⟨0, p⟩ c = some ⟨1, c⟩ := by
        unfold dstep
        rw [ite_neg' hc, ite_pos' (Or.inl ha)]
      rw [hstep, Option.bind_some, drun_inside ⟨1, c⟩ r h46.2 (by simp)]
      have hlab : labOk (c :: r) = (r.all fun c => alnum c || c == 45) := by
        simp [labOk, ha]
      rw [hlab]
      by_cases hr : (r.all fun c => alnum c || c == 45) = true
      · rw [ite_pos' hr, ite_pos' hr]
        simp only [Option.some.injEq, DSt.mk.injEq, List.length_cons]
        constructor
        · omega
        · trivial
      · rw [ite_neg' hr, ite_neg' hr]
    · have hstep : dstep ⟨0, p⟩ c = none := by
        unfold dstep
        rw [ite_neg' hc, ite_neg' (by simp [ha])]
      have hlab : ¬ labOk (c :: r) = true := by
        simp only [Bool.not_eq_true] at ha
        simp [labOk, ha]
      rw [hstep, ite_neg' hlab]
      rfl

/-- A label's rules (RFC 1123 section 2.1) on a label the domain check
read, when it is at most 63 octets. -/
theorem label_valid (L : Bytes) (hL : L ≠ []) (h63 : L.length ≤ 63) :
    (labOk L && alnum (L.getLast hL)) = validHostLabel L := by
  unfold validHostLabel labOk
  have h1 : 1 ≤ L.length := List.length_pos_iff.mpr hL
  rw [List.getLast?_eq_some_getLast hL]
  cases hh : L.head? with
  | none => exact absurd (List.head?_eq_none_iff.mp hh) hL
  | some c =>
    rw [Bool.eq_iff_iff]
    simp only [alnum, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, h1, h63, true_and]
    constructor
    · rintro ⟨⟨hc, hall⟩, hl⟩
      exact ⟨⟨hc, hl⟩, fun x hx => (hall x hx).elim (fun h => Or.inl h) (fun h => Or.inr h)⟩
    · rintro ⟨⟨hc, hl⟩, hall⟩
      exact ⟨⟨hc, fun x hx => (hall x hx).elim (fun h => Or.inl h) (fun h => Or.inr h)⟩, hl⟩

/-- The domain a name has after its at-sign, as `validFqdn` reads it. -/
def body (q : Bytes) : Bytes := if q.getLast? = some 46 then q.dropLast else q

/-- `validFqdn` without its length bound, which every name meets. -/
def vf (q : Bytes) : Bool := (splitOnByte 46 (body q)).all validHostLabel

theorem validFqdn_vf (q : Bytes) (h : q.length ≤ 253) : validFqdn q = vf q := by
  unfold validFqdn vf
  have hsum := splitOnByte_sum 46 (body q)
  have hb : (body q).length ≤ q.length := by
    unfold body; split <;> simp
  have hle : ((splitOnByte 46 (body q)).map (fun l => l.length + 1)).sum + 1 ≤ 255 := by
    rw [hsum]; omega
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    exact h.1.2
  · intro h
    have hne : (body q).isEmpty = false := by
      cases he : (body q).isEmpty
      · rfl
      · have : body q = [] := List.isEmpty_iff.mp he
        rw [this] at h; simp [splitOnByte, validHostLabel] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hne' : (body q).isEmpty = false := hne
    exact ⟨⟨by unfold body at hne'; simpa using hne', h⟩, hle⟩

theorem vf_nodot (q : Bytes) (h46 : (46 : UInt8) ∉ q) : vf q = validHostLabel q := by
  have hbody : body q = q := by
    unfold body
    split
    · rename_i e; exact absurd (List.mem_of_getLast? e) h46
    · rfl
  unfold vf; rw [hbody, splitOnByte_noSep 46 q h46]; simp

theorem vf_dot (L r : Bytes) (hL : (46 : UInt8) ∉ L) :
    vf (L ++ 46 :: r) = (validHostLabel L && (r.isEmpty || vf r)) := by
  unfold vf
  cases r with
  | nil =>
    have : body (L ++ [46]) = L := by
      unfold body; simp
    rw [this, splitOnByte_noSep 46 L hL]; simp
  | cons c r' =>
    have hsplit : L ++ 46 :: c :: r' = (L ++ [46]) ++ (c :: r') := by simp
    have hlast : (L ++ 46 :: c :: r').getLast? = (c :: r').getLast? := by
      rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    have hbody : body (L ++ 46 :: c :: r') = L ++ 46 :: body (c :: r') := by
      unfold body
      rw [hlast]
      split
      · rw [hsplit, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
      · rfl
    rw [hbody, splitOnByte_sep 46 L _ hL]
    simp

/-- The domain check is `vf`, the domain rules: after the at-sign `p = 64`,
or after the dot that ends a label, where nothing more is also whole. -/
theorem dOk_eq (p : UInt8) (hp : p = 64 ∨ p = 46) (q : Bytes) (hq : q.length ≤ 63) :
    dOk p q = ((decide (p = 46) && q.isEmpty) || vf q) := by
  generalize hk : q.length = k
  induction k using Nat.strong_induction_on generalizing p q with
  | _ k ih =>
  by_cases h46 : (46 : UInt8) ∈ q
  · obtain ⟨L, r, rfl, hL⟩ := exists_first 46 q h46
    have hne : (L ++ 46 :: r).isEmpty = false := by simp
    rw [vf_dot L r hL, hne, Bool.and_false, Bool.false_or]
    unfold dOk
    rw [drun_append]
    by_cases hLe : L = []
    · subst hLe
      have : dstep ⟨0, p⟩ 46 = none := by unfold dstep; simp
      simp only [drun, Option.bind_some, this, Option.bind_none, Option.map_none,
        Option.getD_none]
      simp [validHostLabel]
    · have hLlen : L.length ≤ 63 := by
        simp only [List.length_append, List.length_cons] at hq; omega
      rw [drun_label p L hL hLe, ← label_valid L hLe hLlen]
      by_cases hlab : labOk L = true
      · rw [ite_pos' hlab, Option.bind_some, hlab, Bool.true_and]
        simp only [drun]
        by_cases ha : alnum (L.getLast hLe) = true
        · have hpos : L.length ≠ 0 := fun e => hLe (List.length_eq_zero_iff.mp e)
          have hst : dstep ⟨L.length, L.getLast hLe⟩ 46 = some ⟨0, 46⟩ := by
            unfold dstep
            simp [hpos, ha]
          rw [hst, Option.bind_some, ha, Bool.true_and]
          have hrk : r.length < k := by
            simp only [List.length_append, List.length_cons] at hk; omega
          have := ih r.length hrk 46 (Or.inr rfl) r (by
            simp only [List.length_append, List.length_cons] at hq; omega) rfl
          unfold dOk at this
          rw [this]
          simp
        · have hst : dstep ⟨L.length, L.getLast hLe⟩ 46 = none := by
            unfold dstep
            simp only [Bool.not_eq_true] at ha
            simp [ha]
          simp only [Bool.not_eq_true] at ha
          rw [hst, ha]
          simp
      · rw [ite_neg' hlab]
        simp only [Bool.not_eq_true] at hlab
        simp [hlab]
  · rw [vf_nodot q h46]
    unfold dOk
    by_cases hqe : q = []
    · subst hqe
      simp only [drun, Option.map_some, Option.getD_some, dwhole]
      rcases hp with rfl | rfl <;> simp [validHostLabel]
    · rw [drun_label p q h46 hqe, ← label_valid q hqe (by omega)]
      have hpos : 0 < q.length := List.length_pos_iff.mpr hqe
      have hqe' : q.isEmpty = false := by simp [hqe]
      rw [hqe', Bool.and_false, Bool.false_or]
      by_cases hlab : labOk q = true
      · rw [ite_pos' hlab, hlab, Bool.true_and]
        simp [dwhole, hpos, hqe]
      · rw [ite_neg' hlab]
        simp only [Bool.not_eq_true] at hlab
        simp [hlab]

/-! ## Reading a name -/

/-- What a name check carries from one octet to the next: the octets read,
whether the at-sign was read, the octets of the domain label being read,
and the last octet. -/
structure NSt where
  len : Nat
  dom : Bool
  label : Nat
  last : UInt8

def nstart : NSt := ⟨0, false, 0, 0⟩

/-- One octet of a name (not a comma). -/
def nstep (s : NSt) (c : UInt8) : Option NSt :=
  if c < 33 ∨ 126 < c ∨ 64 ≤ s.len then none
  else if s.dom = false then some ⟨s.len + 1, c == 64, 0, c⟩
  else (dstep ⟨s.label, s.last⟩ c).map (fun d => ⟨s.len + 1, true, d.label, d.last⟩)

/-- A whole name: not empty, and a domain that ends in a label, or in the
dot after one. -/
def nwhole (s : NSt) : Bool :=
  decide (0 < s.len) && (!s.dom || dwhole ⟨s.label, s.last⟩)

def nrun : NSt → Bytes → Option NSt
  | s, [] => some s
  | s, c :: r => (nstep s c).bind (fun s' => nrun s' r)

def nameOk (n : Bytes) : Bool := ((nrun nstart n).map nwhole).getD false

theorem nrun_append (s : NSt) (x y : Bytes) :
    nrun s (x ++ y) = (nrun s x).bind (fun t => nrun t y) := by
  induction x generalizing s with
  | nil => rfl
  | cons c r ih =>
    simp only [List.cons_append, nrun]
    cases nstep s c with
    | none => rfl
    | some s' => exact ih s'

theorem guard_of (c : UInt8) (n : Nat) (hc : isVisible c = true) (hn : n < 64) :
    ¬ (c < 33 ∨ 126 < c ∨ 64 ≤ n) := by
  have := visible_guard c hc
  rintro (h | h | h)
  · exact this (Or.inl h)
  · exact this (Or.inr h)
  · omega

/-- Every octet read is printable, and at most 64 are read. -/
theorem nrun_guard (s t : NSt) (n : Bytes) (h : nrun s n = some t) (hn : n ≠ []) :
    (∀ c ∈ n, isVisible c = true) ∧ s.len + n.length ≤ 64 := by
  induction n generalizing s with
  | nil => exact absurd rfl hn
  | cons c r ih =>
    simp only [nrun] at h
    cases hs : nstep s c with
    | none => rw [hs] at h; cases h
    | some s' =>
      rw [hs, Option.bind_some] at h
      have hc : isVisible c = true ∧ s.len < 64 ∧ s'.len = s.len + 1 := by
        unfold nstep at hs
        by_cases hg : c < 33 ∨ 126 < c ∨ 64 ≤ s.len
        · rw [ite_pos' hg] at hs; cases hs
        · rw [ite_neg' hg] at hs
          have hv : isVisible c = true := guard_visible c (fun h => hg (by
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)))
          have hl : s.len < 64 := by
            have : ¬ 64 ≤ s.len := fun h => hg (Or.inr (Or.inr h))
            omega
          by_cases hd : s.dom = false
          · rw [ite_pos' hd] at hs; cases hs; exact ⟨hv, hl, rfl⟩
          · rw [ite_neg' hd] at hs
            cases hds : dstep ⟨s.label, s.last⟩ c with
            | none => rw [hds] at hs; cases hs
            | some d => rw [hds] at hs; cases hs; exact ⟨hv, hl, rfl⟩
      by_cases hr : r = []
      · subst hr
        refine ⟨fun b hb => ?_, by simp only [List.length_cons, List.length_nil]; omega⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rw [hb]; exact hc.1
      · obtain ⟨hv, hl⟩ := ih s' h hr
        refine ⟨fun b hb => ?_, by simp only [List.length_cons]; omega⟩
        rcases List.mem_cons.mp hb with e | hb
        · rw [e]; exact hc.1
        · exact hv b hb

/-- Before the at-sign. -/
theorem nrun_local (s : NSt) (l : Bytes) (hd : s.dom = false) (hlab : s.label = 0)
    (h64 : (64 : UInt8) ∉ l) (hv : ∀ c ∈ l, isVisible c = true) (hlen : s.len + l.length ≤ 64) :
    nrun s l = some ⟨s.len + l.length, false, 0, (s.last :: l).getLast (List.cons_ne_nil _ _)⟩ := by
  induction l generalizing s with
  | nil =>
    cases s
    simp only at hd hlab
    subst hd hlab
    rfl
  | cons c r ih =>
    simp only [List.mem_cons, not_or] at h64
    have hstep : nstep s c = some ⟨s.len + 1, false, 0, c⟩ := by
      unfold nstep
      simp only [List.length_cons] at hlen
      rw [ite_neg' (guard_of c s.len (hv c (by simp)) (by omega)), ite_pos' hd]
      have : (c == 64) = false := beq_eq_false_iff_ne.mpr (Ne.symm h64.1)
      rw [this]
    simp only [nrun, hstep, Option.bind_some]
    rw [ih ⟨s.len + 1, false, 0, c⟩ rfl rfl h64.2 (fun b hb => hv b (by simp [hb]))
      (by simp only [List.length_cons] at hlen; simp only; omega)]
    simp only [List.length_cons, Option.some.injEq, NSt.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    rw [List.getLast_cons (List.cons_ne_nil _ _)]

/-- After the at-sign: the domain check. -/
theorem nrun_domain (s : NSt) (q : Bytes) (hd : s.dom = true)
    (hv : ∀ c ∈ q, isVisible c = true) (hlen : s.len + q.length ≤ 64) :
    nrun s q = (drun ⟨s.label, s.last⟩ q).map
      (fun d => ⟨s.len + q.length, true, d.label, d.last⟩) := by
  induction q generalizing s with
  | nil =>
    cases s
    simp only at hd
    subst hd
    rfl
  | cons c r ih =>
    simp only [List.length_cons] at hlen
    simp only [nrun, drun]
    unfold nstep
    rw [ite_neg' (guard_of c s.len (hv c (by simp)) (by omega)), ite_neg' (by simp [hd])]
    cases hds : dstep ⟨s.label, s.last⟩ c with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.bind_some]
      rw [ih ⟨s.len + 1, true, d.label, d.last⟩ rfl (fun b hb => hv b (by simp [hb]))
        (by simp only; omega)]
      cases drun ⟨d.label, d.last⟩ r with
      | none => rfl
      | some e =>
        simp only [Option.map_some, List.length_cons, Option.some.injEq, NSt.mk.injEq, and_true]
        omega

/-- A name without a comma is read whole exactly when it follows the rules
of RFC 4251 section 6. -/
theorem nameOk_eq (n : Bytes) (h44 : (44 : UInt8) ∉ n) : nameOk n = validAlgName n := by
  have hc44 : n.contains 44 = false := by
    cases e : n.contains 44
    · rfl
    · exact absurd (List.contains_iff_mem.mp e) h44
  by_cases hg : (∀ c ∈ n, isVisible c = true) ∧ n.length ≤ 64
  · obtain ⟨hv, hlen⟩ := hg
    have hvis : n.all isVisible = true := List.all_eq_true.mpr hv
    by_cases h64 : (64 : UInt8) ∈ n
    · obtain ⟨l, q, rfl, hl⟩ := exists_first 64 n h64
      have hvl : ∀ c ∈ l, isVisible c = true := fun c hc => hv c (by simp [hc])
      have hvq : ∀ c ∈ q, isVisible c = true := fun c hc => hv c (by simp [hc])
      simp only [List.length_append, List.length_cons] at hlen
      have hstep : nstep ⟨l.length, false, 0, (0 :: l).getLast (List.cons_ne_nil _ _)⟩ 64 =
          some ⟨l.length + 1, true, 0, 64⟩ := by
        unfold nstep
        rw [ite_neg' (guard_of 64 l.length (by decide) (by omega)), ite_pos' rfl]
        rfl
      have hrun : nrun nstart (l ++ 64 :: q) = (drun ⟨0, 64⟩ q).map
          (fun d => ⟨l.length + 1 + q.length, true, d.label, d.last⟩) := by
        rw [nrun_append, nrun_local nstart l rfl rfl hl hvl (by simp only [nstart]; omega)]
        simp only [nstart, Nat.zero_add, Option.bind_some, nrun, hstep]
        rw [nrun_domain ⟨l.length + 1, true, 0, 64⟩ q rfl hvq (by simp only; omega)]
      have hname : nameOk (l ++ 64 :: q) = dOk 64 q := by
        unfold nameOk dOk
        rw [hrun]
        cases drun ⟨0, 64⟩ q with
        | none => rfl
        | some d => simp [nwhole]
      rw [hname]
      unfold validAlgName
      rw [hvis, hc44, splitOnByte_sep 64 l q hl]
      have h1 : 1 ≤ (l ++ 64 :: q).length := by
        simp only [List.length_append, List.length_cons]; omega
      have h2 : (l ++ 64 :: q).length ≤ 64 := by simp; omega
      simp only [h1, h2, decide_true, Bool.true_and, Bool.not_false, Bool.and_true]
      by_cases h64q : (64 : UInt8) ∈ q
      · obtain ⟨a, b, rest, hs⟩ := splitOnByte_two 64 q h64q
        rw [hs]
        unfold dOk
        rw [drun_bad ⟨0, 64⟩ q 64 h64q (by decide) (by decide) alnum_64]
        rfl
      · rw [splitOnByte_noSep 64 q h64q]
        simp only
        rw [dOk_eq 64 (Or.inl rfl) q (by omega), validFqdn_vf q (by omega)]
        simp
    · have hrun := nrun_local nstart n rfl rfl h64 hv (by simp only [nstart]; omega)
      unfold nameOk validAlgName
      rw [hrun, hvis, hc44, splitOnByte_noSep 64 n h64]
      simp only [nwhole, nstart, Nat.zero_add, Option.map_some, Option.getD_some, Bool.not_false,
        Bool.true_or, Bool.and_true, hlen, decide_true]
      cases n with
      | nil => rfl
      | cons c r => simp
  · have hnone : nameOk n = false := by
      unfold nameOk
      cases hr : nrun nstart n with
      | none => rfl
      | some t =>
        by_cases hne : n = []
        · subst hne; simp [nrun] at hr; subst hr; rfl
        · have := nrun_guard nstart t n hr hne
          simp only [nstart, Nat.zero_add] at this
          exact absurd this hg
    rw [hnone]
    unfold validAlgName
    symm
    by_cases hlen : n.length ≤ 64
    · have : ¬ ∀ c ∈ n, isVisible c = true := fun h => hg ⟨h, hlen⟩
      have hall : n.all isVisible = false := by
        cases e : n.all isVisible
        · rfl
        · exact absurd (List.all_eq_true.mp e) this
      simp [hall]
    · have : decide (n.length ≤ 64) = false := by simp [hlen]
      simp [this]

/-! ## One name, or a list of them -/

/-- What the loop of `check_names` decides on the octets from `at`: `list`
for a name-list, `empty` whether the whole field is empty. -/
def namesLoop (list empty : Bool) : NSt → Bytes → Bool
  | s, [] => (list && empty) || nwhole s
  | s, c :: r =>
    if c = 44 then list && nwhole s && namesLoop list empty nstart r
    else ((nstep s c).map (fun s' => namesLoop list empty s' r)).getD false

theorem namesLoop_append (list empty : Bool) (s : NSt) (x y : Bytes) (h44 : (44 : UInt8) ∉ x) :
    namesLoop list empty s (x ++ y) =
      ((nrun s x).map (fun t => namesLoop list empty t y)).getD false := by
  induction x generalizing s with
  | nil => rfl
  | cons c r ih =>
    simp only [List.mem_cons, not_or] at h44
    simp only [List.cons_append, namesLoop, nrun, ite_neg' (Ne.symm h44.1)]
    cases nstep s c with
    | none => rfl
    | some s' => exact ih s' h44.2

/-- One name: `validAlgName`. -/
theorem namesLoop_one (empty : Bool) (d : Bytes) :
    namesLoop false empty nstart d = validAlgName d := by
  by_cases h44 : (44 : UInt8) ∈ d
  · obtain ⟨x, y, rfl, hx⟩ := exists_first 44 d h44
    have hv : validAlgName (x ++ 44 :: y) = false := by
      unfold validAlgName
      have : (x ++ 44 :: y).contains 44 = true := List.contains_iff_mem.mpr (by simp)
      simp [this]
    rw [hv, namesLoop_append _ _ _ x _ hx]
    cases nrun nstart x with
    | none => rfl
    | some t => simp [namesLoop]
  · have := namesLoop_append false empty nstart d [] h44
    rw [List.append_nil] at this
    rw [this, ← nameOk_eq d h44]
    unfold nameOk
    cases nrun nstart d with
    | none => rfl
    | some t => simp [namesLoop]

/-- A list, when the whole field is not empty: every name `validAlgName`. -/
theorem namesLoop_list_ne (d : Bytes) :
    namesLoop true false nstart d = (splitOnByte 44 d).all validAlgName := by
  generalize hk : d.length = k
  induction k using Nat.strong_induction_on generalizing d with
  | _ k ih =>
  by_cases h44 : (44 : UInt8) ∈ d
  · obtain ⟨x, y, rfl, hx⟩ := exists_first 44 d h44
    rw [namesLoop_append _ _ _ x _ hx, splitOnByte_sep 44 x y hx, List.all_cons,
      ← nameOk_eq x hx]
    unfold nameOk
    have hy : y.length < k := by simp only [List.length_append, List.length_cons] at hk; omega
    cases nrun nstart x with
    | none => rfl
    | some t =>
      simp only [Option.map_some, Option.getD_some, namesLoop, ↓reduceIte, Bool.true_and]
      rw [ih y.length hy y rfl]
  · have := namesLoop_append true false nstart d [] h44
    rw [List.append_nil] at this
    rw [this, splitOnByte_noSep 44 d h44, List.all_cons, List.all_nil, Bool.and_true,
      ← nameOk_eq d h44]
    unfold nameOk
    cases nrun nstart d with
    | none => rfl
    | some t => simp [namesLoop]

/-- A list: empty, or every name `validAlgName`. -/
theorem namesLoop_list (d : Bytes) :
    namesLoop true d.isEmpty nstart d = (d.isEmpty || (splitOnByte 44 d).all validAlgName) := by
  cases d with
  | nil => rfl
  | cons c r =>
    simp only [List.isEmpty_cons, Bool.false_or]
    exact namesLoop_list_ne (c :: r)

end SshNameFacts
