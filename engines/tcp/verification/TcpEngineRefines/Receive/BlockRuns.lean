import TcpEngineSpec.HeldBlocks

/-! # Maximal runs: what a scan of the held positions finds

RFC 2018 section 4: the receiver's SACK blocks are the maximal runs of its
held positions, in order (`TcpSpec.heldBlocks_runs`). `BlockRuns B S` says
that of a list `B` and a set of positions `S`. The engine never builds the
list: it scans its held bits. This file gives what each scan's answer is
in terms of `B`:

- `BlockRuns.mem_of_run`: a run of `S` that cannot be extended on either
  side is one of the blocks;
- `BlockRuns.find_cover`, `find_cover_none`: the block containing a
  position (`reportBlocks`' `first`), or none when it is not held;
- `BlockRuns.find_within`: the block holding a nonempty range
  (`reportBlocks`' `recent`) is the block containing its left edge, kept
  when it reaches the right edge;
- `BlockRuns.next`, `next_none`: from a position past the blocks already
  listed and not held, the first held run after it is the next block.
-/

namespace TcpEngineRefines

/-- `B` is the increasing list of the maximal runs of `S`. -/
structure BlockRuns (B : List (Int × Int)) (S : Int → Prop) : Prop where
  nonempty : ∀ b ∈ B, b.1 < b.2
  apart : B.Pairwise (fun a b => a.2 < b.1)
  covers : ∀ p, S p ↔ ∃ b ∈ B, b.1 ≤ p ∧ p < b.2

/-- The spec's held blocks are the maximal runs of the held positions. -/
theorem heldBlocks_blockRuns (t : TcpSpec.Tcb) :
    BlockRuns (TcpSpec.heldBlocks t) (fun p => ∃ e ∈ t.held, e.1 = p) :=
  have h := TcpSpec.heldBlocks_runs t
  ⟨h.1, h.2.1, h.2.2⟩

variable {B : List (Int × Int)} {S : Int → Prop}

theorem BlockRuns.congr {S' : Int → Prop} (h : BlockRuns B S) (e : ∀ p, S p ↔ S' p) :
    BlockRuns B S' :=
  ⟨h.nonempty, h.apart, fun p => (e p).symm.trans (h.covers p)⟩

/-- Two blocks are the same or lie apart. -/
theorem BlockRuns.apart_of_ne (h : BlockRuns B S) {a b : Int × Int} (ha : a ∈ B) (hb : b ∈ B)
    (ne : a ≠ b) : a.2 < b.1 ∨ b.2 < a.1 := by
  have key : ∀ {l : List (Int × Int)}, l.Pairwise (fun a b => a.2 < b.1) →
      ∀ a ∈ l, ∀ b ∈ l, a ≠ b → a.2 < b.1 ∨ b.2 < a.1 := by
    intro l pw
    induction pw with
    | nil => intro a ha; cases ha
    | @cons x xs hx _ ih =>
      intro a ha b hb ne
      rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
      · exact absurd rfl ne
      · exact Or.inl (hx b mb)
      · exact Or.inr (hx a ma)
      · exact ih a ma b mb ne
  exact key h.apart a ha b hb ne

/-- Two blocks covering one position are the same block. -/
theorem BlockRuns.unique (h : BlockRuns B S) {a b : Int × Int} (ha : a ∈ B) (hb : b ∈ B)
    {p : Int} (pa : a.1 ≤ p ∧ p < a.2) (pb : b.1 ≤ p ∧ p < b.2) : a = b := by
  by_contra ne
  rcases h.apart_of_ne ha hb ne with c | c <;> omega

/-- A run of `S` that cannot be extended on either side is a block. -/
theorem BlockRuns.mem_of_run (h : BlockRuns B S) {l r : Int} (lr : l < r)
    (inside : ∀ q, l ≤ q → q < r → S q) (left : ¬ S (l - 1)) (right : ¬ S r) :
    (l, r) ∈ B := by
  obtain ⟨b, hb, b1, b2⟩ := (h.covers l).mp (inside l le_rfl lr)
  have e1 : b.1 = l := by
    by_contra ne
    exact left ((h.covers _).mpr ⟨b, hb, by omega, by omega⟩)
  have e2 : b.2 = r := by
    rcases lt_trichotomy b.2 r with c | c | c
    · obtain ⟨d, hd, d1, d2⟩ := (h.covers b.2).mp (inside b.2 (by omega) c)
      have ne : d ≠ b := by rintro rfl; omega
      rcases h.apart_of_ne hd hb ne with x | x <;> omega
    · exact c
    · exact absurd ((h.covers r).mpr ⟨b, hb, by omega, c⟩) right
  have : b = (l, r) := Prod.ext e1 e2
  exact this ▸ hb

/-- `reportBlocks`' `first`: the block containing a held position. -/
theorem BlockRuns.find_cover (h : BlockRuns B S) {b : Int × Int} (hb : b ∈ B) {p : Int}
    (pb : b.1 ≤ p ∧ p < b.2) : B.find? (fun x => x.1 ≤ p && p < x.2) = some b := by
  cases hf : B.find? (fun x => x.1 ≤ p && p < x.2) with
  | none =>
    have := List.find?_eq_none.mp hf b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact absurd pb this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have px := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at px
    rw [h.unique hx hb px pb]

/-- `reportBlocks`' `first`: no block for a position that is not held. -/
theorem BlockRuns.find_cover_none (h : BlockRuns B S) {p : Int} (np : ¬ S p) :
    B.find? (fun x => x.1 ≤ p && p < x.2) = none := by
  apply List.find?_eq_none.mpr
  intro x hx px
  simp only [Bool.and_eq_true, decide_eq_true_eq] at px
  exact np ((h.covers p).mpr ⟨x, hx, px⟩)

/-- A block holding a range: found by `recent`'s test. -/
theorem BlockRuns.find_cover_within (h : BlockRuns B S) {b : Int × Int} (hb : b ∈ B) {o : Int × Int}
    (lt : o.1 < o.2) (pb : b.1 ≤ o.1 ∧ o.1 < b.2) (r : o.2 ≤ b.2) :
    B.find? (fun b => b.1 ≤ o.1 && o.2 ≤ b.2) = some b := by
  cases hf : B.find? (fun b => b.1 ≤ o.1 && o.2 ≤ b.2) with
  | none =>
    have := List.find?_eq_none.mp hf b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact absurd ⟨pb.1, r⟩ this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have px := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at px
    rw [h.unique hx hb ⟨px.1, by have := px.2; omega⟩ pb]

/-- `reportBlocks`' `recent`: the block holding a nonempty range is the
block containing its left edge, when that block reaches its right edge. -/
theorem BlockRuns.find_within (h : BlockRuns B S) (o : Int × Int) (lt : o.1 < o.2) :
    B.find? (fun b => b.1 ≤ o.1 && o.2 ≤ b.2) =
      (B.find? (fun b => b.1 ≤ o.1 && o.1 < b.2)).bind
        (fun b => if o.2 ≤ b.2 then some b else none) := by
  cases hf : B.find? (fun b => b.1 ≤ o.1 && o.1 < b.2) with
  | none =>
    apply List.find?_eq_none.mpr
    intro x hx px
    simp only [Bool.and_eq_true, decide_eq_true_eq] at px
    have := List.find?_eq_none.mp hf x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this ⟨px.1, by omega⟩
  | some b =>
    have hb := List.mem_of_find?_eq_some hf
    have pb := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pb
    simp only [Option.bind_some]
    by_cases r : o.2 ≤ b.2
    · simp only [r, ↓reduceIte]
      exact BlockRuns.find_cover_within h hb lt pb r
    · simp only [r, ↓reduceIte]
      apply List.find?_eq_none.mpr
      intro x hx px
      simp only [Bool.and_eq_true, decide_eq_true_eq] at px
      have e := h.unique hx hb ⟨px.1, by omega⟩ pb
      subst e
      exact r px.2


/-- The fill: from a position `a` that is not held, with the blocks before
it listed (`pre`) and the rest after it, the first held run after `a`,
which cannot be extended on the right, is the next block. -/
theorem BlockRuns.next (h : BlockRuns B S) {pre rest : List (Int × Int)} (hB : B = pre ++ rest)
    {a : Int} (hpre : ∀ b ∈ pre, b.2 ≤ a) (hrest : ∀ b ∈ rest, a ≤ b.1) (na : ¬ S a)
    {l r : Int} (al : a ≤ l) (lr : l < r) (gap : ∀ q, a ≤ q → q < l → ¬ S q)
    (inside : ∀ q, l ≤ q → q < r → S q) (right : ¬ S r) :
    ∃ rest', rest = (l, r) :: rest' ∧ (∀ b ∈ pre ++ [(l, r)], b.2 ≤ r) ∧ ∀ b ∈ rest', r ≤ b.1 := by
  have al' : a < l := by
    rcases lt_or_eq_of_le al with c | c
    · exact c
    · exact absurd (c ▸ inside l le_rfl lr) na
  have mem : (l, r) ∈ B := h.mem_of_run lr inside (gap (l - 1) (by omega) (by omega)) right
  have inRest : (l, r) ∈ rest := by
    rw [hB, List.mem_append] at mem
    rcases mem with m | m
    · have := hpre _ m; simp only at this; omega
    · exact m
  have restPw : rest.Pairwise (fun a b : Int × Int => a.2 < b.1) :=
    (hB ▸ h.apart).sublist (List.sublist_append_right pre rest)
  cases rest with
  | nil => cases inRest
  | cons x rest' =>
    have hx : x ∈ B := hB ▸ List.mem_append_right pre (List.mem_cons_self ..)
    have xs : S x.1 := (h.covers _).mpr ⟨x, hx, le_rfl, h.nonempty x hx⟩
    have lx : l ≤ x.1 := by
      by_contra c
      exact gap x.1 (hrest x (List.mem_cons_self ..)) (by omega) xs
    have ex : x = (l, r) := by
      rcases List.mem_cons.mp inRest with e | m
      · exact e.symm
      · have := List.rel_of_pairwise_cons restPw m
        have := h.nonempty x hx
        simp only at *
        omega
    subst ex
    refine ⟨rest', rfl, ?_⟩
    constructor
    · intro b hb
      rcases List.mem_append.mp hb with m | m
      · have := hpre b m; omega
      · rw [List.mem_singleton.mp m]
    · intro b hb
      have := List.rel_of_pairwise_cons restPw hb
      simp only at this
      omega

/-- The fill ends: nothing held from `a` on means no block is left. -/
theorem BlockRuns.next_none (h : BlockRuns B S) {pre rest : List (Int × Int)}
    (hB : B = pre ++ rest) {a : Int} (hrest : ∀ b ∈ rest, a ≤ b.1)
    (none : ∀ q, a ≤ q → ¬ S q) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons x rest' =>
    have hx : x ∈ B := hB ▸ List.mem_append_right pre (List.mem_cons_self ..)
    exact absurd ((h.covers _).mpr ⟨x, hx, le_rfl, h.nonempty x hx⟩)
      (none _ (hrest x (List.mem_cons_self ..)))

#print axioms BlockRuns.mem_of_run
#print axioms BlockRuns.find_cover
#print axioms BlockRuns.find_cover_none
#print axioms BlockRuns.find_within
#print axioms BlockRuns.next
#print axioms BlockRuns.next_none

end TcpEngineRefines
