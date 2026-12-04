import DhcpEngine.Effect.Server.Sound

/-! # The tables `tick` compacts

`tick` lets go of held offers past their hold (`table::drop_offers`) and of
declined rows whose probation is over (`table::drop_declined`). Both loops
keep, in order, the rows of the first `len` that they do not let go of,
writing each kept row over the front of the arena. `drop_offers_spec` and
`drop_declined_spec` say so: the first `kept` rows afterwards are the
first `len` rows filtered by what the loop keeps, and the arena's length
is unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerSound (bind_ok_inv)

namespace DhcpServerDrop

/-! ## Compacting a list in place -/

/-- Where a compaction is: the first `kept` rows are the rows of `orig`
before `i` that `p` keeps, and from `i` on the rows are `orig`'s. -/
structure Compacted {α : Type} (p : α → Bool) (orig rows : List α) (kept i : Nat) : Prop where
  len : rows.length = orig.length
  le : kept ≤ i
  take : rows.take kept = (orig.take i).filter p
  drop : rows.drop i = orig.drop i

theorem Compacted.start {α : Type} (p : α → Bool) (orig : List α) :
    Compacted p orig orig 0 0 :=
  ⟨rfl, le_refl _, by simp, rfl⟩

theorem Compacted.get {α : Type} {p : α → Bool} {orig rows : List α} {kept i : Nat}
    (h : Compacted p orig rows kept i) (hi : i < orig.length) :
    rows[i]'(by rw [h.len]; exact hi) = orig[i] := by
  have hd := h.drop
  rw [List.drop_eq_getElem_cons (by rw [h.len]; exact hi), List.drop_eq_getElem_cons hi] at hd
  exact (List.cons.inj hd).1

theorem Compacted.drop_succ {α : Type} {p : α → Bool} {orig rows : List α} {kept i : Nat}
    (h : Compacted p orig rows kept i) (hi : i < orig.length) :
    rows.drop (i + 1) = orig.drop (i + 1) := by
  have hd := h.drop
  rw [List.drop_eq_getElem_cons (by rw [h.len]; exact hi), List.drop_eq_getElem_cons hi] at hd
  exact (List.cons.inj hd).2

theorem take_succ_eq {α : Type} {l : List α} {i : Nat} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

/-- A row the compaction keeps is written at `kept`. -/
theorem Compacted.keep {α : Type} {p : α → Bool} {orig rows : List α} {kept i : Nat}
    (h : Compacted p orig rows kept i) (hi : i < orig.length) (hp : p orig[i] = true) :
    Compacted p orig (rows.set kept orig[i]) (kept + 1) (i + 1) where
  len := by rw [List.length_set, h.len]
  le := by have := h.le; omega
  take := by
    have hk : kept < rows.length := by have := h.le; rw [h.len]; omega
    rw [List.take_add_one, List.take_set, List.getElem?_set_self hk,
      List.set_eq_of_length_le (by simp), h.take, take_succ_eq hi, List.filter_append]
    simp [hp]
  drop := by
    rw [List.drop_set_of_lt (by have := h.le; omega)]
    exact h.drop_succ hi

/-- A row the compaction lets go of is passed over. -/
theorem Compacted.skip {α : Type} {p : α → Bool} {orig rows : List α} {kept i : Nat}
    (h : Compacted p orig rows kept i) (hi : i < orig.length) (hp : p orig[i] = false) :
    Compacted p orig rows kept (i + 1) where
  len := h.len
  le := by have := h.le; omega
  take := by
    rw [h.take, take_succ_eq hi, List.filter_append]
    simp [hp]
  drop := h.drop_succ hi

/-- The kept count is the number of rows kept. -/
theorem Compacted.count {α : Type} {p : α → Bool} {orig rows : List α} {kept n : Nat}
    (h : Compacted p orig rows kept n) (hn : n ≤ orig.length) :
    kept = ((orig.take n).filter p).length := by
  rw [← h.take, List.length_take]
  have := h.le
  rw [h.len]
  omega

/-! ## `drop_offers` -/

/-- An offer still held at `now` (ms): kept by `drop_offers`. -/
def offerHeld (now : U64) (o : server.Offer) : Bool := decide (now < o.held_until_ms)

theorem drop_offers_loop_spec (orig : List server.Offer) (len : Usize) (now : U64)
    (hlen : len.val ≤ orig.length) :
    ∀ (n : Nat) (rows : Slice server.Offer) (kept i : Usize), len.val - i.val = n →
      i.val ≤ len.val → Compacted (offerHeld now) orig rows.val kept.val i.val →
      ∃ k' rows', server.table.drop_offers_loop rows len now kept i = ok (k', rows') ∧
        Compacted (offerHeld now) orig rows'.val k'.val len.val := by
  intro n
  induction n with
  | zero =>
    intro rows kept i hn hi hc
    have heq : i.val = len.val := by omega
    rw [server.table.drop_offers_loop]
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨kept, rows, rfl, heq ▸ hc⟩
  | succ k ih =>
    intro rows kept i hn hi hc
    have hlt : i < len := (UScalar.lt_equiv _ _).2 (by omega)
    have hio : i.val < orig.length := by omega
    have hir : i.val < rows.val.length := by rw [hc.len]; exact hio
    have hget := hc.get hio
    have hidx : Slice.index_usize rows i = ok orig[i.val] := by
      rw [← hget]; simp [Slice.index_usize, List.getElem?_eq_getElem hir]
    have hmax : rows.val.length ≤ Usize.max := rows.property
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize).val = 1 := rfl
    rw [server.table.drop_offers_loop]
    simp only [hlt, ↓reduceIte, hidx, bind_ok]
    by_cases hp : now < orig[i.val].held_until_ms
    · have hk : kept.val < rows.val.length := by have := hc.le; omega
      obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Slice.update_spec rows kept orig[i.val] hk)
      obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := kept) (y := 1#usize) (by have := hc.le; scalar_tac))
      simp only [hp, ↓reduceIte, hs, hk1, hi1, bind_ok]
      have hkeep := hc.keep hio (by simp [offerHeld, hp])
      rw [← Slice.set_val_eq, ← hsv] at hkeep
      exact ih s k1 i1 (by omega) (by omega) (by rw [hk1v, hi1v, h1]; exact hkeep)
    · simp only [hp, ↓reduceIte, hi1, bind_ok]
      have hskip := hc.skip hio (by simp [offerHeld, hp])
      exact ih rows kept i1 (by omega) (by omega) (by rw [hi1v, h1]; exact hskip)

/-- `drop_offers` keeps, in order, the first `len` offers still held at
`now`, at the front of the arena; the arena's length is unchanged. -/
theorem drop_offers_spec (rows : Slice server.Offer) (len : Usize) (now : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∃ k' rows', server.table.drop_offers rows len now = ok (k', rows') ∧
      rows'.val.length = rows.val.length ∧ k'.val ≤ len.val ∧
      rows'.val.take k'.val = (rows.val.take len.val).filter (offerHeld now) := by
  obtain ⟨k', rows', h, hc⟩ := drop_offers_loop_spec rows.val len now hlen len.val rows
    0#usize 0#usize (by simp) (by simp) (Compacted.start _ _)
  refine ⟨k', rows', h, ⟨hc.len, ?_, hc.take⟩⟩
  rw [hc.count hlen]
  exact (List.length_filter_le _ _).trans (by simp)

/-! ## `drop_declined` -/

/-- Whether declined row `d`'s probation is over at `now` (seconds)
(`probation_over`). -/
def declinedOver (now : U64) (probation : Option U64) (d : server.Declined) : Bool :=
  match probation with
  | none => false
  | some p => decide (d.at_s.val ≤ now.val ∧ p.val ≤ now.val - d.at_s.val)

/-- Kept by `drop_declined`. -/
def declinedKept (now : U64) (probation : Option U64) (d : server.Declined) : Bool :=
  !declinedOver now probation d

theorem probation_over_ok (d : server.Declined) (now : U64) (probation : Option U64) (b : Bool)
    (h : server.table.probation_over d now probation = ok b) :
    b = declinedOver now probation d := by
  unfold server.table.probation_over at h
  cases probation with
  | none => simpa [declinedOver] using h.symm
  | some p =>
    obtain ⟨z, hz, hb⟩ := bind_ok_inv h
    have he := UScalar.sub_equiv now d.at_s
    rw [hz] at he
    simp only [Result.match.ok] at he
    obtain ⟨hle, hzv, -⟩ := he
    simp only [Result.ok.injEq] at hb
    subst hb
    have hzn : z.val = now.val - d.at_s.val := by omega
    simp [declinedOver, UScalar.le_equiv, hzn, hle]

theorem drop_declined_loop_spec (orig : List server.Declined) (len : Usize) (now : U64)
    (probation : Option U64) (hlen : len.val ≤ orig.length) :
    ∀ (n : Nat) (rows : Slice server.Declined) (kept i : Usize) (k' : Usize)
      (rows' : Slice server.Declined), len.val - i.val = n →
      i.val ≤ len.val → Compacted (declinedKept now probation) orig rows.val kept.val i.val →
      server.table.drop_declined_loop rows len now probation kept i = ok (k', rows') →
      Compacted (declinedKept now probation) orig rows'.val k'.val len.val := by
  intro n
  induction n with
  | zero =>
    intro rows kept i k' rows' hn hi hc h
    have heq : i.val = len.val := by omega
    rw [server.table.drop_declined_loop] at h
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    simp only [hnlt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact heq ▸ hc
  | succ k ih =>
    intro rows kept i k' rows' hn hi hc h
    have hlt : i < len := (UScalar.lt_equiv _ _).2 (by omega)
    have hio : i.val < orig.length := by omega
    have hir : i.val < rows.val.length := by rw [hc.len]; exact hio
    have hget := hc.get hio
    have hidx : Slice.index_usize rows i = ok orig[i.val] := by
      rw [← hget]; simp [Slice.index_usize, List.getElem?_eq_getElem hir]
    have hmax : rows.val.length ≤ Usize.max := rows.property
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize).val = 1 := rfl
    rw [server.table.drop_declined_loop] at h
    simp only [hlt, ↓reduceIte, hidx, bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    have hbv := probation_over_ok _ _ _ _ hb
    cases b with
    | true =>
      simp only [↓reduceIte, hi1, bind_ok] at h
      have hskip := hc.skip hio (by simp [declinedKept, ← hbv])
      exact ih rows kept i1 k' rows' (by omega) (by omega) (by rw [hi1v, h1]; exact hskip) h
    | false =>
      have hk : kept.val < rows.val.length := by have := hc.le; omega
      obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Slice.update_spec rows kept orig[i.val] hk)
      obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := kept) (y := 1#usize) (by have := hc.le; scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, hs, hk1, hi1, bind_ok] at h
      have hkeep := hc.keep hio (by simp [declinedKept, ← hbv])
      rw [← Slice.set_val_eq, ← hsv] at hkeep
      exact ih s k1 i1 k' rows' (by omega) (by omega)
        (by rw [hk1v, hi1v, h1]; exact hkeep) h

/-- When `drop_declined` returns, it kept, in order, the first `len`
declined rows whose probation is not over at `now`, at the front of the
arena; the arena's length is unchanged. -/
theorem drop_declined_spec (rows : Slice server.Declined) (len : Usize) (now : U64)
    (probation : Option U64) (hlen : len.val ≤ rows.val.length) (k' : Usize)
    (rows' : Slice server.Declined)
    (h : server.table.drop_declined rows len now probation = ok (k', rows')) :
    rows'.val.length = rows.val.length ∧ k'.val ≤ len.val ∧
      rows'.val.take k'.val = (rows.val.take len.val).filter (declinedKept now probation) := by
  have hc := drop_declined_loop_spec rows.val len now probation hlen len.val rows 0#usize
    0#usize k' rows' (by simp) (by simp) (Compacted.start _ _) h
  refine ⟨hc.len, ?_, hc.take⟩
  rw [hc.count hlen]
  exact (List.length_filter_le _ _).trans (by simp)

end DhcpServerDrop
