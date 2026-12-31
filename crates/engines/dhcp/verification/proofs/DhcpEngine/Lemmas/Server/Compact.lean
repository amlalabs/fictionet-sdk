import DhcpEngine.Lemmas.Server.Lib

/-! # Compacting the rows in use

The server lets go of rows by walking the rows in use and writing each row
it keeps over the front of the arena (`drop_offers`, `drop_declined`,
`drop_key_offers`, `drop_client_offers`). `Compacted` is where such a walk
is; `compact_loop` and `compact_loop_total` read a walk whose test is a
translated call that answers `true` for the rows let go of. Nothing here
names a translated function. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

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

/-! ## The walk -/

/-- One row of a compaction: the test's answer `b` lets the row go
(`true`) or writes it at `kept` (`false`). -/
def CompactStep {α : Type} (len : Usize) (t : α → Result Bool)
    (L : Slice α → Usize → Usize → Result (Usize × Slice α)) : Prop :=
  ∀ (rows : Slice α) (kept i z : Usize) (x : α), i.val < len.val → i + 1#usize = ok z →
    rows.val[i.val]? = some x →
    L rows kept i = Aeneas.Std.bind (t x) (fun b => if b then L rows kept z else
      Aeneas.Std.bind (Slice.update rows kept x) (fun s =>
        Aeneas.Std.bind (kept + 1#usize) (fun k1 => L s k1 z)))

/-- The end of a compaction: the count kept and the rows. -/
def CompactStop {α : Type} (len : Usize)
    (L : Slice α → Usize → Usize → Result (Usize × Slice α)) : Prop :=
  ∀ (rows : Slice α) (kept i : Usize), len.val ≤ i.val → L rows kept i = ok (kept, rows)

/-- What a compaction answers: the rows in use `keep` keeps, at the front,
where `keep` is the negation of the test's answer on each row in use. -/
theorem compact_loop {α : Type} (orig : List α) (len : Usize) (hlen : len.val ≤ orig.length)
    (t : α → Result Bool) (keep : α → Bool)
    (hkeep : ∀ j (hj : j < len.val) b, t (orig[j]'(by omega)) = ok b → keep (orig[j]'(by omega)) =
        !b)
    (L : Slice α → Usize → Usize → Result (Usize × Slice α))
    (step : CompactStep len t L) (stop : CompactStop len L) :
    ∀ n (rows : Slice α) (kept i : Usize), len.val - i.val = n → i.val ≤ len.val →
      Compacted keep orig rows.val kept.val i.val →
      ∀ k' rows', L rows kept i = ok (k', rows') → Compacted keep orig rows'.val k'.val len.val :=
          by
  intro n
  induction n with
  | zero =>
    intro rows kept i hn hi hc k' rows' h
    rw [stop rows kept i (by omega)] at h
    have h' := ok_inj h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have heq : i.val = len.val := by omega
    exact heq ▸ hc
  | succ n ih =>
    intro rows kept i hn hi hc k' rows' h
    have hio : i.val < orig.length := by omega
    have hir : i.val < rows.val.length := by rw [hc.len]; exact hio
    have hx : rows.val[i.val]? = some orig[i.val] := by
      simp [List.getElem?_eq_getElem hir, hc.get hio]
    obtain ⟨z, hz, hzv⟩ := next i (by scalar_tac)
    rw [step rows kept i z _ (by omega) hz hx, bind_ok_iff] at h
    obtain ⟨b, hb, h⟩ := h
    have hk := hkeep i.val (by omega) b hb
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      exact ih rows kept z (by omega) (by omega)
        (by rw [hzv]; exact hc.skip hio (by simp [hk])) k' rows' h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hkr : kept.val < rows.val.length := by have := hc.le; omega
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rows kept orig[i.val] hkr)
      obtain ⟨k1, hk1, hkv⟩ := next kept (by have := hc.le; scalar_tac)
      rw [hs, bind_ok, hk1, bind_ok] at h
      have hkeep' := hc.keep hio (by simp [hk])
      rw [← Slice.set_val_eq, ← hsv] at hkeep'
      exact ih s k1 z (by omega) (by omega) (by rw [hkv, hzv]; exact hkeep') k' rows' h

/-- A compaction whose test answers on every row in use answers. -/
theorem compact_loop_total {α : Type} (orig : List α) (len : Usize)
    (hlen : len.val ≤ orig.length) (t : α → Result Bool) (keep : α → Bool)
    (hkeep : ∀ j (hj : j < len.val) b, t (orig[j]'(by omega)) = ok b → keep (orig[j]'(by omega)) =
        !b)
    (ht : ∀ j (hj : j < len.val), ∃ b, t (orig[j]'(by omega)) = ok b)
    (L : Slice α → Usize → Usize → Result (Usize × Slice α))
    (step : CompactStep len t L) (stop : CompactStop len L) :
    ∀ n (rows : Slice α) (kept i : Usize), len.val - i.val = n → i.val ≤ len.val →
      Compacted keep orig rows.val kept.val i.val → ∃ r, L rows kept i = ok r := by
  intro n
  induction n with
  | zero =>
    intro rows kept i hn hi hc
    exact ⟨_, stop rows kept i (by omega)⟩
  | succ n ih =>
    intro rows kept i hn hi hc
    have hio : i.val < orig.length := by omega
    have hir : i.val < rows.val.length := by rw [hc.len]; exact hio
    have hx : rows.val[i.val]? = some orig[i.val] := by
      simp [List.getElem?_eq_getElem hir, hc.get hio]
    obtain ⟨z, hz, hzv⟩ := next i (by scalar_tac)
    rw [step rows kept i z _ (by omega) hz hx]
    obtain ⟨b, hb⟩ := ht i.val (by omega)
    have hk := hkeep i.val (by omega) b hb
    rw [hb, bind_ok]
    cases b with
    | true =>
      simp only [↓reduceIte]
      exact ih rows kept z (by omega) (by omega) (by rw [hzv]; exact hc.skip hio (by simp [hk]))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hkr : kept.val < rows.val.length := by have := hc.le; omega
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rows kept orig[i.val] hkr)
      obtain ⟨k1, hk1, hkv⟩ := next kept (by have := hc.le; scalar_tac)
      rw [hs, bind_ok, hk1, bind_ok]
      have hkeep' := hc.keep hio (by simp [hk])
      rw [← Slice.set_val_eq, ← hsv] at hkeep'
      exact ih s k1 z (by omega) (by omega) (by rw [hkv, hzv]; exact hkeep')

/-- A compaction from the start: the rows in use kept, at the front, and
the arena's length unchanged. -/
theorem compact_run {α : Type} (rows : Slice α) (len : Usize) (hlen : len.val ≤ rows.val.length)
    (t : α → Result Bool) (keep : α → Bool)
    (hkeep : ∀ j (hj : j < len.val) b, t (rows.val[j]'(by omega)) = ok b →
      keep (rows.val[j]'(by omega)) = !b)
    (L : Slice α → Usize → Usize → Result (Usize × Slice α))
    (step : CompactStep len t L) (stop : CompactStop len L) (k' : Usize) (rows' : Slice α)
    (h : L rows 0#usize 0#usize = ok (k', rows')) :
    rows'.val.length = rows.val.length ∧ k'.val ≤ len.val ∧
      rows'.val.take k'.val = (rows.val.take len.val).filter keep := by
  have hc := compact_loop rows.val len hlen t keep hkeep L step stop len.val rows 0#usize 0#usize
    (by simp) (by simp) (Compacted.start _ _) k' rows' h
  refine ⟨hc.len, ?_, hc.take⟩
  rw [hc.count hlen]
  exact (List.length_filter_le _ _).trans (by simp)

end DhcpServerDrop
