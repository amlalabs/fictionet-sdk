import IpLayer.Top.Form.FirstHop
import IpLayer.Top.Routes.Select4

/-! # The IPv4 route `routes.lookup4` picks, in the rules

The earliest of the longest live routes. There is one, and `selectRoute4` is it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

theorem OrderedRoute4Winner.unique {r4 : List routes.Route4} {dst : BitVec 32} {now : Nat}
    {i₁ i₂ : Nat} {row₁ row₂ : routes.Route4}
    (w₁ : OrderedRoute4Winner r4 dst now i₁ row₁)
    (w₂ : OrderedRoute4Winner r4 dst now i₂ row₂) :
    i₁ = i₂ ∧ row₁ = row₂ := by
  have hle₁ : row₁.prefix_len.val ≤ row₂.prefix_len.val := by
    have := w₂.longest i₁ w₁.idx_lt (by rw [w₁.row_eq]; exact w₁.matches_at)
    rwa [w₁.row_eq] at this
  have hle₂ : row₂.prefix_len.val ≤ row₁.prefix_len.val := by
    have := w₁.longest i₂ w₂.idx_lt (by rw [w₂.row_eq]; exact w₂.matches_at)
    rwa [w₂.row_eq] at this
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := w₂.earliest i₁ hlt (by rw [w₁.row_eq]; exact w₁.matches_at)
      rw [w₁.row_eq] at this; omega
    · have := w₁.earliest i₂ hgt (by rw [w₂.row_eq]; exact w₂.matches_at)
      rw [w₂.row_eq] at this; omega
  subst hi
  exact ⟨rfl, w₁.row_eq.symm.trans w₂.row_eq⟩

theorem OrderedRoute4Match.unique {r4 : List routes.Route4} {dst : BitVec 32} {now : Nat}
    {s₁ s₂ : Option U32}
    (h₁ : OrderedRoute4Match r4 dst now s₁) (h₂ : OrderedRoute4Match r4 dst now s₂) :
    s₁ = s₂ := by
  cases s₁ with
  | none =>
    cases s₂ with
    | none => rfl
    | some nh₂ =>
      obtain ⟨_, row₂, w₂, _⟩ := h₂
      have hmem : row₂ ∈ r4 := w₂.row_eq ▸ List.getElem_mem w₂.idx_lt
      exact False.elim (h₁ row₂ hmem w₂.matches_at)
  | some nh₁ =>
    cases s₂ with
    | none =>
      obtain ⟨_, row₁, w₁, _⟩ := h₁
      have hmem : row₁ ∈ r4 := w₁.row_eq ▸ List.getElem_mem w₁.idx_lt
      exact False.elim (h₂ row₁ hmem w₁.matches_at)
    | some nh₂ =>
      obtain ⟨_, row₁, w₁, rfl⟩ := h₁
      obtain ⟨_, row₂, w₂, rfl⟩ := h₂
      have ⟨_, hrow⟩ := w₁.unique w₂
      rw [hrow]

/-- Every ordered IPv4 static-route selection satisfies unordered `LongestPrefixRoute4`. -/
theorem OrderedRoute4Match.toLongestPrefixRoute4 {r4 : List routes.Route4}
    {dst : BitVec 32} {now : Nat} {selected : Option U32}
    (h : OrderedRoute4Match r4 dst now selected) :
    LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (selected.map UScalar.bv) := by
  cases selected with
  | none =>
    intro r hmem hmatch
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
    exact h row hrow hmatch
  | some nh =>
    obtain ⟨idx, row, w, rfl⟩ := h
    refine ⟨toSpecRoute4 row, List.mem_map_of_mem (w.row_eq ▸ List.getElem_mem w.idx_lt),
      w.matches_at, rfl, ?_⟩
    intro r' hr' hm'
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hr'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow'
    exact w.longest j hj hm'

private theorem route4MatchesAt_iff {now : U64} {dst : U32} {r : routes.Route4} :
    route4MatchesAt now dst r = true ↔ routeMatches4 now.val dst.bv (toSpecRoute4 r) := by
  unfold route4MatchesAt routeMatches4 toSpecRoute4
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨live, width⟩, named⟩, inside⟩
    exact ⟨live, width, fun zero => named (UScalar.eq_of_val_eq (congrArg BitVec.toNat zero)), inside⟩
  · rintro ⟨live, width, named, inside⟩
    exact ⟨⟨⟨live, width⟩, fun zero => named (congrArg UScalar.bv zero)⟩, inside⟩

/-- A later route that is no longer leaves the winner. -/
private theorem OrderedRoute4Winner.keep {rows : List routes.Route4} {dst : BitVec 32} {now i : Nat}
    {row r : routes.Route4} (w : OrderedRoute4Winner rows dst now i row)
    (no_longer : routeMatches4 now dst (toSpecRoute4 r) → r.prefix_len.val ≤ row.prefix_len.val) :
    OrderedRoute4Winner (rows ++ [r]) dst now i row where
  idx_lt := by have := w.idx_lt; simp; omega
  row_eq := by rw [List.getElem_append_left w.idx_lt]; exact w.row_eq
  matches_at := w.matches_at
  longest j hj live := by
    by_cases old : j < rows.length
    · rw [List.getElem_append_left old] at live ⊢; exact w.longest j old live
    · rw [List.getElem_append_right (by omega)] at live ⊢
      simp only [List.getElem_singleton] at live ⊢; exact no_longer live
  earliest j hj live := by
    have old := Nat.lt_trans hj w.idx_lt
    rw [List.getElem_append_left old] at live ⊢; exact w.earliest j hj live

/-- A last route longer than all before it wins. -/
private theorem OrderedRoute4Winner.last {rows : List routes.Route4} {dst : BitVec 32} {now : Nat} {r : routes.Route4}
    (live : routeMatches4 now dst (toSpecRoute4 r))
    (longer : ∀ row ∈ rows, routeMatches4 now dst (toSpecRoute4 row) → row.prefix_len.val < r.prefix_len.val) :
    OrderedRoute4Winner (rows ++ [r]) dst now rows.length r where
  idx_lt := by simp
  row_eq := by simp
  matches_at := live
  longest j hj live' := by
    by_cases old : j < rows.length
    · rw [List.getElem_append_left old] at live' ⊢; exact (longer _ (List.getElem_mem old) live').le
    · rw [List.getElem_append_right (by omega)]; simp
  earliest j hj live' := by
    rw [List.getElem_append_left hj] at live' ⊢; exact longer _ (List.getElem_mem hj) live'

/-- `selectRoute4` picks the earliest of the longest live routes. -/
theorem selectRoute4_ordered (rows : List routes.Route4) (dst : U32) (now : U64) :
    OrderedRoute4Match rows dst.bv now.val (selectRoute4 rows dst now) := by
  have walk : match rows.foldl (selectRoute4Step now dst) none with
      | none => ∀ r ∈ rows, ¬ routeMatches4 now.val dst.bv (toSpecRoute4 r)
      | some (len, gw) => ∃ i row, OrderedRoute4Winner rows dst.bv now.val i row ∧
          row.prefix_len = len ∧ row.gateway = gw := by
    induction rows using List.reverseRecOn with
    | nil => simp
    | append_singleton rows r ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have live := route4MatchesAt_iff (now := now) (dst := dst) (r := r)
      cases best : rows.foldl (selectRoute4Step now dst) none with
      | none =>
        rw [best] at ih
        cases found : route4MatchesAt now dst r with
        | false =>
          have dead : ¬ routeMatches4 now.val dst.bv (toSpecRoute4 r) := fun h => by simp [live.mpr h] at found
          simp only [selectRoute4Step, found, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
          rintro row (old | rfl)
          · exact ih row old
          · exact dead
        | true =>
          simp only [selectRoute4Step, found, ↓reduceIte]
          exact ⟨_, r, .last (live.mp found) fun row old h => absurd h (ih row old), rfl, rfl⟩
      | some p =>
        obtain ⟨len, gw⟩ := p
        rw [best] at ih
        obtain ⟨i, row, w, rfl, rfl⟩ := ih
        cases found : route4MatchesAt now dst r with
        | false =>
          simp only [selectRoute4Step, found, Bool.false_eq_true, ↓reduceIte]
          exact ⟨i, row, w.keep fun h => by simp [live.mpr h] at found, rfl, rfl⟩
        | true =>
          simp only [selectRoute4Step, found, ↓reduceIte]
          by_cases longer : row.prefix_len.val < r.prefix_len.val
          · simp only [longer, ↓reduceIte]
            refine ⟨_, r, .last (live.mp found) fun row' old h => ?_, rfl, rfl⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem old
            exact (w.longest j hj h).trans_lt longer
          · simp only [longer, ↓reduceIte]
            exact ⟨i, row, w.keep fun _ => by omega, rfl, rfl⟩
  unfold selectRoute4
  cases best : rows.foldl (selectRoute4Step now dst) none with
  | none => rw [best] at walk; exact walk
  | some p =>
    rw [best] at walk
    obtain ⟨i, row, w, -, gateway⟩ := walk
    exact ⟨i, row, w, gateway⟩

/-- `selectRoute4` picks a longest live route. -/
theorem selectRoute4_longest (rows : List routes.Route4) (dst : U32) (now : U64) :
    LongestPrefixRoute4 (rows.map toSpecRoute4) dst.bv now.val ((selectRoute4 rows dst now).map UScalar.bv) :=
  (selectRoute4_ordered rows dst now).toLongestPrefixRoute4

/-- `routes.lookup4` answers with the earliest of the longest live routes. -/
theorem lookup4_ordered_spec (s : Slice routes.Route4) (len : Usize) (dst : U32) (now : U64) :
    ∃ selected, routes.lookup4 s len dst now = ok selected ∧
      OrderedRoute4Match (s.val.take len.val) dst.bv now.val selected :=
  ⟨_, lookup4_eq_selectRoute4 s len dst now, selectRoute4_ordered ..⟩

/-- `routes.lookup4` answers with whatever is the earliest of the longest live routes. -/
theorem lookup4_eq_of_orderedRoute4Match (s : Slice routes.Route4) (len : Usize)
    (dst : U32) (now : U64) {expected : Option U32}
    (h : OrderedRoute4Match (s.val.take len.val) dst.bv now.val expected) :
    routes.lookup4 s len dst now = ok expected := by
  obtain ⟨selected, hrun, hord⟩ := lookup4_ordered_spec s len dst now
  rw [hord.unique h] at hrun
  exact hrun

end IpLayerTop
