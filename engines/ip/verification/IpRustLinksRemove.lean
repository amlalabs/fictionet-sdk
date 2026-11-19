import IpRustLinks

/-! # Linked tables with several chains: taking a row out of one

The fragments table holds one chain per reassembly, so freeing a
reassembly takes rows out of one chain of a table that holds many.

* `remove_in`: `IpRust.remove_chain` for a table holding the chains
  `pre ++ c :: post`. Relinking around the row at position `k` of `c` gives a
  well formed table holding `pre ++ c' :: post`, `c'` holds `xs.eraseIdx k`,
  and every other chain keeps its rows and what it holds.
* `LinksOk.drop_empty`: an empty chain can be dropped from the list.
* `free_chain_spec`: the translated `reassembly::free_chain` on a chain of
  such a table frees every row of it, leaving the other chains as they were.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section RemoveIn

variable {T : Type} {N : Usize}

/-- The rows of every chain of `cs`, in order. -/
theorem flatMap_split (l : types.Links T N) (pre post : List types.Chain) (c : types.Chain) :
    (pre ++ c :: post).flatMap (rowsOf l) =
      pre.flatMap (rowsOf l) ++ (rowsOf l c ++ post.flatMap (rowsOf l)) := by
  simp [List.flatMap_append]

/-- `remove_chain` for a table with several chains: taking the row at
position `k` out of chain `c` of a well formed table holding the chains
`pre ++ c :: post` leaves a well formed table holding `pre ++ c' :: post`,
whose chain `c'` holds `xs.eraseIdx k`; every other chain keeps its rows and
what it holds. -/
theorem remove_in (l l' : types.Links T N) (pre post : List types.Chain) (c c' : types.Chain)
    (xs : List T) (k : Nat)
    (ok : LinksOk l (pre ++ c :: post)) (holds : ChainHolds l c xs) (hk : k < xs.length)
    (r : Nat) (hr : (rowsOf l c)[k]? = some r)
    (rem : Removed l l' r (prevOf l r) (nextOf l r))
    (head : c'.head.val = if prevOf l r < N.val then c.head.val else nextOf l r)
    (tail : c'.tail.val = if nextOf l r < N.val then c.tail.val else prevOf l r)
    (clen : c'.len.val = c.len.val - 1) :
    LinksOk l' (pre ++ c' :: post) ∧ ChainHolds l' c' (xs.eraseIdx k) ∧
      rowsOf l' c' = (rowsOf l c).eraseIdx k ∧
      ∀ d ∈ pre ++ post, rowsOf l' d = rowsOf l d ∧
        ∀ ys, ChainHolds l d ys → ChainHolds l' d ys := by
  -- The old chain `R`, its length and its rows, and the other chains' rows.
  have split := flatMap_split l pre post c
  have ndAll : (pre.flatMap (rowsOf l) ++ (rowsOf l c ++ post.flatMap (rowsOf l))).Nodup := by
    rw [← split]; exact ok.disjoint
  have nd : (rowsOf l c).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp ndAll).2.1).1
  have memF : ∀ x, x ∈ rowsOf l c → x ∈ (pre ++ c :: post).flatMap (rowsOf l) := by
    intro x hx; rw [split]; simp [hx]
  have apart : ∀ d ∈ pre ++ post, ∀ x ∈ rowsOf l d, x ∉ rowsOf l c := by
    intro d hd x hx hc
    rcases List.mem_append.mp hd with hd | hd
    · have xp : x ∈ pre.flatMap (rowsOf l) := List.mem_flatMap.mpr ⟨d, hd, hx⟩
      exact (List.nodup_append.mp ndAll).2.2 x xp x (by simp [hc]) rfl
    · have xq : x ∈ post.flatMap (rowsOf l) := List.mem_flatMap.mpr ⟨d, hd, hx⟩
      exact (List.nodup_append.mp (List.nodup_append.mp ndAll).2.1).2.2 x hc x xq rfl
  have hlen : (rowsOf l c).length = xs.length := by
    rw [rowsOf, chainRows_length, holds.length]
  have clenx : c.len.val = xs.length := holds.length
  have lenPos : 1 ≤ l.len.val := by
    have cnt := ok.count
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at cnt
    omega
  have get : ∀ i, i < xs.length → ∃ x, (rowsOf l c)[i]? = some x ∧ x < l.fresh.val ∧
      ∃ v, l.items.val[x]? = some (some v) ∧ xs[i]? = some v := by
    intro i hi
    obtain ⟨x, hx, hv⟩ := holds.items i hi
    refine ⟨x, hx, ok.below x (memF _ (List.mem_of_getElem? hx)), xs[i], hv, by simp [hi]⟩
  have fresh_le := ok.fresh
  have mem_get : ∀ x, x ∈ rowsOf l c → ∃ i : Nat, (rowsOf l c)[i]? = some x := by
    intro x hx
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
    exact ⟨i, by rw [List.getElem?_eq_getElem hi, e]⟩
  have r_lt : r < l.fresh.val := ok.below r (memF _ (List.mem_of_getElem? hr))
  -- The neighbors of `r`.
  have before_of : 0 < k → (rowsOf l c)[k - 1]? = some (prevOf l r) := by
    intro pos
    have p := holds.prev (k - 1) (by rw [hlen]; omega)
    have h1 : (rowsOf l c)[k - 1 + 1]'(by rw [hlen]; omega) = r := by
      have : k - 1 + 1 = k := by omega
      simp only [this]
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at hr
      exact Option.some.inj hr
    rw [h1] at p
    rw [List.getElem?_eq_getElem (by rw [hlen]; omega), p]
  have before_none : k = 0 → N.val ≤ prevOf l r := by
    intro z
    subst z
    apply holds.first r
    rw [List.head?_eq_getElem?]
    exact hr
  have after_of : k + 1 < xs.length → (rowsOf l c)[k + 1]? = some (nextOf l r) :=
    fun h => chain_succ l c k (by omega) r hr
  have after_none : xs.length ≤ k + 1 → N.val ≤ nextOf l r := by
    intro h
    have e := holds.ends
    rw [chainEnd_eq] at e
    have hk' : k = c.len.val - 1 := by omega
    have hr' := hr
    unfold rowsOf at hr'
    rw [chainRows_get] at hr'
    simp only [show k < c.len.val by omega, ↓reduceIte, Option.some.injEq] at hr'
    rw [show c.len.val = k + 1 by omega, Function.iterate_succ_apply', hr'] at e
    exact e
  have rowN : ∀ (i x : Nat), (rowsOf l c)[i]? = some x → x < N.val := by
    intro i x hx
    have := ok.below x (memF _ (List.mem_of_getElem? hx))
    omega
  -- `before` and `after` as positions.
  have not_before : ∀ (i x : Nat), (rowsOf l c)[i]? = some x → i + 1 ≠ k →
      ¬ (x = prevOf l r ∧ prevOf l r < N.val) := by
    rintro i x hx ne ⟨e, lt⟩
    by_cases pos : 0 < k
    · rw [e] at hx
      have := nodup_get nd hx (before_of pos)
      omega
    · have := before_none (by omega); omega
  have not_after : ∀ (i x : Nat), (rowsOf l c)[i]? = some x → i ≠ k + 1 →
      ¬ (x = nextOf l r ∧ nextOf l r < N.val) := by
    rintro i x hx ne ⟨e, lt⟩
    by_cases more : k + 1 < xs.length
    · rw [e] at hx
      have := nodup_get nd hx (after_of more)
      omega
    · have := after_none (by omega); omega
  have not_r : ∀ (i x : Nat), (rowsOf l c)[i]? = some x → i ≠ k → x ≠ r := by
    intro i x hx ne e
    rw [e] at hx
    exact ne (nodup_get nd hx hr)
  -- The new chain.
  obtain ⟨R', hR'⟩ : ∃ R', R' = (rowsOf l c).eraseIdx k := ⟨_, rfl⟩
  have lenR' : R'.length = xs.length - 1 := by
    rw [hR', List.length_eraseIdx_of_lt (by omega), hlen]
  have getR' : ∀ i, R'[i]? = if i < k then (rowsOf l c)[i]? else (rowsOf l c)[i + 1]? :=
    fun i => by rw [hR']; exact List.getElem?_eraseIdx
  have key : ∀ i, i < xs.length - 1 → R'[i]? = some ((nextOf l')^[i] c'.head.val) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [getR', Function.iterate_zero_apply, head]
      by_cases pos : 0 < k
      · have lt := rowN (k - 1) _ (before_of pos)
        simp only [pos, ↓reduceIte, lt]
        unfold rowsOf
        rw [chainRows_get]
        simp [show 0 < c.len.val by omega]
      · have nb := before_none (by omega)
        simp only [show ¬ 0 < k by omega, ↓reduceIte, show ¬ prevOf l r < N.val by omega]
        rw [show k = 0 by omega] at after_of
        exact after_of (by omega)
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      rw [Function.iterate_succ_apply']
      generalize (nextOf l')^[i] c'.head.val = y at prev ⊢
      rw [getR'] at prev ⊢
      by_cases a : i + 1 < k
      · simp only [show i < k by omega, a, ↓reduceIte] at prev ⊢
        rw [chain_succ l c i (by omega) y prev, rem.next]
        simp only [not_r i y prev (by omega), ↓reduceIte, not_before i y prev (by omega)]
      · by_cases b : i + 1 = k
        · simp only [show i < k by omega, a, ↓reduceIte] at prev ⊢
          have hb := before_of (by omega)
          rw [show k - 1 = i by omega, prev] at hb
          have yb : y = prevOf l r := Option.some.inj hb
          have lt := rowN i y prev
          rw [show i + 1 + 1 = k + 1 by omega, after_of (by omega), rem.next]
          rw [ite_no (not_r i y prev (by omega)), ite_yes ⟨yb, yb ▸ lt⟩]
        · simp only [show ¬ i < k by omega, a, ↓reduceIte] at prev ⊢
          rw [chain_succ l c (i + 1) (by omega) y prev, rem.next]
          simp only [not_r (i + 1) y prev (by omega), ↓reduceIte,
            not_before (i + 1) y prev (by omega)]
  have rowsR' : rowsOf l' c' = R' := by
    unfold rowsOf
    apply chainRows_of l' _ _ R' (by rw [lenR', clen, clenx])
    intro i hi
    exact key i (by rw [clen, clenx] at hi; exact hi)
  have ndR' : R'.Nodup := hR' ▸ nd.eraseIdx k
  have memR' : ∀ x, x ∈ R' ↔ x ∈ rowsOf l c ∧ x ≠ r := by
    intro x
    rw [hR', List.mem_eraseIdx_iff_getElem?]
    constructor
    · rintro ⟨i, ne, hx⟩
      exact ⟨List.mem_of_getElem? hx, not_r i x hx ne⟩
    · rintro ⟨mem, ne⟩
      obtain ⟨i, hi⟩ := mem_get x mem
      refine ⟨i, fun e => ne ?_, hi⟩
      rw [e, hr] at hi
      exact (Option.some.inj hi).symm
  -- Items: every row but `r` keeps its item.
  have items_ne : ∀ j, j ≠ r → l'.items.val[j]? = l.items.val[j]? := by
    intro j ne; rw [rem.items]; simp [ne]
  -- The last row of the new chain, when there is one.
  have last : 0 < xs.length - 1 →
      ∃ z, R'[xs.length - 2]? = some z ∧ nextOf l' z ≥ N.val ∧
        (if nextOf l r < N.val then c.tail.val else prevOf l r) = z := by
    intro pos
    rw [getR']
    by_cases e : xs.length - 2 < k
    · -- `r` was the last row: the new last row is `before`.
      have kk : k = xs.length - 1 := by omega
      have hb := before_of (by omega)
      rw [show k - 1 = xs.length - 2 by omega] at hb
      simp only [e, ↓reduceIte]
      have na := after_none (by omega)
      refine ⟨prevOf l r, hb, ?_, by simp [show ¬ nextOf l r < N.val by omega]⟩
      rw [rem.next]
      have lt := rowN _ _ hb
      simp only [not_r _ _ hb (by omega), ↓reduceIte, lt, and_self]
      omega
    · simp only [e, ↓reduceIte, show xs.length - 2 + 1 = xs.length - 1 by omega]
      obtain ⟨z, hz, -⟩ := get (xs.length - 1) (by omega)
      have more : k + 1 < xs.length := by omega
      have alt := rowN _ _ (after_of more)
      refine ⟨z, hz, ?_, ?_⟩
      · rw [rem.next]
        simp only [not_r _ _ hz (by omega), ↓reduceIte, not_before _ _ hz (by omega)]
        have en := holds.ends
        rw [chainEnd_eq, show c.len.val = xs.length - 1 + 1 by omega,
          Function.iterate_succ_apply'] at en
        have hz' := hz
        unfold rowsOf at hz'
        rw [chainRows_get] at hz'
        simp only [show xs.length - 1 < c.len.val by omega, ↓reduceIte,
          Option.some.injEq] at hz'
        rw [hz'] at en
        exact en
      · simp only [alt, ↓reduceIte]
        rcases holds.tail with t | ⟨empty, -⟩
        · rw [List.getLast?_eq_getElem?, hlen] at t
          rw [hz] at t
          exact (Option.some.inj t).symm
        · rw [empty] at hlen; simp only [List.length_nil] at hlen; omega
  -- The free list: `r`, then the old free rows.
  have held_row : ∀ (i x : Nat), (rowsOf l c)[i]? = some x → i < xs.length →
      ∃ v, l.items.val[x]? = some (some v) := by
    intro i x hx hi
    obtain ⟨y, hy, -, v, hv, -⟩ := get i hi
    rw [hx] at hy
    rw [Option.some.inj hy]
    exact ⟨v, hv⟩
  have free_rows : ∀ x ∈ freeRows l, nextOf l' x = nextOf l x := by
    intro x hx
    obtain ⟨-, empty⟩ := ok.freeUsed x hx
    rw [rem.next]
    have xr : x ≠ r := by
      rintro rfl
      obtain ⟨v, hv⟩ := held_row k x hr hk
      rw [empty] at hv; cases hv
    have xb : ¬ (x = prevOf l r ∧ prevOf l r < N.val) := by
      rintro ⟨e, lt⟩
      by_cases pos : 0 < k
      · rw [← e] at lt
        have hb := before_of pos
        rw [← e] at hb
        obtain ⟨v, hv⟩ := held_row (k - 1) x hb (by omega)
        rw [empty] at hv; cases hv
      · have := before_none (by omega); omega
    rw [ite_no xr, ite_no xb]
  have r_free : r ∉ freeRows l := by
    intro hx
    obtain ⟨-, empty⟩ := ok.freeUsed r hx
    obtain ⟨v, hv⟩ := held_row k r hr hk
    rw [empty] at hv; cases hv
  have cnt : l'.fresh.val - l'.len.val = (l.fresh.val - l.len.val) + 1 := by
    rw [rem.fresh, rem.len]; have := ok.lenFresh; omega
  have freeR : freeRows l' = r :: freeRows l ∧
      chainEnd l' (l'.fresh.val - l'.len.val) l'.free.val =
        chainEnd l (l.fresh.val - l.len.val) l.free.val := by
    obtain ⟨a, b⟩ := chainRows_congr l l' (l.fresh.val - l.len.val) l.free.val free_rows
    have nr : nextOf l' r = l.free.val := by rw [rem.next]; simp
    unfold freeRows
    rw [cnt, rem.free]
    simp only [chainRows, chainEnd, nr, a, b, and_self]
  have prevR : ∀ (i x y : Nat), (rowsOf l c)[i]? = some x → (rowsOf l c)[i + 1]? = some y →
      prevOf l y = x := by
    intro i x y hx hy
    have lt : i + 1 < (rowsOf l c).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hy; cases hy
    have p := holds.prev i lt
    rw [List.getElem?_eq_getElem lt] at hy
    rw [List.getElem?_eq_getElem (by omega)] at hx
    rw [← Option.some.inj hy, p, Option.some.inj hx]
  have prev' : ∀ (i x y : Nat), R'[i]? = some x → R'[i + 1]? = some y → prevOf l' y = x := by
    intro i x y hx hy
    rw [getR'] at hx hy
    rw [rem.prev]
    by_cases a : i + 1 < k
    · simp only [show i < k by omega, a, ↓reduceIte] at hx hy
      rw [ite_no (not_r _ _ hy (by omega)), ite_no (not_after _ _ hy (by omega))]
      exact prevR i x y hx hy
    · by_cases b : i + 1 = k
      · simp only [show i < k by omega, a, ↓reduceIte] at hx hy
        rw [show i + 1 + 1 = k + 1 by omega] at hy
        have more : k + 1 < xs.length := by
          by_contra h; rw [List.getElem?_eq_none (by rw [hlen]; omega)] at hy; cases hy
        rw [after_of more] at hy
        have ya : y = nextOf l r := (Option.some.inj hy).symm
        have hb := before_of (by omega)
        rw [show k - 1 = i by omega, hx] at hb
        have lt := rowN _ _ (after_of more)
        rw [ite_no (by rw [ya]; exact not_r _ _ (after_of more) (by omega)), ya]
        simp only [lt, and_self, ↓reduceIte]
        exact (Option.some.inj hb).symm
      · simp only [show ¬ i < k by omega, a, ↓reduceIte] at hx hy
        rw [ite_no (not_r _ _ hy (by omega)), ite_no (not_after _ _ hy (by omega))]
        exact prevR (i + 1) x y hx hy
  have nlen : xs.length - 1 = (xs.eraseIdx k).length := by
    rw [List.length_eraseIdx_of_lt hk]
  -- The rows next to `r`, when they are rows, are in `c`.
  have r_in : r ∈ rowsOf l c := List.mem_of_getElem? hr
  have before_in : prevOf l r < N.val → prevOf l r ∈ rowsOf l c := by
    intro lt
    by_cases pos : 0 < k
    · exact List.mem_of_getElem? (before_of pos)
    · have := before_none (by omega); omega
  have after_in : nextOf l r < N.val → nextOf l r ∈ rowsOf l c := by
    intro lt
    by_cases more : k + 1 < xs.length
    · exact List.mem_of_getElem? (after_of more)
    · have := after_none (by omega); omega
  -- Rows outside `c` are not relinked.
  have next_out : ∀ x, x ∉ rowsOf l c → nextOf l' x = nextOf l x := by
    intro x hx
    rw [rem.next]
    have xr : x ≠ r := fun e => hx (e ▸ r_in)
    have xb : ¬ (x = prevOf l r ∧ prevOf l r < N.val) := fun ⟨e, lt⟩ => hx (e ▸ before_in lt)
    rw [ite_no xr, ite_no xb]
  have prev_out : ∀ x, x ∉ rowsOf l c → prevOf l' x = prevOf l x := by
    intro x hx
    rw [rem.prev]
    have xr : x ≠ r := fun e => hx (e ▸ r_in)
    have xa : ¬ (x = nextOf l r ∧ nextOf l r < N.val) := fun ⟨e, lt⟩ => hx (e ▸ after_in lt)
    rw [ite_no xr, ite_no xa]
  -- So every other chain keeps its rows, its end and what it holds.
  have others : ∀ d ∈ pre ++ post, rowsOf l' d = rowsOf l d ∧
      chainEnd l' d.len.val d.head.val = chainEnd l d.len.val d.head.val := fun d hd =>
    chainRows_congr l l' d.len.val d.head.val (fun x hx => next_out x (apart d hd x hx))
  have othersHold : ∀ d ∈ pre ++ post, ∀ ys, ChainHolds l d ys → ChainHolds l' d ys := by
    intro d hd ys h
    obtain ⟨rows, ends⟩ := others d hd
    have out : ∀ x ∈ rowsOf l d, x ∉ rowsOf l c := apart d hd
    refine { length := h.length, items := ?_, ends := ?_, tail := ?_, first := ?_, prev := ?_ }
    · intro i hi
      obtain ⟨x, hx, hv⟩ := h.items i hi
      refine ⟨x, by rw [rows]; exact hx, ?_⟩
      rw [items_ne x (fun e => out x (List.mem_of_getElem? hx) (e ▸ r_in))]
      exact hv
    · rw [ends]; exact h.ends
    · rw [rows]; exact h.tail
    · intro x hx
      rw [rows] at hx
      rw [prev_out x (out x (List.mem_of_mem_head? hx))]
      exact h.first x hx
    · intro i hi
      have hi' : i + 1 < (rowsOf l d).length := by rw [← rows]; exact hi
      have e1 : (rowsOf l' d)[i + 1] = (rowsOf l d)[i + 1] := by simp [rows]
      have e0 : (rowsOf l' d)[i] = (rowsOf l d)[i] := by simp [rows]
      rw [e1, e0, prev_out _ (out _ (List.getElem_mem _))]
      exact h.prev i hi'
  -- The table's rows: those of the other chains, then `R'`.
  have flat' : (pre ++ c' :: post).flatMap (rowsOf l') =
      pre.flatMap (rowsOf l) ++ (R' ++ post.flatMap (rowsOf l)) := by
    rw [flatMap_split l' pre post c', rowsR']
    have p1 : pre.flatMap (rowsOf l') = pre.flatMap (rowsOf l) := by
      apply List.flatMap_congr
      intro d hd; exact (others d (List.mem_append_left _ hd)).1
    have p2 : post.flatMap (rowsOf l') = post.flatMap (rowsOf l) := by
      apply List.flatMap_congr
      intro d hd; exact (others d (List.mem_append_right _ hd)).1
    rw [p1, p2]
  have r_out : ∀ d ∈ pre ++ post, r ∉ rowsOf l d := fun d hd hx => apart d hd r hx r_in
  have memNew : ∀ j, j ∈ (pre ++ c' :: post).flatMap (rowsOf l') ↔
      j ∈ (pre ++ c :: post).flatMap (rowsOf l) ∧ j ≠ r := by
    intro j
    rw [flat', split]
    simp only [List.mem_append, memR', List.mem_flatMap]
    constructor
    · rintro (⟨d, hd, hj⟩ | ⟨hj, ne⟩ | ⟨d, hd, hj⟩)
      · exact ⟨Or.inl ⟨d, hd, hj⟩, fun e => r_out d (List.mem_append_left _ hd) (e ▸ hj)⟩
      · exact ⟨Or.inr (Or.inl hj), ne⟩
      · exact ⟨Or.inr (Or.inr ⟨d, hd, hj⟩), fun e => r_out d (List.mem_append_right _ hd) (e ▸ hj)⟩
    · rintro ⟨(h | h | h), ne⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, ne⟩)
      · exact Or.inr (Or.inr h)
  have sub' : List.Sublist R' (rowsOf l c) := hR' ▸ List.eraseIdx_sublist _ _
  refine ⟨{ fresh := ?_, disjoint := ?_, count := ?_, held := ?_, below := ?_, unused := ?_
            freeDistinct := ?_, freeUsed := ?_, freeEnds := ?_, lenFresh := ?_ },
          { length := ?_, items := ?_, ends := ?_, tail := ?_, first := ?_, prev := ?_ },
          rowsR'.trans hR', fun d hd => ⟨(others d hd).1, othersHold d hd⟩⟩
  · rw [rem.fresh]; exact ok.fresh
  · rw [flat']
    exact ((List.Sublist.refl _).append (sub'.append (List.Sublist.refl _))).nodup ndAll
  · have cnt := ok.count
    have c1 : 1 ≤ c.len.val := by rw [clenx]; omega
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at cnt ⊢
    rw [rem.len, clen, cnt]
    clear * - c1
    omega
  · intro j hj
    rw [memNew]
    by_cases jr : j = r
    · subst jr
      rw [rem.items]
      simp
    · rw [items_ne j jr, ok.held j hj]
      simp [jr]
  · intro j hj
    rw [memNew] at hj
    rw [rem.fresh]
    exact ok.below j hj.1
  · intro j hf hN
    rw [rem.fresh] at hf
    rw [items_ne j (by omega)]
    exact ok.unused j hf hN
  · rw [freeR.1]
    exact List.nodup_cons.mpr ⟨r_free, ok.freeDistinct⟩
  · intro j hj
    rw [freeR.1] at hj
    rcases List.mem_cons.mp hj with e | hj
    · subst e
      exact ⟨by rw [rem.fresh]; exact r_lt, by rw [rem.items]; simp⟩
    · obtain ⟨lt, e⟩ := ok.freeUsed j hj
      have jr : j ≠ r := fun h => r_free (h ▸ hj)
      exact ⟨by rw [rem.fresh]; exact lt, by rw [items_ne j jr]; exact e⟩
  · rw [freeR.2]; exact ok.freeEnds
  · rw [rem.len, rem.fresh]; have := ok.lenFresh; omega
  · rw [clen, clenx, nlen]
  · intro i hi
    have hi' : i < xs.length - 1 := by omega
    rw [rowsR']
    by_cases a : i < k
    · obtain ⟨x, hx, -, v, hv, hxs⟩ := get i (by omega)
      refine ⟨x, by rw [getR']; simp [a, hx], ?_⟩
      rw [items_ne x (not_r i x hx (by omega)), hv]
      have e : (xs.eraseIdx k)[i]? = some v := by rw [List.getElem?_eraseIdx]; simp [a, hxs]
      rw [List.getElem?_eq_getElem hi] at e
      rw [Option.some.inj e]
    · obtain ⟨x, hx, -, v, hv, hxs⟩ := get (i + 1) (by clear * - hi' a; omega)
      refine ⟨x, by rw [getR']; simp [a, hx], ?_⟩
      rw [items_ne x (not_r (i + 1) x hx (by omega)), hv]
      have e : (xs.eraseIdx k)[i]? = some v := by rw [List.getElem?_eraseIdx]; simp [a, hxs]
      rw [List.getElem?_eq_getElem hi] at e
      rw [Option.some.inj e]
  · rw [chainEnd_eq, clen, clenx]
    by_cases pos : 0 < xs.length - 1
    · obtain ⟨z, hz, nz, -⟩ := last pos
      have kz := key (xs.length - 2) (by clear * - pos; omega)
      rw [hz] at kz
      rw [show xs.length - 1 = xs.length - 2 + 1 by clear * - pos; omega, Function.iterate_succ_apply',
        ← Option.some.inj kz]
      exact nz
    · rw [show xs.length - 1 = 0 by omega, Function.iterate_zero_apply, head]
      have nb := before_none (by clear * - pos hk; omega)
      have na := after_none (by clear * - pos hk; omega)
      simp only [show ¬ prevOf l r < N.val by omega, ↓reduceIte]
      exact na
  · rw [rowsR']
    by_cases pos : 0 < xs.length - 1
    · left
      rw [List.getLast?_eq_getElem?, lenR', show xs.length - 1 - 1 = xs.length - 2 by omega]
      obtain ⟨z, hz, -, tz⟩ := last pos
      rw [hz, tail, tz]
    · right
      refine ⟨List.eq_nil_of_length_eq_zero (by omega), ?_⟩
      have nb := before_none (by clear * - pos hk; omega)
      have na := after_none (by clear * - pos hk; omega)
      rw [tail]
      simp only [show ¬ nextOf l r < N.val by omega, ↓reduceIte]
      exact nb
  · intro x hx
    rw [rowsR', List.head?_eq_getElem?, getR'] at hx
    rw [rem.prev]
    by_cases pos : 0 < k
    · simp only [pos, ↓reduceIte] at hx
      rw [ite_no (not_r _ _ hx (by omega)), ite_no (not_after _ _ hx (by omega))]
      apply holds.first x
      rw [List.head?_eq_getElem?]
      exact hx
    · simp only [pos, ↓reduceIte, Nat.zero_add] at hx
      have k0 : k = 0 := by omega
      subst k0
      have more : 0 + 1 < xs.length := by
        by_contra h; rw [List.getElem?_eq_none (by rw [hlen]; omega)] at hx; cases hx
      rw [after_of more] at hx
      have xa : x = nextOf l r := (Option.some.inj hx).symm
      have lt := rowN _ _ (after_of more)
      rw [ite_no (by rw [xa]; exact not_r _ _ (after_of more) (by omega)), xa]
      simp only [lt, and_self, ↓reduceIte]
      exact before_none rfl
  · intro i hi
    have e1 := List.getElem?_eq_getElem hi
    have e0 := List.getElem?_eq_getElem (show i < (rowsOf l' c').length by omega)
    generalize (rowsOf l' c')[i + 1] = y at e1 ⊢
    generalize (rowsOf l' c')[i] = x at e0 ⊢
    rw [rowsR'] at e1 e0
    exact prev' i x y e0 e1

end RemoveIn

section FreeChain

variable {T : Type} {N : Usize}

/-- An empty chain holds no row: it can be dropped from a table's chains. -/
theorem LinksOk.drop_empty {l : types.Links T N} {pre post : List types.Chain} {c : types.Chain}
    (ok : LinksOk l (pre ++ c :: post)) (empty : c.len.val = 0) : LinksOk l (pre ++ post) := by
  have rc : rowsOf l c = [] := by unfold rowsOf; rw [empty]; rfl
  have e : (pre ++ c :: post).flatMap (rowsOf l) = (pre ++ post).flatMap (rowsOf l) := by
    rw [flatMap_split, rc]; simp [List.flatMap_append]
  refine { fresh := ok.fresh, disjoint := ?_, count := ?_, held := ?_, below := ?_
           unused := ok.unused, freeDistinct := ok.freeDistinct, freeUsed := ok.freeUsed
           freeEnds := ok.freeEnds, lenFresh := ok.lenFresh }
  · rw [← e]; exact ok.disjoint
  · have cnt := ok.count
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, empty,
      Nat.zero_add] at cnt ⊢
    exact cnt
  · intro r hr; rw [← e]; exact ok.held r hr
  · intro r hr; rw [← e] at hr; exact ok.below r hr

/-- The first row of a chain holding something is its head. -/
theorem rowsOf_head (l : types.Links T N) (c : types.Chain) (pos : 0 < c.len.val) :
    (rowsOf l c)[0]? = some c.head.val := by
  unfold rowsOf
  rw [chainRows_get]
  simp [pos]

/-- `free_chain`'s loop, from `k` of `n` removals, on chain `c` of a well
formed table holding `pre ++ c :: post`, where `c` holds the `n - k` items
`xs`: it frees every row of `c`, and the table holds the other chains as they
were. -/
theorem free_chain_loop_spec {B : Type} {F : Usize} (pre post : List types.Chain) :
    ∀ (xs : List (engine.Fragment B)) (l : types.Links (engine.Fragment B) F) (c : types.Chain)
      (k n : Usize),
      LinksOk l (pre ++ c :: post) → ChainHolds l c xs → n.val = k.val + xs.length →
      ∃ l', reassembly.free_chain_loop l c k n = ok l' ∧ LinksOk l' (pre ++ post) ∧
        ∀ d ∈ pre ++ post, rowsOf l' d = rowsOf l d ∧
          ∀ ys, ChainHolds l d ys → ChainHolds l' d ys
  | [], l, c, k, n, hok, holds, hn => by
    rw [reassembly.free_chain_loop]
    have nk : ¬ k < n := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at hn; omega
    simp only [nk, ↓reduceIte]
    exact ⟨l, rfl, hok.drop_empty (by rw [holds.length]; rfl), fun d _ => ⟨rfl, fun _ h => h⟩⟩
  | x :: rest, l, c, k, n, hok, holds, hn => by
    rw [reassembly.free_chain_loop]
    have kn : k < n := (UScalar.lt_equiv _ _).mpr (by simp at hn; omega)
    have pos : 0 < c.len.val := by rw [holds.length]; simp
    have h0 := rowsOf_head l c pos
    obtain ⟨r, hr, hv⟩ := holds.items 0 (by simp)
    rw [h0] at hr
    cases hr
    have mem : c.head.val ∈ (pre ++ c :: post).flatMap (rowsOf l) := by
      rw [flatMap_split]; simp [List.mem_of_getElem? h0]
    have hN : c.head.val < F.val := by have := hok.below _ mem; have := hok.fresh; omega
    have llen : 0 < l.len.val := by
      have cnt := hok.count
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at cnt
      omega
    obtain ⟨l1, c1, hrem, rem, head, tail, clen⟩ := remove_spec l c c.head x hN hv pos llen
    obtain ⟨ok1, holds1, -, others1⟩ := remove_in l l1 pre post c c1 (x :: rest) 0 hok holds
      (by simp) c.head.val h0 rem head tail clen
    obtain ⟨k1, hk1, hk1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    obtain ⟨l2, run, ok2, others2⟩ := free_chain_loop_spec pre post rest l1 c1 k1 n ok1
      (by simpa using holds1) (by simp at hn hk1v ⊢; omega)
    refine ⟨l2, by simp [kn, hrem, hk1, run], ok2, fun d hd => ?_⟩
    obtain ⟨r1, h1⟩ := others1 d hd
    obtain ⟨r2, h2⟩ := others2 d hd
    exact ⟨r2.trans r1, fun ys h => h2 ys (h1 ys h)⟩

/-- `free_chain` on chain `c` of a well formed table holding
`pre ++ c :: post`: every row of `c` is freed, and the table holds the other
chains as they were. -/
theorem free_chain_spec {B : Type} {F : Usize} (pre post : List types.Chain)
    (xs : List (engine.Fragment B)) (l : types.Links (engine.Fragment B) F) (c : types.Chain)
    (hok : LinksOk l (pre ++ c :: post)) (holds : ChainHolds l c xs) :
    ∃ l', reassembly.free_chain l c = ok l' ∧ LinksOk l' (pre ++ post) ∧
      ∀ d ∈ pre ++ post, rowsOf l' d = rowsOf l d ∧
        ∀ ys, ChainHolds l d ys → ChainHolds l' d ys :=
  free_chain_loop_spec pre post xs l c 0#usize c.len hok holds (by rw [holds.length]; simp)

end FreeChain

end IpRust

#print axioms IpRust.remove_in
#print axioms IpRust.LinksOk.drop_empty
#print axioms IpRust.free_chain_spec
