import IpRustView

/-! # Linked tables: taking a row out of a chain

`remove_chain`: when a table holding one chain is well formed (`LinksOk`)
and the chain holds `xs` (`ChainHolds`), relinking it around the row at
position `k` (the row's neighbors close over it, the row goes first on the
free list and holds nothing) gives a well formed table whose chain holds
`xs.eraseIdx k`. The relinking is stated by what it does to `next`, `prev`
and the items, which is what the translated `Links::remove` does
(`remove_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Chains

variable {T : Type} {N : Usize}

theorem chainRows_length (l : types.Links T N) (n h : Nat) : (chainRows l n h).length = n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp [chainRows, ih]

theorem chainRows_get (l : types.Links T N) (n h i : Nat) :
    (chainRows l n h)[i]? = if i < n then some ((nextOf l)^[i] h) else none := by
  induction n generalizing h i with
  | zero => simp [chainRows]
  | succ n ih =>
    cases i with
    | zero => simp [chainRows]
    | succ i =>
      simp only [chainRows, List.getElem?_cons_succ, ih, Function.iterate_succ_apply]
      split <;> split <;> first | rfl | omega

theorem chainEnd_eq (l : types.Links T N) (n h : Nat) : chainEnd l n h = (nextOf l)^[n] h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp [chainEnd, ih, Function.iterate_succ_apply]

/-- A list whose `i`-th entry is the row `i` steps along `next` from `h` is
the chain of `n` rows from `h`. -/
theorem chainRows_of (l : types.Links T N) (n h : Nat) (L : List Nat) (len : L.length = n)
    (at_ : ∀ i, i < n → L[i]? = some ((nextOf l)^[i] h)) : chainRows l n h = L := by
  apply List.ext_getElem?
  intro i
  rw [chainRows_get]
  split
  · rw [at_ i (by assumption)]
  · rw [List.getElem?_eq_none (by omega)]

/-- Rows whose `next` did not change keep the chain through them. -/
theorem chainRows_congr (l l' : types.Links T N) (n h : Nat)
    (agree : ∀ x ∈ chainRows l n h, nextOf l' x = nextOf l x) :
    chainRows l' n h = chainRows l n h ∧ chainEnd l' n h = chainEnd l n h := by
  induction n generalizing h with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have e : nextOf l' h = nextOf l h := agree h (by simp [chainRows])
    obtain ⟨a, b⟩ := ih (nextOf l h) (fun x hx => agree x (by simp [chainRows, hx]))
    simp only [chainRows, chainEnd, e, a, b, and_self]

theorem chain_succ (l : types.Links T N) (c : types.Chain) (i : Nat) (hi : i + 1 < c.len.val)
    (x : Nat) (hx : (rowsOf l c)[i]? = some x) : (rowsOf l c)[i + 1]? = some (nextOf l x) := by
  unfold rowsOf at hx ⊢
  rw [chainRows_get] at hx ⊢
  simp only [show i < c.len.val by omega, ↓reduceIte, Option.some.injEq] at hx
  simp only [hi, ↓reduceIte, Function.iterate_succ_apply', hx]

end Chains

section Remove

variable {T : Type} {N : Usize}

/-- What taking row `r` out of a chain does to a table, read through
`nextOf`, `prevOf` and the items: `before` and `after` are the row's
neighbors (at or past `N` for none). -/
structure Removed (l l' : types.Links T N) (r before after : Nat) : Prop where
  next : ∀ j, nextOf l' j =
    if j = r then l.free.val else if j = before ∧ before < N.val then after else nextOf l j
  prev : ∀ j, prevOf l' j =
    if j = r then endRow else if j = after ∧ after < N.val then before else prevOf l j
  items : ∀ j, l'.items.val[j]? = if j = r then some none else l.items.val[j]?
  free : l'.free.val = r
  fresh : l'.fresh.val = l.fresh.val
  len : l'.len.val = l.len.val - 1

theorem ite_no {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem ite_yes {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem nodup_get {R : List Nat} (nd : R.Nodup) {a b x : Nat} (ha : R[a]? = some x)
    (hb : R[b]? = some x) : a = b := by
  have la : a < R.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at ha; cases ha
  have lb : b < R.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
  rw [List.getElem?_eq_getElem la] at ha
  rw [List.getElem?_eq_getElem lb] at hb
  exact (List.Nodup.getElem_inj_iff nd).mp ((Option.some.inj ha).trans (Option.some.inj hb).symm)

/-- Taking the row at position `k` out of the one chain of a well formed
table leaves a well formed table whose chain holds the other items. -/
theorem remove_chain (l l' : types.Links T N) (c c' : types.Chain) (xs : List T) (k : Nat)
    (ok : LinksOk l [c]) (holds : ChainHolds l c xs) (hk : k < xs.length)
    (r : Nat) (hr : (rowsOf l c)[k]? = some r)
    (rem : Removed l l' r (prevOf l r) (nextOf l r))
    (head : c'.head.val = if prevOf l r < N.val then c.head.val else nextOf l r)
    (tail : c'.tail.val = if nextOf l r < N.val then c.tail.val else prevOf l r)
    (clen : c'.len.val = c.len.val - 1) :
    LinksOk l' [c'] ∧ ChainHolds l' c' (xs.eraseIdx k) ∧ rowsOf l' c' = (rowsOf l c).eraseIdx k := by
  -- The old chain `R`, its length and its rows.
  have rows1 : [c].flatMap (rowsOf l) = rowsOf l c := by simp
  have nd : (rowsOf l c).Nodup := by rw [← rows1]; exact ok.disjoint
  have hlen : (rowsOf l c).length = xs.length := by
    rw [rowsOf, chainRows_length, holds.length]
  have clenx : c.len.val = xs.length := holds.length
  have lenc : l.len.val = c.len.val := by simpa using ok.count
  have get : ∀ i, i < xs.length → ∃ x, (rowsOf l c)[i]? = some x ∧ x < l.fresh.val ∧
      ∃ v, l.items.val[x]? = some (some v) ∧ xs[i]? = some v := by
    intro i hi
    obtain ⟨x, hx, hv⟩ := holds.items i hi
    refine ⟨x, hx, ok.below x (by rw [rows1]; exact List.mem_of_getElem? hx), xs[i], hv, by simp [hi]⟩
  have fresh_le := ok.fresh
  have mem_get : ∀ x, x ∈ rowsOf l c → ∃ i : Nat, (rowsOf l c)[i]? = some x := by
    intro x hx
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
    exact ⟨i, by rw [List.getElem?_eq_getElem hi, e]⟩
  have r_lt : r < l.fresh.val := ok.below r (by rw [rows1]; exact List.mem_of_getElem? hr)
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
    have := ok.below x (by rw [rows1]; exact List.mem_of_getElem? hx)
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
  refine ⟨{ fresh := ?_, disjoint := ?_, count := ?_, held := ?_, below := ?_, unused := ?_
            freeDistinct := ?_, freeUsed := ?_, freeEnds := ?_, lenFresh := ?_ },
          { length := ?_, items := ?_, ends := ?_, tail := ?_, first := ?_, prev := ?_ },
          rowsR'.trans hR'⟩
  · rw [rem.fresh]; exact ok.fresh
  · simpa [rowsR'] using ndR'
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [rem.len, lenc, clen]
  · intro j hj
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rowsR', memR']
    by_cases jr : j = r
    · subst jr
      rw [rem.items]
      simp
    · rw [items_ne j jr, ok.held j hj]
      simp [jr]
  · intro j hj
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rowsR', memR'] at hj
    rw [rem.fresh]
    exact ok.below j (by simp [hj.1])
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

theorem getD_set_usize (a : List Usize) (i j : Nat) (v : Usize) (h : i < a.length) :
    (a.set i v).getD j types.END = if j = i then v else a.getD j types.END := by
  by_cases e : j = i
  · subst e; simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), e]

theorem index_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) :
    ∃ x, Array.index_usize v i = ok x ∧ v.val[i.val]? = some x := by
  obtain ⟨x, hx, e⟩ := TableProofs.ok_of_spec (Array.index_usize_spec v i (by simpa using h))
  exact ⟨x, hx, by rw [e]; simp⟩

theorem index_mut_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) :
    ∃ x, Array.index_mut_usize v i = ok (x, Aeneas.Std.Array.set v i) ∧ v.val[i.val]? = some x := by
  obtain ⟨x, hx, e⟩ := index_ok v i h
  exact ⟨x, by simp [Array.index_mut_usize, hx], e⟩

theorem update_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    Array.update v i x = ok (Aeneas.Std.Array.set v i x) := by
  obtain ⟨y, hy, e⟩ := TableProofs.ok_of_spec (Array.update_spec v i x (by simpa using h))
  rw [hy, e]

theorem index_mut_eq {α : Type} [Inhabited α] {n : Usize} (i : Usize) (h : i.val < n.val)
    (v : Array α n) : Array.index_mut_usize v i = ok (v.val[i.val]!, Aeneas.Std.Array.set v i) := by
  obtain ⟨x, hx, e⟩ := index_mut_ok v i h
  rw [hx]
  have : v.val[i.val]! = x := by
    rw [getElem!_pos v.val i.val (by have := v.property; omega)]
    rw [List.getElem?_eq_getElem (by have := v.property; omega)] at e
    exact Option.some.inj e
  rw [this]

theorem update_eq {α : Type} {n : Usize} (i : Usize) (h : i.val < n.val) (v : Array α n) (x : α) :
    Array.update v i x = ok (Aeneas.Std.Array.set v i x) := update_ok v i x h

theorem getD_of_get {a : List Usize} {j : Nat} {x : Usize} (h : a[j]? = some x) :
    a.getD j types.END = x := by
  simp [List.getD_eq_getElem?_getD, h]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The translated `Links::remove` on a held row `r` of a chain with rows:
it hands back the item and relinks the table as `Removed` says. -/
theorem remove_spec (l : types.Links T N) (c : types.Chain) (r : Usize) (x : T)
    (hr : r.val < N.val) (item : l.items.val[r.val]? = some (some x))
    (clen : 0 < c.len.val) (llen : 0 < l.len.val) :
    ∃ l' c', types.Links.remove l c r = ok (some x, l', c') ∧
      Removed l l' r.val (prevOf l r.val) (nextOf l r.val) ∧
      c'.head.val = (if prevOf l r.val < N.val then c.head.val else nextOf l r.val) ∧
      c'.tail.val = (if nextOf l r.val < N.val then c.tail.val else prevOf l r.val) ∧
      c'.len.val = c.len.val - 1 := by
  have rN : ¬ r ≥ N := fun h => by have := (UScalar.le_equiv _ _).mp h; omega
  obtain ⟨o, ho, hov⟩ := index_mut_ok l.items r hr
  rw [item] at hov
  cases hov
  obtain ⟨b, hb, hbv⟩ := index_ok l.prev r hr
  obtain ⟨a, ha, hav⟩ := index_ok l.next r hr
  have pb : prevOf l r.val = b.val := by unfold prevOf; rw [getD_of_get hbv]
  have na : nextOf l r.val = a.val := by unfold nextOf; rw [getD_of_get hav]
  have cl : c.len > 0#usize := (UScalar.lt_equiv _ _).mpr (by simpa using clen)
  have ll : ∀ (l1 : types.Links T N), l1.len = l.len → l1.len > 0#usize :=
    fun l1 e => (UScalar.lt_equiv _ _).mpr (by rw [e]; simpa using llen)
  have lenN : ∀ (v : Array Usize N), v.val.length = N.val := fun v => v.property
  rw [pb, na]
  unfold types.Links.remove types.Links.unlink
  simp only [rN, ↓reduceIte, ho, bind_ok, core.option.Option.take]
  simp only [ha, hb, bind_ok]
  obtain ⟨cl1, hcl1, hcl1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := c.len) (y := 1#usize) (by scalar_tac))
  obtain ⟨ll1, hll1, hll1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := l.len) (y := 1#usize) (by scalar_tac))
  have lp : l.len > 0#usize := (UScalar.lt_equiv _ _).mpr (by simpa using llen)
  have ip := index_mut_eq (α := Usize) r hr
  have nextN := l.next.property
  have prevN := l.prev.property
  by_cases bN : b ≥ N <;> by_cases aN : a ≥ N
  all_goals
    have bv : (b.val < N.val) ↔ ¬ b ≥ N := by
      constructor
      · intro h h'; have := (UScalar.le_equiv _ _).mp h'; omega
      · intro h; have : ¬ N.val ≤ b.val := fun h' => h ((UScalar.le_equiv _ _).mpr h'); omega
    have av : (a.val < N.val) ↔ ¬ a ≥ N := by
      constructor
      · intro h h'; have := (UScalar.le_equiv _ _).mp h'; omega
      · intro h; have : ¬ N.val ≤ a.val := fun h' => h ((UScalar.le_equiv _ _).mpr h'); omega
  all_goals
    first
    | (have aN' : a.val < N.val := av.mpr aN
       have up := update_eq (α := Usize) a aN')
    | skip
  all_goals
    first
    | (have bN' : b.val < N.val := bv.mpr bN
       have up' := update_eq (α := Usize) b bN'
       have ipb := index_mut_eq (α := Usize) b bN')
    | skip
  all_goals
    simp [bN, aN, ip, cl, hcl1, llen, hll1]
    try simp [up]
    try simp [up', ipb, hll1, llen]
    first
    | refine ⟨_, _, rfl, ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    | refine ⟨⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals simp [nextOf, prevOf, Aeneas.Std.Array.set_val_eq, getD_set_usize,
      nextN, prevN, hr, end_val, List.getElem?_set, hcl1v, hll1v, bv, av, bN, aN]
  all_goals (clear bv av ip ho; (try clear up); (try clear up' ipb); (try split_ifs) <;> (try omega) <;> (first | rfl | simp [Option.getD_some, end_val]))


set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The translated `Links::delete` on a held row `r` of a chain with rows: it
drops the item in place and relinks the table as `remove` does (`Removed`). -/
theorem delete_spec (l : types.Links T N) (c : types.Chain) (r : Usize) (x : T)
    (hr : r.val < N.val) (item : l.items.val[r.val]? = some (some x))
    (clen : 0 < c.len.val) (llen : 0 < l.len.val) :
    ∃ l' c', types.Links.delete l c r = ok (true, l', c') ∧
      Removed l l' r.val (prevOf l r.val) (nextOf l r.val) ∧
      c'.head.val = (if prevOf l r.val < N.val then c.head.val else nextOf l r.val) ∧
      c'.tail.val = (if nextOf l r.val < N.val then c.tail.val else prevOf l r.val) ∧
      c'.len.val = c.len.val - 1 := by
  have rN : ¬ r ≥ N := fun h => by have := (UScalar.le_equiv _ _).mp h; omega
  obtain ⟨o, ho, hov⟩ := index_mut_ok l.items r hr
  rw [item] at hov
  cases hov
  obtain ⟨b, hb, hbv⟩ := index_ok l.prev r hr
  obtain ⟨a, ha, hav⟩ := index_ok l.next r hr
  have pb : prevOf l r.val = b.val := by unfold prevOf; rw [getD_of_get hbv]
  have na : nextOf l r.val = a.val := by unfold nextOf; rw [getD_of_get hav]
  have cl : c.len > 0#usize := (UScalar.lt_equiv _ _).mpr (by simpa using clen)
  have ll : ∀ (l1 : types.Links T N), l1.len = l.len → l1.len > 0#usize :=
    fun l1 e => (UScalar.lt_equiv _ _).mpr (by rw [e]; simpa using llen)
  have lenN : ∀ (v : Array Usize N), v.val.length = N.val := fun v => v.property
  rw [pb, na]
  unfold types.Links.delete types.Links.unlink
  simp only [rN, ↓reduceIte, ho, bind_ok, core.option.Option.is_none, Bool.false_eq_true]
  simp only [ha, hb, bind_ok]
  obtain ⟨cl1, hcl1, hcl1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := c.len) (y := 1#usize) (by scalar_tac))
  obtain ⟨ll1, hll1, hll1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := l.len) (y := 1#usize) (by scalar_tac))
  have lp : l.len > 0#usize := (UScalar.lt_equiv _ _).mpr (by simpa using llen)
  have ip := index_mut_eq (α := Usize) r hr
  have nextN := l.next.property
  have prevN := l.prev.property
  by_cases bN : b ≥ N <;> by_cases aN : a ≥ N
  all_goals
    have bv : (b.val < N.val) ↔ ¬ b ≥ N := by
      constructor
      · intro h h'; have := (UScalar.le_equiv _ _).mp h'; omega
      · intro h; have : ¬ N.val ≤ b.val := fun h' => h ((UScalar.le_equiv _ _).mpr h'); omega
    have av : (a.val < N.val) ↔ ¬ a ≥ N := by
      constructor
      · intro h h'; have := (UScalar.le_equiv _ _).mp h'; omega
      · intro h; have : ¬ N.val ≤ a.val := fun h' => h ((UScalar.le_equiv _ _).mpr h'); omega
  all_goals
    first
    | (have aN' : a.val < N.val := av.mpr aN
       have up := update_eq (α := Usize) a aN')
    | skip
  all_goals
    first
    | (have bN' : b.val < N.val := bv.mpr bN
       have up' := update_eq (α := Usize) b bN'
       have ipb := index_mut_eq (α := Usize) b bN')
    | skip
  all_goals
    simp [bN, aN, ip, cl, hcl1, llen, hll1]
    try simp [up]
    try simp [up', ipb, hll1, llen]
    first
    | refine ⟨_, _, rfl, ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    | refine ⟨⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals simp [nextOf, prevOf, Aeneas.Std.Array.set_val_eq, getD_set_usize,
      nextN, prevN, hr, end_val, List.getElem?_set, hcl1v, hll1v, bv, av, bN, aN]
  all_goals (clear bv av ip ho; (try clear up); (try clear up' ipb); (try split_ifs) <;> (try omega) <;> (first | rfl | simp [Option.getD_some, end_val]))


theorem links_get_some {T : Type} {N : Usize} (l : types.Links T N) (row : Usize)
    (rq : row.val < N.val) (e : T) (h : l.items.val[row.val]? = some (some e)) :
    types.Links.get l row = ok (some e) := by
  unfold types.Links.get
  have notN : ¬ row ≥ N := fun g => by have := (UScalar.le_equiv _ _).mp g; omega
  obtain ⟨o, ho, hov⟩ := index_ok l.items row rq
  rw [h] at hov
  cases hov
  simp [notN, ho]

theorem links_get_end {T : Type} {N : Usize} (l : types.Links T N) (row : Usize)
    (big : row ≥ N) : types.Links.get l row = ok none := by
  unfold types.Links.get
  simp [big]

end Remove

end IpRust
