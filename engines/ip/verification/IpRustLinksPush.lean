import IpRustLinks

/-! # Linked tables: adding the last row

`Pushed` describes the table writes. `push_chain` proves that those writes
append an item and preserve the table and chain invariants. The allocation
and execution lemmas connect those writes to the translated Rust function,
giving `push_back_spec` when the table has room and its end marker fits. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Push

variable {T : Type} {N : Usize}

structure Pushed (l l' : types.Links T N) (c : types.Chain) (r follower : Nat)
    (x : T) : Prop where
  row : r = if l.free.val < N.val then l.free.val else l.fresh.val
  next : ∀ j, nextOf l' j = if j = r then follower else
    if j = c.tail.val ∧ c.tail.val < N.val then r else nextOf l j
  prev : ∀ j, prevOf l' j = if j = r then
    (if c.tail.val < N.val then c.tail.val else endRow) else prevOf l j
  items : ∀ j, l'.items.val[j]? = if j = r then some (some x) else l.items.val[j]?
  free : l'.free.val = if l.free.val < N.val then nextOf l l.free.val else l.free.val
  fresh : l'.fresh.val = if l.free.val < N.val then l.fresh.val else l.fresh.val + 1
  len : l'.len.val = l.len.val + 1

theorem chainRows_append_one (l : types.Links T N) (n h : Nat) :
    chainRows l (n + 1) h = chainRows l n h ++ [chainEnd l n h] := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change h :: chainRows l (n + 1) (nextOf l h) =
      (h :: chainRows l n (nextOf l h)) ++ [chainEnd l n (nextOf l h)]
    rw [ih]
    rfl

theorem chainEnd_succ (l : types.Links T N) (n h : Nat) :
    chainEnd l (n + 1) h = nextOf l (chainEnd l n h) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact ih (nextOf l h)

set_option linter.unusedSimpArgs false in
theorem push_chain (l l' : types.Links T N) (c c' : types.Chain) (xs : List T) (x : T)
    (ok : LinksOk l [c]) (holds : ChainHolds l c xs) (room : l.len.val < N.val)
    (sized : N.val ≤ endRow) (r follower : Nat)
    (push : Pushed l l' c r follower x)
    (follow : follower = if c.tail.val < N.val then nextOf l c.tail.val else c.head.val)
    (head : c'.head.val = if c.tail.val < N.val then c.head.val else r)
    (tail : c'.tail.val = r) (clen : c'.len.val = c.len.val + 1) :
    r < N.val ∧ l.items.val[r]? = some none ∧ r ∉ rowsOf l c ∧
      LinksOk l' [c'] ∧ ChainHolds l' c' (xs ++ [x]) ∧
      rowsOf l' c' = rowsOf l c ++ [r] := by
  have freshN := ok.fresh
  have lenfresh := ok.lenFresh
  have lenc : l.len.val = c.len.val := by simpa using ok.count
  have lenR : (rowsOf l c).length = c.len.val := chainRows_length l _ _
  have nd : (rowsOf l c).Nodup := by simpa using ok.disjoint
  have below : ∀ j ∈ rowsOf l c, j < l.fresh.val := by simpa using ok.below
  have freehead : 0 < l.fresh.val - l.len.val → l.free.val ∈ freeRows l := by
    intro h
    unfold freeRows
    rw [show l.fresh.val - l.len.val = (l.fresh.val - l.len.val - 1) + 1 by omega]
    simp [chainRows]
  have countfree : l.free.val < N.val ↔ 0 < l.fresh.val - l.len.val := by
    constructor
    · intro h
      by_contra z
      have en := ok.freeEnds
      rw [show l.fresh.val - l.len.val = 0 by omega] at en
      simp only [chainEnd] at en
      omega
    · intro h
      have := (ok.freeUsed _ (freehead h)).1
      omega
  have alloc : r < N.val ∧ l.items.val[r]? = some none := by
    rw [push.row]
    by_cases hf : l.free.val < N.val
    · rw [ite_yes hf]
      exact ⟨hf, (ok.freeUsed _ (freehead (countfree.mp hf))).2⟩
    · have z : l.fresh.val - l.len.val = 0 := by
        have := countfree.not.mp hf; omega
      have lt : l.fresh.val < N.val := by omega
      simp only [hf, ↓reduceIte]
      exact ⟨lt, ok.unused _ (by omega) lt⟩
  have rnot : r ∉ rowsOf l c := by
    intro mem
    obtain ⟨v, hv⟩ := (ok.held r alloc.1).mpr (by simpa using mem)
    rw [alloc.2] at hv
    cases hv
  have oldne : ∀ j ∈ rowsOf l c, j ≠ r := by
    intro j hj e; exact rnot (e ▸ hj)
  have last : 0 < c.len.val → (rowsOf l c)[c.len.val - 1]? = some c.tail.val := by
    intro pos
    rcases holds.tail with h | ⟨h, -⟩
    · simpa [List.getLast?_eq_getElem?, lenR] using h
    · have := congrArg List.length h; simp only [lenR, List.length_nil] at this; omega
  have tail_lt : c.tail.val < N.val ↔ 0 < c.len.val := by
    constructor
    · intro ht
      by_contra hp
      rcases holds.tail with h | ⟨_, h⟩
      · rw [List.getLast?_eq_getElem?, lenR,
          List.getElem?_eq_none (by omega)] at h
        cases h
      · omega
    · intro pos
      have := below _ (List.mem_of_getElem? (last pos)); omega
  have followerN : N.val ≤ follower := by
    rw [follow]
    by_cases pos : 0 < c.len.val
    · simp only [tail_lt.mpr pos, ↓reduceIte]
      have en := holds.ends
      rw [chainEnd_eq, show c.len.val = (c.len.val - 1) + 1 by omega,
        Function.iterate_succ_apply'] at en
      have ht := last pos
      unfold rowsOf at ht
      rw [chainRows_get] at ht
      simp only [show c.len.val - 1 < c.len.val by omega, ↓reduceIte,
        Option.some.injEq] at ht
      rw [ht] at en
      exact en
    · simp only [show ¬ c.tail.val < N.val from fun h => pos (tail_lt.mp h), ↓reduceIte]
      have en := holds.ends
      simpa [show c.len.val = 0 by omega, chainEnd] using en
  have nottail : ∀ i j, (rowsOf l c)[i]? = some j → i + 1 < c.len.val →
      j ≠ c.tail.val := by
    intro i j hj hi e
    rw [e] at hj
    have := nodup_get nd hj (last (by omega))
    omega
  have key : ∀ i, i < c.len.val →
      (rowsOf l c)[i]? = some ((nextOf l')^[i] c.head.val) := by
    intro i
    induction i with
    | zero => intro hi; simp [rowsOf, chainRows_get, hi]
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      rw [Function.iterate_succ_apply']
      generalize (nextOf l')^[i] c.head.val = j at prev ⊢
      rw [chain_succ l c i hi j prev, push.next]
      simp [oldne j (List.mem_of_getElem? prev), nottail i j prev hi]
  have rows_prefix : chainRows l' c.len.val c.head.val = rowsOf l c := by
    apply chainRows_of l' _ _ _ lenR
    exact key
  have endpoint : 0 < c.len.val → chainEnd l' c.len.val c.head.val = r := by
    intro pos
    have h := key (c.len.val - 1) (by omega)
    rw [last pos] at h
    rw [show c.len.val = (c.len.val - 1) + 1 by omega, chainEnd_succ, chainEnd_eq]
    rw [← Option.some.inj h, push.next]
    simp [oldne _ (List.mem_of_getElem? (last pos)), tail_lt.mpr pos]
  have rows : rowsOf l' c' = rowsOf l c ++ [r] := by
    unfold rowsOf
    rw [clen, head]
    by_cases pos : 0 < c.len.val
    · simp only [tail_lt.mpr pos, ↓reduceIte]
      rw [chainRows_append_one, rows_prefix, endpoint pos]
      rfl
    · simp [show c.len.val = 0 by omega,
        show ¬ c.tail.val < N.val from fun h => pos (tail_lt.mp h), chainRows]
  have items_ne : ∀ j, j ≠ r → l'.items.val[j]? = l.items.val[j]? := by
    intro j hj; rw [push.items]; simp [hj]
  have fresh' : l'.fresh.val ≤ N.val ∧ l.len.val + 1 ≤ l'.fresh.val ∧ r < l'.fresh.val ∧
      l.fresh.val ≤ l'.fresh.val := by
    rw [push.fresh, push.row]
    by_cases hf : l.free.val < N.val
    · have := countfree.mp hf
      have := (ok.freeUsed _ (freehead this)).1
      simp only [hf, ↓reduceIte]
      omega
    · have := countfree.not.mp hf
      simp only [hf, ↓reduceIte]
      omega
  have tailfree : ∀ j ∈ freeRows l, ¬ (j = c.tail.val ∧ c.tail.val < N.val) := by
    rintro j hj ⟨e, ht⟩
    have mem := List.mem_of_getElem? (last (tail_lt.mp ht))
    rw [← e] at mem
    obtain ⟨v, hv⟩ := (ok.held j (by omega)).mpr (by simpa using mem)
    rw [(ok.freeUsed j hj).2] at hv
    cases hv
  have freeR : (freeRows l').Nodup ∧
      (∀ j ∈ freeRows l', j < l'.fresh.val ∧ l'.items.val[j]? = some none) ∧
      N.val ≤ chainEnd l' (l'.fresh.val - l'.len.val) l'.free.val := by
    by_cases hf : l.free.val < N.val
    · have pos := countfree.mp hf
      have rr : r = l.free.val := by simp [push.row, hf]
      have fr : freeRows l = r :: chainRows l (l.fresh.val - l.len.val - 1) (nextOf l r) := by
        unfold freeRows
        conv_lhs => rw [show l.fresh.val - l.len.val = (l.fresh.val - l.len.val - 1) + 1 by omega]
        rw [chainRows, rr]
      have nr : r ∉ chainRows l (l.fresh.val - l.len.val - 1) (nextOf l r) := by
        exact (List.nodup_cons.mp (fr ▸ ok.freeDistinct)).1
      have congr := chainRows_congr l l' (l.fresh.val - l.len.val - 1) (nextOf l r) (by
        intro j hj
        have jr : j ≠ r := fun e => nr (e ▸ hj)
        have mem : j ∈ freeRows l := by rw [fr]; simp [hj]
        rw [push.next, ite_no jr, ite_no (tailfree j mem)])
      have cnt : l'.fresh.val - l'.len.val = l.fresh.val - l.len.val - 1 := by
        rw [push.fresh, push.len]; simp only [hf, ↓reduceIte]; omega
      have ff : l'.free.val = nextOf l r := by simp [push.free, hf, rr]
      have eq : freeRows l' = chainRows l (l.fresh.val - l.len.val - 1) (nextOf l r) := by
        unfold freeRows; rw [cnt, ff, congr.1]
      refine ⟨?_, ?_, ?_⟩
      · rw [eq]; exact (List.nodup_cons.mp (fr ▸ ok.freeDistinct)).2
      · intro j hj
        rw [eq] at hj
        have mem : j ∈ freeRows l := by rw [fr]; simp [hj]
        have used := ok.freeUsed j mem
        exact ⟨by omega, by rw [items_ne j (fun e => nr (e ▸ hj))]; exact used.2⟩
      · rw [cnt, ff, congr.2]
        have en := ok.freeEnds
        rw [show l.fresh.val - l.len.val = (l.fresh.val - l.len.val - 1) + 1 by omega,
          chainEnd, ← rr] at en
        exact en
    · have z : l.fresh.val - l.len.val = 0 := by have := countfree.not.mp hf; omega
      have cnt : l'.fresh.val - l'.len.val = 0 := by
        rw [push.fresh, push.len]; simp only [hf, ↓reduceIte]; omega
      simp only [freeRows, cnt, chainRows, List.nodup_nil, List.not_mem_nil, false_implies,
        forall_const, chainEnd, true_and]
      rw [push.free]; simp only [hf, ↓reduceIte]; omega
  refine ⟨alloc.1, alloc.2, rnot,
    { fresh := fresh'.1, disjoint := ?_, count := ?_, held := ?_, below := ?_, unused := ?_,
      freeDistinct := freeR.1, freeUsed := freeR.2.1, freeEnds := freeR.2.2,
      lenFresh := by rw [push.len]; exact fresh'.2.1 },
    { length := ?_, items := ?_, ends := ?_, tail := ?_, first := ?_, prev := ?_ }, rows⟩
  · simpa [rows, List.nodup_append] using And.intro nd oldne
  · simpa [push.len, clen] using lenc
  · intro j hj
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rows,
      List.mem_append, List.mem_singleton]
    by_cases jr : j = r
    · subst jr; simp [push.items]
    · rw [items_ne j jr, ok.held j hj]
      simp [jr]
  · intro j hj
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rows,
      List.mem_append, List.mem_singleton] at hj
    rcases hj with hj | rfl
    · have := below j hj; omega
    · exact fresh'.2.2.1
  · intro j hj hN
    rw [items_ne j (by omega)]
    exact ok.unused j (by omega) hN
  · simp [clen, holds.length]
  · intro i hi
    rw [rows]
    by_cases old : i < xs.length
    · obtain ⟨j, hj, hv⟩ := holds.items i old
      refine ⟨j, ?_, ?_⟩
      · simpa [List.getElem?_append, lenR, holds.length, old] using hj
      · rw [items_ne j (oldne j (List.mem_of_getElem? hj)), hv]
        simp [List.getElem_append_left, old]
    · have ix : i = xs.length := by simp only [List.length_append, List.length_singleton] at hi; omega
      subst ix
      refine ⟨r, ?_, ?_⟩
      · simp [List.getElem?_append, lenR, holds.length]
      · simp [push.items]
  · rw [chainEnd_eq, clen]
    have hr : (rowsOf l' c')[c.len.val]? = some r := by
      rw [rows]; simp [List.getElem?_append, lenR]
    unfold rowsOf at hr
    rw [chainRows_get] at hr
    simp only [clen, Nat.lt_add_one, ↓reduceIte, Option.some.injEq] at hr
    rw [Function.iterate_succ_apply', hr, push.next]
    simpa using followerN
  · left; rw [rows, tail]; simp
  · intro j hj
    rw [rows] at hj
    by_cases pos : 0 < c.len.val
    · have hjold : j ∈ (rowsOf l c).head? := by
        rw [List.head?_eq_getElem?] at hj ⊢
        rw [List.getElem?_append] at hj
        simpa [lenR, pos] using hj
      have mem : j ∈ rowsOf l c := List.mem_of_mem_head? hjold
      rw [push.prev, ite_no (oldne j mem)]
      exact holds.first j hjold
    · have empty : rowsOf l c = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [empty, List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hj
      subst hj
      rw [push.prev]
      simp only [ite_true, show ¬ c.tail.val < N.val from fun h => pos (tail_lt.mp h), ↓reduceIte]
      exact sized
  · intro i hi
    have e1 := List.getElem?_eq_getElem hi
    have e0 := List.getElem?_eq_getElem (show i < (rowsOf l' c').length by omega)
    generalize (rowsOf l' c')[i + 1] = b at e1 ⊢
    generalize (rowsOf l' c')[i] = a at e0 ⊢
    rw [rows, List.getElem?_append] at e1 e0
    by_cases old : i + 1 < c.len.val
    · simp only [lenR, old, show i < c.len.val by omega, ↓reduceIte] at e1 e0
      rw [push.prev, ite_no (oldne b (List.mem_of_getElem? e1))]
      have hp := holds.prev i (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at e1 e0
      simpa [← Option.some.inj e1, ← Option.some.inj e0] using hp
    · have ii : i + 1 = c.len.val := by rw [rows, List.length_append, lenR] at hi; simp at hi; omega
      simp only [lenR, show i < c.len.val by omega, ↓reduceIte] at e0
      simp [lenR, ii] at e1
      have ht := last (by omega)
      rw [show c.len.val - 1 = i by omega, e0] at ht
      have atail : a = c.tail.val := Option.some.inj ht
      rw [← e1, push.prev]
      simp [tail_lt.mpr (by omega), atail]

theorem take_free_room (l : types.Links T N) (c : types.Chain)
    (ok : LinksOk l [c]) (room : l.len.val < N.val) :
    ∃ (r ff fr : Usize),
      types.Links.take_free l = Result.ok (r, { l with free := ff, fresh := fr }) ∧
      r.val = (if l.free.val < N.val then l.free.val else l.fresh.val) ∧
      r.val < N.val ∧ l.items.val[r.val]? = some none ∧
      ff.val = (if l.free.val < N.val then nextOf l l.free.val else l.free.val) ∧
      fr.val = (if l.free.val < N.val then l.fresh.val else l.fresh.val + 1) := by
  have freshN := ok.fresh
  have lenfresh := ok.lenFresh
  by_cases hf : l.free.val < N.val
  · have flt : l.free < N := (UScalar.lt_equiv _ _).mpr hf
    have pos : 0 < l.fresh.val - l.len.val := by
      by_contra h
      have en := ok.freeEnds
      rw [show l.fresh.val - l.len.val = 0 by omega] at en
      simp only [chainEnd] at en
      omega
    have mem : l.free.val ∈ freeRows l := by
      unfold freeRows
      rw [show l.fresh.val - l.len.val = (l.fresh.val - l.len.val - 1) + 1 by omega]
      simp [chainRows]
    obtain ⟨ff, hff, hffv⟩ := index_ok l.next l.free hf
    refine ⟨l.free, ff, l.fresh, ?_, ?_, hf, (ok.freeUsed _ mem).2, ?_, ?_⟩
    · simp [types.Links.take_free, flt, hff]
    · simp [hf]
    · simp only [hf, ↓reduceIte, nextOf, getD_of_get hffv]
    · simp [hf]
  · have flt : ¬ l.free < N := fun h => hf ((UScalar.lt_equiv _ _).mp h)
    have eq : l.fresh.val = l.len.val := by
      by_contra ne
      have pos : 0 < l.fresh.val - l.len.val := by omega
      have mem : l.free.val ∈ freeRows l := by
        unfold freeRows
        rw [show l.fresh.val - l.len.val = (l.fresh.val - l.len.val - 1) + 1 by omega]
        simp [chainRows]
      have := (ok.freeUsed _ mem).1
      omega
    have freshlt : l.fresh.val < N.val := by omega
    have frlt : l.fresh < N := (UScalar.lt_equiv _ _).mpr freshlt
    obtain ⟨fr, hfr, hfrv⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := l.fresh) (y := 1#usize) (by scalar_tac))
    refine ⟨l.fresh, l.free, fr, ?_, ?_, freshlt,
      ok.unused _ (by omega) freshlt, ?_, ?_⟩
    · simp [types.Links.take_free, flt, frlt, hfr]
    · simp [hf]
    · simp [hf]
    · simpa [hf] using hfrv

theorem chain_tail_bounds (l : types.Links T N) (c : types.Chain) (xs : List T)
    (ok : LinksOk l [c]) (holds : ChainHolds l c xs) :
    (c.tail.val < N.val → c.tail.val ∈ rowsOf l c ∧ N.val ≤ nextOf l c.tail.val) ∧
    (N.val ≤ c.tail.val → c.len.val = 0 ∧ N.val ≤ c.head.val) := by
  have lenR : (rowsOf l c).length = c.len.val := chainRows_length l _ _
  rcases holds.tail with last | ⟨empty, tailN⟩
  · have mem : c.tail.val ∈ rowsOf l c := List.mem_of_getLast? last
    have ht : c.tail.val < N.val := by
      have := ok.below _ (by simpa using mem)
      have := ok.fresh
      omega
    refine ⟨fun _ => ⟨mem, ?_⟩, fun h => False.elim (by omega)⟩
    have pos : 0 < c.len.val := by
      by_contra h
      rw [List.getLast?_eq_getElem?, lenR, List.getElem?_eq_none (by omega)] at last
      cases last
    rw [List.getLast?_eq_getElem?, lenR, rowsOf, chainRows_get] at last
    simp only [show c.len.val - 1 < c.len.val by omega, ↓reduceIte, Option.some.injEq] at last
    have en := holds.ends
    rw [chainEnd_eq, show c.len.val = c.len.val - 1 + 1 by omega,
      Function.iterate_succ_apply', last] at en
    exact en
  · have z : c.len.val = 0 := by have := congrArg List.length empty; simpa [lenR] using this
    refine ⟨fun h => False.elim (by omega), fun _ => ⟨z, ?_⟩⟩
    simpa [z, chainEnd] using holds.ends

set_option linter.unusedSimpArgs false in
theorem push_back_effect (l : types.Links T N) (c : types.Chain) (xs : List T) (x : T)
    (ok : LinksOk l [c]) (holds : ChainHolds l c xs) (room : l.len.val < N.val) :
    ∃ r l' c', types.Links.push_back l c x = Result.ok (core.result.Result.Ok r, l', c') ∧
      Pushed l l' c r.val
        (if c.tail.val < N.val then nextOf l c.tail.val else c.head.val) x ∧
      c'.head.val = (if c.tail.val < N.val then c.head.val else r.val) ∧
      c'.tail.val = r.val ∧ c'.len.val = c.len.val + 1 := by
  obtain ⟨r, ff, fr, taken, rv, rN, empty, ffv, frv⟩ := take_free_room l c ok room
  have lenc : l.len.val = c.len.val := by simpa using ok.count
  obtain ⟨cl, clrun, clval⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := c.len) (y := 1#usize) (by scalar_tac))
  obtain ⟨ll, llrun, llval⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := l.len) (y := 1#usize) (by scalar_tac))
  have rnval : ¬ N.val ≤ r.val := by omega
  have bounds := chain_tail_bounds l c xs ok holds
  have nextN := l.next.property
  have prevN := l.prev.property
  unfold types.Links.push_back types.Links.insert_after
  simp only [taken, bind_ok]
  by_cases ht : c.tail.val < N.val
  · have tn : ¬ c.tail ≥ N := fun h => by have := (UScalar.le_equiv _ _).mp h; omega
    have tailmem := (bounds.1 ht).1
    have rt : r.val ≠ c.tail.val := by
      intro e
      obtain ⟨v, hv⟩ := (ok.held r.val rN).mpr (by simpa [e] using tailmem)
      rw [empty] at hv
      cases hv
    obtain ⟨f, findex, fvalue⟩ := index_ok l.next c.tail ht
    have fv : f.val = nextOf l c.tail.val := by unfold nextOf; rw [getD_of_get fvalue]
    have felem : l.next.val[c.tail.val]'(by omega) = f := by
      rw [List.getElem?_eq_getElem (by omega)] at fvalue
      exact Option.some.inj fvalue
    have fn : N.val ≤ f.val := by rw [fv]; exact (bounds.1 ht).2
    simp [rnval, rN, tn, findex, massert, index_mut_eq r rN, update_eq r rN,
      update_eq c.tail ht, fn, clrun, llrun]
    refine ⟨⟨rv, fun j => ?_, fun j => ?_, fun j => ?_, ffv, frv, ?_⟩, ?_, ?_⟩
    all_goals simp [nextOf, prevOf, Array.set_val_eq, getD_set_usize, nextN, prevN,
      rN, ht, rt, felem, List.getElem?_set, llval, clval]
    all_goals split_ifs <;> (try omega) <;> rfl
  · have tn : c.tail ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    have hn : N.val ≤ c.head.val := (bounds.2 (by omega)).2
    simp [rnval, rN, tn, massert, index_mut_eq r rN, update_eq r rN, hn, clrun, llrun]
    refine ⟨⟨rv, fun j => ?_, fun j => ?_, fun j => ?_, ffv, frv, ?_⟩, ?_, ?_⟩
    all_goals simp [nextOf, prevOf, Array.set_val_eq, getD_set_usize, nextN, prevN,
      rN, ht, end_val, List.getElem?_set, llval, clval]
    all_goals split_ifs <;> (try omega) <;> (first | rfl | simp [end_val])

theorem push_back_spec (l : types.Links T N) (c : types.Chain) (xs : List T) (x : T)
    (ok : LinksOk l [c]) (holds : ChainHolds l c xs) (room : l.len.val < N.val)
    (sized : N.val ≤ endRow) :
    ∃ row l' c', types.Links.push_back l c x = Result.ok (core.result.Result.Ok row, l', c') ∧
      row.val < N.val ∧ l.items.val[row.val]? = some none ∧ row.val ∉ rowsOf l c ∧
      LinksOk l' [c'] ∧ ChainHolds l' c' (xs ++ [x]) ∧
      rowsOf l' c' = rowsOf l c ++ [row.val] ∧
      l'.items.val[row.val]? = some (some x) ∧
      (∀ y, y ≠ row.val → l'.items.val[y]? = l.items.val[y]?) := by
  obtain ⟨r, l', c', run, push, head, tail, clen⟩ := push_back_effect l c xs x ok holds room
  obtain ⟨rN, empty, fresh, good, stored, rows⟩ :=
    push_chain l l' c c' xs x ok holds room sized r.val _ push rfl head tail clen
  refine ⟨r, l', c', run, rN, empty, fresh, good, stored, rows, ?_, ?_⟩
  · simp [push.items]
  · intro y hy; rw [push.items]; simp [hy]

end Push

end IpRust

#print axioms IpRust.push_back_spec
