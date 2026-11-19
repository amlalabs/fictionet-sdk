import IpRustLinksPush
import IpRustLinksRemove

/-! # Linked tables: inserting after a row, moving a row last, replacing an item

`reassembly::Ip::keep` adds a fragment to its reassembly's chain after the
row `scan` found (`Links::insert_after`, in the fragments table, which holds
one chain per reassembly), moves a held reassembly last in the slot chain
(`Links::move_to_back`), and writes the updated reassembly back into its row
(`Links::get_mut`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Keep

variable {T : Type} {N : Usize}

theorem insertIdx_take_drop {A : Type} (xs : List A) (i : Nat) (x : A)
    (hi : i ≤ xs.length) : xs.insertIdx i x = xs.take i ++ x :: xs.drop i := by
  induction xs generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i
    rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa using ih i (by simpa using hi)

theorem insertIdx_nodup (xs : List Nat) (i r : Nat) (hi : i ≤ xs.length)
    (nd : xs.Nodup) (hr : r ∉ xs) : (xs.insertIdx i r).Nodup := by
  induction xs generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i
    simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp nd
    have ra : r ≠ a := fun e => hr (by simp [e])
    have rt : r ∉ xs := fun h => hr (by simp [h])
    cases i with
    | zero => simpa using And.intro hr nd
    | succ i =>
      rw [List.insertIdx_succ_cons, List.nodup_cons]
      exact ⟨fun h => (List.mem_insertIdx (by simpa using hi)).mp h |>.elim
        (fun e => ra e.symm) ha, ih i (by simpa using hi) ht rt⟩

theorem walk_get (l : types.Links T N) (c : types.Chain) (k : Nat)
    (hk : k < c.len.val) :
    (rowsOf l c)[k]? = some ((nextOf l)^[k] c.head.val) := by
  simp [rowsOf, chainRows_get, hk]

set_option linter.unusedSimpArgs false in
theorem splice_rows (l l' : types.Links T N) (c c' : types.Chain)
    (i r b f : Nat) (hi : i ≤ c.len.val) (nd : (rowsOf l c).Nodup)
    (bounds : ∀ j ∈ rowsOf l c, j < N.val) (rn : r ∉ rowsOf l c)
    (before : (i = 0 ∧ N.val ≤ b) ∨
      (0 < i ∧ (rowsOf l c)[i - 1]? = some b))
    (follower : i < c.len.val → f = (nextOf l)^[i] c.head.val)
    (nx : ∀ j, nextOf l' j = if j = r then f else
      if j = b ∧ b < N.val then r else nextOf l j)
    (head : c'.head.val = if i = 0 then r else c.head.val)
    (len : c'.len.val = c.len.val + 1) :
    rowsOf l' c' = (rowsOf l c).insertIdx i r ∧
      chainEnd l' c'.len.val c'.head.val =
        if i = c.len.val then f else chainEnd l c.len.val c.head.val := by
  have oldne : ∀ k, k < c.len.val → (nextOf l)^[k] c.head.val ≠ r := by
    intro k hk e
    exact rn (e ▸ List.mem_of_getElem? (walk_get l c k hk))
  have bn : b < N.val ↔ 0 < i := by
    rcases before with ⟨z, hb⟩ | ⟨pos, hb⟩
    · omega
    · have := bounds b (List.mem_of_getElem? hb); omega
  have atb : 0 < i → (nextOf l)^[i - 1] c.head.val = b := by
    intro pos
    rcases before with ⟨z, _⟩ | ⟨_, hb⟩
    · omega
    · rw [walk_get l c _ (by omega)] at hb
      exact Option.some.inj hb
  have notb : ∀ k, k < c.len.val → k + 1 ≠ i →
      ¬ ((nextOf l)^[k] c.head.val = b ∧ b < N.val) := by
    rintro k hk ne ⟨e, hb⟩
    have pos := bn.mp hb
    have hb := walk_get l c (i - 1) (by omega)
    rw [atb pos, ← e] at hb
    have : k = i - 1 := nodup_get nd (walk_get l c k hk) hb
    omega
  have key : ∀ k, k ≤ c.len.val →
      (nextOf l')^[k] c'.head.val =
        if k < i then (nextOf l)^[k] c.head.val else
        if k = i then r else (nextOf l)^[k - 1] c.head.val := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Function.iterate_zero_apply, head]
      by_cases z : i = 0
      · simp [z]
      · simp [z, Nat.pos_of_ne_zero z]
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      by_cases a : k < i
      · simp only [a, ↓reduceIte]
        rw [nx, ite_no (oldne k (by omega))]
        by_cases eq : k + 1 = i
        · have pos : 0 < i := by omega
          have e : (nextOf l)^[k] c.head.val = b := by
            rw [show k = i - 1 by omega]; exact atb pos
          simp [e, bn.mpr pos, eq]
        · rw [ite_no (notb k (by omega) eq)]
          simp [show k + 1 < i by omega, Function.iterate_succ_apply']
      · by_cases eq : k = i
        · simp only [a, eq, ↓reduceIte]
          simpa [nx, show ¬ i + 1 < i by omega, show ¬ i + 1 = i by omega]
            using follower (by omega)
        · simp only [a, eq, ↓reduceIte]
          rw [nx, ite_no (oldne (k - 1) (by omega)),
            ite_no (notb (k - 1) (by omega) (by omega))]
          simp only [show ¬ k + 1 < i by omega, show ¬ k + 1 = i by omega,
            ↓reduceIte, Nat.add_sub_cancel]
          rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply']
          simp
  constructor
  · unfold rowsOf
    apply chainRows_of
    · rw [List.length_insertIdx_of_le_length (by simpa [rowsOf, chainRows_length] using hi),
        chainRows_length, len]
    · intro k hk
      rw [key k (by omega), List.getElem?_insertIdx]
      by_cases a : k < i
      · simp only [a, ↓reduceIte]; exact walk_get l c k (by omega)
      · by_cases e : k = i
        · simp [a, e, rowsOf, chainRows_length, hi]
        · simp only [a, e, ↓reduceIte]; exact walk_get l c (k - 1) (by omega)
  · rw [chainEnd_eq, len, Function.iterate_succ_apply', key _ (by omega)]
    by_cases e : i = c.len.val
    · simp [e, nx]
    · simp only [show ¬ c.len.val < i by omega, show c.len.val ≠ i by omega, ↓reduceIte]
      rw [nx, ite_no (oldne (c.len.val - 1) (by omega)),
        ite_no (notb (c.len.val - 1) (by omega) (by omega))]
      simp only [e, ↓reduceIte, chainEnd_eq]
      rw [show c.len.val = (c.len.val - 1) + 1 by omega, Function.iterate_succ_apply']
      simp

set_option linter.unusedSimpArgs false in
theorem splice_chain (l l' : types.Links T N) (c c' : types.Chain)
    (xs : List T) (x : T) (holds : ChainHolds l c xs)
    (i r b f : Nat) (hi : i ≤ xs.length) (nd : (rowsOf l c).Nodup)
    (bounds : ∀ j ∈ rowsOf l c, j < N.val) (rn : r ∉ rowsOf l c)
    (before : (i = 0 ∧ N.val ≤ b) ∨
      (0 < i ∧ (rowsOf l c)[i - 1]? = some b))
    (follower : f = (nextOf l)^[i] c.head.val ∨ (i = c.len.val ∧ N.val ≤ f))
    (nx : ∀ j, nextOf l' j = if j = r then f else
      if j = b ∧ b < N.val then r else nextOf l j)
    (pv : ∀ j, prevOf l' j = if j = r then
      (if b < N.val then b else endRow) else
      if j = f ∧ f < N.val then r else prevOf l j)
    (it : ∀ j, l'.items.val[j]? = if j = r then some (some x) else l.items.val[j]?)
    (head : c'.head.val = if i = 0 then r else c.head.val)
    (tail : c'.tail.val = if i = xs.length then r else c.tail.val)
    (len : c'.len.val = c.len.val + 1) (sized : N.val ≤ endRow) :
    ChainHolds l' c' (xs.insertIdx i x) ∧
      rowsOf l' c' = (rowsOf l c).insertIdx i r := by
  have clenx := holds.length
  have hlen : (rowsOf l c).length = xs.length := by simp [rowsOf, chainRows_length, holds.length]
  have ic : i ≤ c.len.val := by omega
  have follower_lt : i < c.len.val → f = (nextOf l)^[i] c.head.val := by
    intro h
    rcases follower with h | ⟨e, _⟩
    · exact h
    · omega
  obtain ⟨rows, ends⟩ := splice_rows l l' c c' i r b f ic nd bounds rn before follower_lt nx head len
  have fget : i < xs.length → (rowsOf l c)[i]? = some f := by
    intro h
    rw [follower_lt (by omega)]
    exact walk_get l c i (by omega)
  have fN : f < N.val ↔ i < xs.length := by
    constructor
    · intro hf
      by_contra hn
      have e : i = c.len.val := by omega
      have en := holds.ends
      rcases follower with hf' | ⟨_, hf'⟩
      · rw [chainEnd_eq, ← e, ← hf'] at en
        omega
      · omega
    · intro h; exact bounds _ (List.mem_of_getElem? (fget h))
  have notf : ∀ k j, (rowsOf l c)[k]? = some j → k ≠ i →
      ¬ (j = f ∧ f < N.val) := by
    rintro k j hj ne ⟨e, hf⟩
    rw [e] at hj
    exact ne (nodup_get nd hj (fget (fN.mp hf)))
  have oldne : ∀ j ∈ rowsOf l c, j ≠ r := fun j hj e => rn (e ▸ hj)
  have bn : b < N.val ↔ 0 < i := by
    rcases before with ⟨z, hb⟩ | ⟨pos, hb⟩
    · omega
    · have := bounds b (List.mem_of_getElem? hb); omega
  have bget : 0 < i → (rowsOf l c)[i - 1]? = some b := by
    intro pos
    rcases before with ⟨z, _⟩ | ⟨_, hb⟩
    · omega
    · exact hb
  have prevget : ∀ k a z, (rowsOf l c)[k]? = some a →
      (rowsOf l c)[k + 1]? = some z → prevOf l z = a := by
    intro k a z ha hz
    have hk : k + 1 < (rowsOf l c).length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hz
      cases hz
    have hh := holds.prev k hk
    rw [List.getElem?_eq_getElem hk] at hz
    rw [List.getElem?_eq_getElem (by omega)] at ha
    simpa [← Option.some.inj hz, ← Option.some.inj ha] using hh
  refine ⟨{ length := ?_, items := ?_, ends := ?_,
             tail := ?_, first := ?_, prev := ?_ }, rows⟩
  · rw [len, holds.length, List.length_insertIdx_of_le_length hi]
  · intro k hk
    rw [List.length_insertIdx_of_le_length hi] at hk
    by_cases a : k < i
    · obtain ⟨j, hj, hv⟩ := holds.items k (by omega)
      refine ⟨j, ?_, ?_⟩
      · rw [rows, List.getElem?_insertIdx_of_lt a]; exact hj
      · rw [it, ite_no (oldne j (List.mem_of_getElem? hj)), hv]
        simp [List.getElem_insertIdx, a]
    · by_cases e : k = i
      · subst k
        refine ⟨r, ?_, ?_⟩
        · rw [rows]; simp [List.getElem?_insertIdx_self, hlen, hi]
        · simp [it, List.getElem_insertIdx_self]
      · obtain ⟨j, hj, hv⟩ := holds.items (k - 1) (by omega)
        refine ⟨j, ?_, ?_⟩
        · rw [rows, List.getElem?_insertIdx_of_gt (by omega)]; exact hj
        · rw [it, ite_no (oldne j (List.mem_of_getElem? hj)), hv]
          simp [List.getElem_insertIdx, a, e]
  · rw [ends]
    by_cases e : i = c.len.val
    · simp only [e, ite_true]
      have : ¬ f < N.val := by rw [fN]; omega
      omega
    · simp only [e, ite_false]; exact holds.ends
  · left
    rw [rows, tail, List.getLast?_eq_getElem?, List.length_insertIdx_of_le_length (by omega), hlen]
    by_cases e : i = xs.length
    · simp [List.getElem?_insertIdx, e, hlen]
    · have pos : 0 < xs.length := by omega
      have ht : (rowsOf l c)[xs.length - 1]? = some c.tail.val := by
        rcases holds.tail with h | ⟨h, _⟩
        · simpa [List.getLast?_eq_getElem?, hlen] using h
        · have hz := congrArg List.length h
          rw [hlen] at hz
          simp only [List.length_nil] at hz
          omega
      simpa [List.getElem?_insertIdx, show ¬ xs.length < i by omega,
        show xs.length ≠ i by omega, e] using ht
  · intro j hj
    rw [rows, List.head?_eq_getElem?, List.getElem?_insertIdx] at hj
    by_cases z : i = 0
    · simp only [z, Nat.lt_irrefl, le_zero_iff, show 0 ≤ (rowsOf l c).length by omega,
        ↓reduceIte, Option.mem_def, Option.some.injEq] at hj
      subst j
      rw [pv]
      simp only [ite_true, show ¬ b < N.val from fun h => by have := bn.mp h; omega, ↓reduceIte]
      exact sized
    · simp only [show 0 < i by omega, ↓reduceIte] at hj
      have hj' : (rowsOf l c)[0]? = some j := hj
      rw [pv, ite_no (oldne j (List.mem_of_getElem? hj')),
        ite_no (notf 0 j hj' (by omega))]
      exact holds.first j (by simpa [List.head?_eq_getElem?] using hj)
  · intro k hk
    have hk' : k + 1 < xs.length + 1 := by
      rw [rows, List.length_insertIdx_of_le_length (by omega), hlen] at hk
      exact hk
    have e0 := List.getElem?_eq_getElem (show k < (rowsOf l' c').length by omega)
    have e1 := List.getElem?_eq_getElem hk
    generalize (rowsOf l' c')[k] = a at e0 ⊢
    generalize (rowsOf l' c')[k + 1] = z at e1 ⊢
    rw [rows, List.getElem?_insertIdx] at e0 e1
    by_cases small : k + 1 < i
    · simp only [small, show k < i by omega, ↓reduceIte] at e0 e1
      rw [pv, ite_no (oldne z (List.mem_of_getElem? e1)),
        ite_no (notf _ _ e1 (by omega))]
      exact prevget k a z e0 e1
    · by_cases eq : k + 1 = i
      · simp only [show k < i by omega, eq, Nat.lt_irrefl, ite_false, ite_true,
          show i ≤ (rowsOf l c).length by omega] at e0 e1
        have zr : z = r := (Option.some.inj e1).symm
        have hb := bget (by omega)
        rw [show i - 1 = k by omega, e0] at hb
        rw [zr, pv, ite_yes rfl, ite_yes (bn.mpr (by omega))]
        exact (Option.some.inj hb).symm
      · by_cases eq0 : k = i
        · simp only [eq0, Nat.lt_irrefl, show ¬ i + 1 < i by omega,
            show ¬ i + 1 = i by omega, ite_false, ite_true,
            show i ≤ (rowsOf l c).length by omega, Nat.add_sub_cancel] at e0 e1
          have ar : a = r := (Option.some.inj e0).symm
          have fg := fget (by omega)
          rw [e1] at fg
          have zf : z = f := Option.some.inj fg
          rw [ar, pv, ite_no (oldne z (List.mem_of_getElem? e1))]
          simp [zf, fN.mpr (by omega)]
        · simp only [show ¬ k < i by omega, small, eq, eq0, ↓reduceIte,
            Nat.add_sub_cancel] at e0 e1
          rw [pv, ite_no (oldne z (List.mem_of_getElem? e1)),
            ite_no (notf _ _ e1 (by omega))]
          have h := prevget (k - 1) a z e0
          rw [show k - 1 + 1 = k by omega] at h
          exact h e1

theorem insertIdx_append_left {A : Type} (aa bs : List A) (i : Nat) (x : A)
    (hi : i ≤ aa.length) : (aa ++ bs).insertIdx i x = aa.insertIdx i x ++ bs := by
  induction aa generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i
    rfl
  | cons a aa ih =>
    cases i with
    | zero => rfl
    | succ i => simpa using ih i (by simpa using hi)

theorem insertIdx_append_right {A : Type} (aa bs : List A) (i : Nat) (x : A) :
    (aa ++ bs).insertIdx (aa.length + i) x = aa ++ bs.insertIdx i x := by
  induction aa with
  | nil => simp
  | cons a aa ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show aa.length + 1 + i = (aa.length + i) + 1 by omega,
      List.insertIdx_succ_cons, ih]

set_option linter.unusedSimpArgs false in
theorem splice_table (l l' : types.Links T N) (pre post : List types.Chain)
    (c c' : types.Chain) (i r b f : Nat) (x : T)
    (good : LinksOk l (pre ++ c :: post)) (room : l.len.val < N.val)
    (hi : i ≤ c.len.val) (rN : r < N.val) (empty : l.items.val[r]? = some none)
    (rv : r = if l.free.val < N.val then l.free.val else l.fresh.val)
    (bin : b < N.val → b ∈ (pre ++ c :: post).flatMap (rowsOf l))
    (nx : ∀ j, nextOf l' j = if j = r then f else
      if j = b ∧ b < N.val then r else nextOf l j)
    (it : ∀ j, l'.items.val[j]? = if j = r then some (some x) else l.items.val[j]?)
    (ff : l'.free.val = if l.free.val < N.val then nextOf l l.free.val else l.free.val)
    (fr : l'.fresh.val = if l.free.val < N.val then l.fresh.val else l.fresh.val + 1)
    (ll : l'.len.val = l.len.val + 1) (cl : c'.len.val = c.len.val + 1)
    (rows : rowsOf l' c' = (rowsOf l c).insertIdx i r)
    (others : ∀ d ∈ pre ++ post, rowsOf l' d = rowsOf l d) :
    LinksOk l' (pre ++ c' :: post) := by
  have freshN := good.fresh
  have lenfresh := good.lenFresh
  have lenR : (rowsOf l c).length = c.len.val := chainRows_length l _ _
  have rnot : r ∉ (pre ++ c :: post).flatMap (rowsOf l) := by
    intro h
    obtain ⟨v, hv⟩ := (good.held r rN).mpr h
    rw [empty] at hv
    cases hv
  have flat : (pre ++ c' :: post).flatMap (rowsOf l') =
      ((pre ++ c :: post).flatMap (rowsOf l)).insertIdx
        ((pre.flatMap (rowsOf l)).length + i) r := by
    rw [flatMap_split, flatMap_split, rows, insertIdx_append_right,
      insertIdx_append_left _ _ i r (by omega)]
    have a : pre.flatMap (rowsOf l') = pre.flatMap (rowsOf l) :=
      List.flatMap_congr (fun d hd => others d (List.mem_append_left _ hd))
    have z : post.flatMap (rowsOf l') = post.flatMap (rowsOf l) :=
      List.flatMap_congr (fun d hd => others d (List.mem_append_right _ hd))
    rw [a, z]
  have ix : (pre.flatMap (rowsOf l)).length + i ≤
      ((pre ++ c :: post).flatMap (rowsOf l)).length := by
    rw [flatMap_split, List.length_append, List.length_append, lenR]; omega
  have memNew : ∀ j, j ∈ (pre ++ c' :: post).flatMap (rowsOf l') ↔
      j = r ∨ j ∈ (pre ++ c :: post).flatMap (rowsOf l) := by
    intro j; rw [flat]; exact List.mem_insertIdx ix
  have items_ne : ∀ j, j ≠ r → l'.items.val[j]? = l.items.val[j]? := by
    intro j ne; rw [it, ite_no ne]
  have freehead : 0 < l.fresh.val - l.len.val → l.free.val ∈ freeRows l := by
    intro h
    unfold freeRows
    rw [show l.fresh.val - l.len.val = (l.fresh.val - l.len.val - 1) + 1 by omega]
    simp [chainRows]
  have countfree : l.free.val < N.val ↔ 0 < l.fresh.val - l.len.val := by
    constructor
    · intro h
      by_contra z
      have en := good.freeEnds
      rw [show l.fresh.val - l.len.val = 0 by omega] at en
      simp only [chainEnd] at en
      omega
    · intro h
      have := (good.freeUsed _ (freehead h)).1
      omega
  have fresh' : l'.fresh.val ≤ N.val ∧ l.len.val + 1 ≤ l'.fresh.val ∧ r < l'.fresh.val ∧
      l.fresh.val ≤ l'.fresh.val := by
    rw [fr, rv]
    by_cases hf : l.free.val < N.val
    · have := countfree.mp hf
      have := (good.freeUsed _ (freehead this)).1
      simp only [hf, ↓reduceIte]
      omega
    · have := countfree.not.mp hf
      simp only [hf, ↓reduceIte]
      omega
  have bfree : ∀ j ∈ freeRows l, ¬ (j = b ∧ b < N.val) := by
    rintro j hj ⟨e, hb⟩
    obtain ⟨v, hv⟩ := (good.held j (by omega)).mpr (e ▸ bin hb)
    rw [(good.freeUsed j hj).2] at hv
    cases hv
  have freeR : (freeRows l').Nodup ∧
      (∀ j ∈ freeRows l', j < l'.fresh.val ∧ l'.items.val[j]? = some none) ∧
      N.val ≤ chainEnd l' (l'.fresh.val - l'.len.val) l'.free.val := by
    by_cases hf : l.free.val < N.val
    · have pos := countfree.mp hf
      have rr : r = l.free.val := by simp [rv, hf]
      have old : freeRows l = r :: chainRows l (l.fresh.val - l.len.val - 1) (nextOf l r) := by
        unfold freeRows
        conv_lhs => rw [show l.fresh.val - l.len.val = (l.fresh.val - l.len.val - 1) + 1 by omega]
        rw [chainRows, rr]
      have nr : r ∉ chainRows l (l.fresh.val - l.len.val - 1) (nextOf l r) :=
        (List.nodup_cons.mp (old ▸ good.freeDistinct)).1
      have congr := chainRows_congr l l' (l.fresh.val - l.len.val - 1) (nextOf l r) (by
        intro j hj
        have jr : j ≠ r := fun e => nr (e ▸ hj)
        have mem : j ∈ freeRows l := by rw [old]; simp [hj]
        rw [nx, ite_no jr, ite_no (bfree j mem)])
      have cnt : l'.fresh.val - l'.len.val = l.fresh.val - l.len.val - 1 := by
        rw [fr, ll]; simp only [hf, ↓reduceIte]; omega
      have ff' : l'.free.val = nextOf l r := by simp [ff, hf, rr]
      have eq : freeRows l' = chainRows l (l.fresh.val - l.len.val - 1) (nextOf l r) := by
        unfold freeRows; rw [cnt, ff', congr.1]
      refine ⟨?_, ?_, ?_⟩
      · rw [eq]; exact (List.nodup_cons.mp (old ▸ good.freeDistinct)).2
      · intro j hj
        rw [eq] at hj
        have mem : j ∈ freeRows l := by rw [old]; simp [hj]
        have used := good.freeUsed j mem
        exact ⟨by omega, by rw [items_ne j (fun e => nr (e ▸ hj))]; exact used.2⟩
      · rw [cnt, ff', congr.2]
        have en := good.freeEnds
        rw [show l.fresh.val - l.len.val = (l.fresh.val - l.len.val - 1) + 1 by omega,
          chainEnd, ← rr] at en
        exact en
    · have z : l.fresh.val - l.len.val = 0 := by have := countfree.not.mp hf; omega
      have cnt : l'.fresh.val - l'.len.val = 0 := by
        rw [fr, ll]; simp only [hf, ↓reduceIte]; omega
      simp only [freeRows, cnt, chainRows, List.nodup_nil, List.not_mem_nil, false_implies,
        forall_const, chainEnd, true_and]
      rw [ff]; simp only [hf, ↓reduceIte]; omega
  refine { fresh := fresh'.1, disjoint := ?_, count := ?_, held := ?_, below := ?_,
           unused := ?_, freeDistinct := freeR.1, freeUsed := freeR.2.1,
           freeEnds := freeR.2.2, lenFresh := by rw [ll]; exact fresh'.2.1 }
  · rw [flat]; exact insertIdx_nodup _ _ _ ix good.disjoint rnot
  · have cnt := good.count
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at cnt ⊢
    rw [ll, cl]; omega
  · intro j hj
    rw [memNew]
    by_cases jr : j = r
    · subst j; simp [it]
    · rw [items_ne j jr, good.held j hj]; simp [jr]
  · intro j hj
    rcases (memNew j).mp hj with e | old
    · subst j; exact fresh'.2.2.1
    · have := good.below j old; omega
  · intro j hj hN
    rw [items_ne j (by omega)]
    exact good.unused j (by omega) hN

theorem take_free_in (l : types.Links T N) (cs : List types.Chain)
    (ok : LinksOk l cs) (room : l.len.val < N.val) :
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

structure Inserted (l l' : types.Links T N) (c c' : types.Chain)
    (r b f : Nat) (x : T) : Prop where
  row : r = if l.free.val < N.val then l.free.val else l.fresh.val
  next : ∀ j, nextOf l' j = if j = r then f else
    if j = b ∧ b < N.val then r else nextOf l j
  prev : ∀ j, prevOf l' j = if j = r then
    (if b < N.val then b else endRow) else
    if j = f ∧ f < N.val then r else prevOf l j
  items : ∀ j, l'.items.val[j]? = if j = r then some (some x) else l.items.val[j]?
  free : l'.free.val = if l.free.val < N.val then nextOf l l.free.val else l.free.val
  fresh : l'.fresh.val = if l.free.val < N.val then l.fresh.val else l.fresh.val + 1
  len : l'.len.val = l.len.val + 1
  head : c'.head.val = if b < N.val then c.head.val else r
  tail : c'.tail.val = if f < N.val then c.tail.val else r
  clen : c'.len.val = c.len.val + 1

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem insert_after_effect (l : types.Links T N) (cs : List types.Chain)
    (c : types.Chain) (hc : c ∈ cs) (xs : List T) (x : T)
    (good : LinksOk l cs) (holds : ChainHolds l c xs) (room : l.len.val < N.val)
    (i : Nat) (hi : i ≤ xs.length) (after : Usize)
    (at_ : (i = 0 ∧ N.val ≤ after.val) ∨
      (0 < i ∧ (rowsOf l c)[i - 1]? = some after.val)) :
    ∃ r l' c', types.Links.insert_after l c after x =
      ok (core.result.Result.Ok r, l', c') ∧
      r.val < N.val ∧ l.items.val[r.val]? = some none ∧
      Inserted l l' c c' r.val after.val ((nextOf l)^[i] c.head.val) x := by
  have clenx := holds.length
  have clenle : c.len.val ≤ l.len.val := by
    obtain ⟨pre, post, e⟩ := List.mem_iff_append.mp hc
    have cnt := good.count
    rw [e] at cnt
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at cnt
    omega
  have bounds : ∀ j ∈ rowsOf l c, j < N.val := by
    intro j hj
    exact lt_of_lt_of_le (good.below j (List.mem_flatMap.mpr ⟨c, hc, hj⟩)) good.fresh
  have bn : after.val < N.val ↔ 0 < i := by
    rcases at_ with ⟨z, hb⟩ | ⟨pos, hb⟩
    · omega
    · have := bounds _ (List.mem_of_getElem? hb); omega
  have bget : 0 < i → (rowsOf l c)[i - 1]? = some after.val := by
    intro pos
    rcases at_ with ⟨z, _⟩ | ⟨_, hb⟩
    · omega
    · exact hb
  obtain ⟨r, ff, fr, taken, rv, rN, empty, ffv, frv⟩ := take_free_in l cs good room
  have rnot : r.val ∉ cs.flatMap (rowsOf l) := by
    intro h
    obtain ⟨v, hv⟩ := (good.held r.val rN).mpr h
    rw [empty] at hv; cases hv
  have rb : after.val < N.val → r.val ≠ after.val := by
    intro hb e
    exact rnot (e ▸ List.mem_flatMap.mpr ⟨c, hc,
      List.mem_of_getElem? (bget (bn.mp hb))⟩)
  have an : after ≥ N ↔ ¬ after.val < N.val := by
    constructor
    · intro h; have := (UScalar.le_equiv _ _).mp h; omega
    · intro h; exact (UScalar.le_equiv _ _).mpr (by omega)
  obtain ⟨f, stage, fv⟩ : ∃ f : Usize,
      (if after ≥ N then ok ({ l with free := ff, fresh := fr }, c, c.head) else do
        let f ← Array.index_usize l.next after
        ok ({ l with free := ff, fresh := fr }, c, f)) =
        ok ({ l with free := ff, fresh := fr }, c, f) ∧
      f.val = (nextOf l)^[i] c.head.val := by
    by_cases hb : after.val < N.val
    · obtain ⟨f, run, value⟩ := index_ok l.next after hb
      refine ⟨f, by simp [show ¬ after ≥ N from fun h => (an.mp h) hb, run], ?_⟩
      have prev := bget (bn.mp hb)
      rw [walk_get l c _ (by omega)] at prev
      rw [show i = (i - 1) + 1 by omega, Function.iterate_succ_apply', Option.some.inj prev]
      unfold nextOf
      rw [getD_of_get value]
    · have z : i = 0 := by have := bn.not.mp hb; omega
      exact ⟨c.head, by simp [an.mpr hb], by simp [z]⟩
  have fN : f.val < N.val ↔ i < xs.length := by
    constructor
    · intro hf
      by_contra hn
      have en := holds.ends
      rw [chainEnd_eq, show c.len.val = i by omega, ← fv] at en
      omega
    · intro h
      apply bounds
      rw [fv]
      exact List.mem_of_getElem? (walk_get l c i (by omega))
  have rf : r.val ≠ f.val := by
    intro e
    by_cases hf : f.val < N.val
    · apply rnot
      apply List.mem_flatMap.mpr
      refine ⟨c, hc, ?_⟩
      rw [e, fv]
      exact List.mem_of_getElem? (walk_get l c i (by have := fN.mp hf; omega))
    · omega
  obtain ⟨cl, clrun, clval⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := c.len) (y := 1#usize) (by scalar_tac))
  obtain ⟨ll, llrun, llval⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := l.len) (y := 1#usize) (by scalar_tac))
  have nextN := l.next.property
  have prevN := l.prev.property
  have emptyElem : l.items.val[r.val]! = none := by
    rw [getElem!_pos _ _ (by have := l.items.property; omega)]
    rw [List.getElem?_eq_getElem (by have := l.items.property; omega)] at empty
    exact Option.some.inj empty
  have emptyAt : l.items.val[r.val]'(by have := l.items.property; omega) = none := by
    rw [List.getElem?_eq_getElem (by have := l.items.property; omega)] at empty
    exact Option.some.inj empty
  have rn : ¬ N.val ≤ r.val := by omega
  have fn : f ≥ N ↔ ¬ f.val < N.val := by
    constructor
    · intro h; have := (UScalar.le_equiv _ _).mp h; omega
    · intro h; exact (UScalar.le_equiv _ _).mpr (by omega)
  have fvle : N.val ≤ f.val ↔ ¬ f.val < N.val := by omega
  unfold types.Links.insert_after
  simp only [taken, bind_ok]
  change ∃ r' l' c', (if r ≥ N then _ else _) = _ ∧ _
  simp only [show ¬ r ≥ N from fun h => rn ((UScalar.le_equiv _ _).mp h), ↓reduceIte]
  rw [stage]
  simp only [bind_ok]
  by_cases hb : after.val < N.val <;> by_cases hf : f.val < N.val
  all_goals
    first | (have ub := update_eq (α := Usize) after hb) | skip
    first | (have uf := update_eq (α := Usize) f hf) | skip
    simp [an, hb, fn, fvle, hf, rN, massert, index_mut_eq r rN, update_eq r rN, clrun, llrun, empty, emptyElem, emptyAt]
    try simp [ub, clrun, rN, empty, emptyElem, emptyAt]
    try simp [uf, clrun, rN, empty, emptyElem, emptyAt]
    refine ⟨rv, fun j => ?_, fun j => ?_, fun j => ?_, ffv, frv, ?_, ?_, ?_, ?_⟩
    all_goals simp [nextOf, prevOf, Array.set_val_eq, getD_set_usize, nextN, prevN,
      rN, hb, hf, rb, rf, end_val, List.getElem?_set, llval, clval, ← fv]
    all_goals (try split_ifs) <;> (try omega) <;> (first | rfl | simp [end_val])

/-- `insert_after` in a table holding the chains `pre ++ c :: post`, with
room for one more row, puts `x` at position `i` of chain `c`: after the row at
position `i - 1` (`after`), or first when `i = 0` (`after` is no row). The
new row was free; the other chains keep their rows and items; no other row's
item changes. -/
theorem insert_after_spec (l : types.Links T N) (pre post : List types.Chain) (c : types.Chain)
    (xs : List T) (x : T) (good : LinksOk l (pre ++ c :: post)) (holds : ChainHolds l c xs)
    (room : l.len.val < N.val) (sized : N.val ≤ endRow) (i : Nat) (hi : i ≤ xs.length)
    (after : Usize)
    (at_ : (i = 0 ∧ N.val ≤ after.val) ∨ (0 < i ∧ (rowsOf l c)[i - 1]? = some after.val)) :
    ∃ row l' c', types.Links.insert_after l c after x =
        ok (core.result.Result.Ok row, l', c') ∧
      row.val < N.val ∧ l.items.val[row.val]? = some none ∧
      LinksOk l' (pre ++ c' :: post) ∧ ChainHolds l' c' (xs.take i ++ x :: xs.drop i) ∧
      rowsOf l' c' = (rowsOf l c).take i ++ row.val :: (rowsOf l c).drop i ∧
      (∀ d ∈ pre ++ post, rowsOf l' d = rowsOf l d) ∧
      (∀ d ∈ pre ++ post, ∀ ys, ChainHolds l d ys → ChainHolds l' d ys) ∧
      l'.items.val[row.val]? = some (some x) ∧
      (∀ y, y ≠ row.val → l'.items.val[y]? = l.items.val[y]?) := by
  have hc : c ∈ pre ++ c :: post := by simp
  obtain ⟨r, l', c', run, rN, empty, ins⟩ :=
    insert_after_effect l (pre ++ c :: post) c hc xs x good holds room i hi after at_
  have clenx := holds.length
  have split := flatMap_split l pre post c
  have ndAll := good.disjoint
  rw [split] at ndAll
  have nd : (rowsOf l c).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp ndAll).2.1).1
  have memF : ∀ j ∈ rowsOf l c, j ∈ (pre ++ c :: post).flatMap (rowsOf l) := by
    intro j hj; exact List.mem_flatMap.mpr ⟨c, hc, hj⟩
  have bounds : ∀ j ∈ rowsOf l c, j < N.val := by
    intro j hj; exact lt_of_lt_of_le (good.below j (memF j hj)) good.fresh
  have rnot : r.val ∉ (pre ++ c :: post).flatMap (rowsOf l) := by
    intro h
    obtain ⟨v, hv⟩ := (good.held r.val rN).mpr h
    rw [empty] at hv; cases hv
  have bn : after.val < N.val ↔ 0 < i := by
    rcases at_ with ⟨z, hb⟩ | ⟨pos, hb⟩
    · omega
    · have := bounds _ (List.mem_of_getElem? hb); omega
  have bin : after.val < N.val → after.val ∈ rowsOf l c := by
    intro hb
    rcases at_ with ⟨z, _⟩ | ⟨_, h⟩
    · have := bn.mp hb; omega
    · exact List.mem_of_getElem? h
  let f := (nextOf l)^[i] c.head.val
  have fget : i < xs.length → (rowsOf l c)[i]? = some f :=
    fun h => walk_get l c i (by omega)
  have fn : f < N.val ↔ i < xs.length := by
    constructor
    · intro hf
      by_contra hn
      have en := holds.ends
      rw [chainEnd_eq, show c.len.val = i by omega] at en
      omega
    · intro h; exact bounds _ (List.mem_of_getElem? (fget h))
  have fin : f < N.val → f ∈ rowsOf l c := fun h => List.mem_of_getElem? (fget (fn.mp h))
  have head : c'.head.val = if i = 0 then r.val else c.head.val := by
    rw [ins.head]
    by_cases z : i = 0 <;> simp [bn, z, Nat.pos_iff_ne_zero]
  have tail : c'.tail.val = if i = xs.length then r.val else c.tail.val := by
    have t := ins.tail
    change c'.tail.val = if f < N.val then c.tail.val else r.val at t
    rw [t]
    simp only [fn]
    by_cases e : i = xs.length <;> simp [e, show i < xs.length ↔ i ≠ xs.length from
      ⟨Nat.ne_of_lt, fun h => by omega⟩]
  obtain ⟨stored, rows⟩ := splice_chain l l' c c' xs x holds i r.val after.val f hi nd bounds
    (fun h => rnot (memF _ h)) at_ (Or.inl rfl) ins.next ins.prev ins.items head tail ins.clen sized
  have apart : ∀ d ∈ pre ++ post, ∀ j ∈ rowsOf l d, j ∉ rowsOf l c := by
    intro d hd j hj hjc
    rcases List.mem_append.mp hd with hd | hd
    · exact (List.nodup_append.mp ndAll).2.2 _
        (List.mem_flatMap.mpr ⟨d, hd, hj⟩) _ (by simp [hjc]) rfl
    · exact (List.nodup_append.mp (List.nodup_append.mp ndAll).2.1).2.2 _ hjc _
        (List.mem_flatMap.mpr ⟨d, hd, hj⟩) rfl
  have out : ∀ d ∈ pre ++ post, ∀ j ∈ rowsOf l d,
      j ≠ r.val ∧ ¬ (j = after.val ∧ after.val < N.val) ∧ ¬ (j = f ∧ f < N.val) := by
    intro d hd j hj
    have mem : j ∈ (pre ++ c :: post).flatMap (rowsOf l) := by
      apply List.mem_flatMap.mpr
      refine ⟨d, ?_, hj⟩
      simpa only [List.mem_append, List.mem_cons, or_assoc] using
        (List.mem_append.mp hd).elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr h))
    exact ⟨fun e => rnot (e ▸ mem),
      fun ⟨e, h⟩ => apart d hd j hj (e ▸ bin h),
      fun ⟨e, h⟩ => apart d hd j hj (e ▸ fin h)⟩
  have others : ∀ d ∈ pre ++ post, rowsOf l' d = rowsOf l d ∧
      chainEnd l' d.len.val d.head.val = chainEnd l d.len.val d.head.val := by
    intro d hd
    exact chainRows_congr l l' d.len.val d.head.val (by
      intro j hj
      obtain ⟨jr, jb, _⟩ := out d hd j hj
      rw [ins.next, ite_no jr, ite_no jb])
  have othersHold : ∀ d ∈ pre ++ post, ∀ ys, ChainHolds l d ys → ChainHolds l' d ys := by
    intro d hd ys h
    obtain ⟨rd, ed⟩ := others d hd
    refine { length := h.length, items := ?_, ends := by rw [ed]; exact h.ends,
             tail := by rw [rd]; exact h.tail, first := ?_, prev := ?_ }
    · intro k hk
      obtain ⟨j, hj, hv⟩ := h.items k hk
      exact ⟨j, by rw [rd]; exact hj,
        by rw [ins.items, ite_no (out d hd j (List.mem_of_getElem? hj)).1]; exact hv⟩
    · intro j hj
      rw [rd] at hj
      have mem := List.mem_of_mem_head? hj
      rw [ins.prev, ite_no (out d hd j mem).1, ite_no (out d hd j mem).2.2]
      exact h.first j hj
    · intro k hk
      have hk' : k + 1 < (rowsOf l d).length := by simpa [rd] using hk
      have e0 : (rowsOf l' d)[k] = (rowsOf l d)[k] := by simp [rd]
      have e1 : (rowsOf l' d)[k + 1] = (rowsOf l d)[k + 1] := by simp [rd]
      rw [e0, e1, ins.prev, ite_no (out d hd _ (List.getElem_mem _)).1,
        ite_no (out d hd _ (List.getElem_mem _)).2.2]
      exact h.prev k hk'
  have good' := splice_table l l' pre post c c' i r.val after.val f x good room (by omega)
    rN empty ins.row (fun h => memF _ (bin h)) ins.next ins.items ins.free ins.fresh ins.len
    ins.clen rows (fun d hd => (others d hd).1)
  refine ⟨r, l', c', run, rN, empty, good', ?_, ?_,
    (fun d hd => (others d hd).1), othersHold, ?_, ?_⟩
  · rw [← insertIdx_take_drop xs i x hi]; exact stored
  · rw [rows, insertIdx_take_drop _ i r.val (by simp [rowsOf, chainRows_length]; omega)]
  · simp [ins.items]
  · intro j hj; rw [ins.items, ite_no hj]

structure Unlinked (l u : types.Links T N) (c d : types.Chain) (r b a : Nat) : Prop where
  next : ∀ j, nextOf u j = if j = r then endRow else
    if j = b ∧ b < N.val then a else nextOf l j
  prev : ∀ j, prevOf u j = if j = r then endRow else
    if j = a ∧ a < N.val then b else prevOf l j
  items : u.items = l.items
  free : u.free = l.free
  fresh : u.fresh = l.fresh
  len : u.len = l.len
  head : d.head.val = if b < N.val then c.head.val else a
  tail : d.tail.val = if a < N.val then c.tail.val else b
  clen : d.len.val = c.len.val - 1

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem unlink_effect (l : types.Links T N) (c : types.Chain) (r : Usize)
    (hr : r.val < N.val) (clen : 0 < c.len.val) :
    ∃ u d, types.Links.unlink l c r = ok (u, d) ∧
      Unlinked l u c d r.val (prevOf l r.val) (nextOf l r.val) := by
  have rN : ¬ r ≥ N := fun h => by have := (UScalar.le_equiv _ _).mp h; omega
  obtain ⟨b, hb, hbv⟩ := index_ok l.prev r hr
  obtain ⟨a, ha, hav⟩ := index_ok l.next r hr
  have pb : prevOf l r.val = b.val := by unfold prevOf; rw [getD_of_get hbv]
  have na : nextOf l r.val = a.val := by unfold nextOf; rw [getD_of_get hav]
  have cl : c.len > 0#usize := (UScalar.lt_equiv _ _).mpr (by simpa using clen)
  obtain ⟨cl1, hcl1, hcl1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := c.len) (y := 1#usize) (by scalar_tac))
  have ip := index_mut_eq (α := Usize) r hr
  have nextN := l.next.property
  have prevN := l.prev.property
  rw [pb, na]
  unfold types.Links.unlink
  simp only [rN, ↓reduceIte, hb, ha, bind_ok]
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
    first | (have aN' : a.val < N.val := av.mpr aN
             have up := update_eq (α := Usize) a aN') | skip
    first | (have bN' : b.val < N.val := bv.mpr bN
             have ipb := index_mut_eq (α := Usize) b bN') | skip
    simp [bN, aN, ip, cl, hcl1]
    try simp [up]
    try simp [ipb, ip, cl, hcl1]
    first
    | refine ⟨_, _, rfl, ⟨fun j => ?_, fun j => ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩⟩
    | refine ⟨fun j => ?_, fun j => ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    all_goals simp [nextOf, prevOf, Array.set_val_eq, getD_set_usize, nextN, prevN,
      hr, end_val, List.getElem?_set, hcl1v, bv, av, bN, aN]
    all_goals (try split_ifs) <;> (try omega) <;> (first | rfl | simp [end_val])

/-- `move_to_back` on the row at position `p` of the table's one chain moves
that item last; no item changes. -/
theorem move_to_back_spec (l : types.Links T N) (c : types.Chain) (xs : List T)
    (good : LinksOk l [c]) (holds : ChainHolds l c xs) (sized : N.val ≤ endRow)
    (p : Nat) (hp : p < xs.length) (row : Usize) (hrow : (rowsOf l c)[p]? = some row.val) :
    ∃ l' c', types.Links.move_to_back l c row = ok (true, l', c') ∧
      LinksOk l' [c'] ∧ ChainHolds l' c' (xs.eraseIdx p ++ [xs[p]]) ∧
      rowsOf l' c' = (rowsOf l c).eraseIdx p ++ [row.val] ∧
      l'.items = l.items ∧ l'.free = l.free ∧ l'.fresh = l.fresh ∧ l'.len = l.len := by
  have clenx := holds.length
  have lenc : l.len.val = c.len.val := by simpa using good.count
  have lenR : (rowsOf l c).length = xs.length := by simp [rowsOf, chainRows_length, clenx]
  have nd : (rowsOf l c).Nodup := by simpa using good.disjoint
  have rN : row.val < N.val := by
    have h := good.below row.val (by simpa using List.mem_of_getElem? hrow)
    have := good.fresh
    omega
  have rn : ¬ row ≥ N := fun h => by have := (UScalar.le_equiv _ _).mp h; omega
  obtain ⟨j, hj, item⟩ := holds.items p hp
  rw [hrow] at hj
  cases hj
  obtain ⟨o, irun, ivalue⟩ := index_ok l.items row rN
  rw [item] at ivalue
  cases ivalue
  have last : (rowsOf l c)[xs.length - 1]? = some c.tail.val := by
    rcases holds.tail with h | ⟨empty, _⟩
    · simpa [List.getLast?_eq_getElem?, lenR] using h
    · have e := congrArg List.length empty
      rw [lenR] at e
      simp only [List.length_nil] at e
      omega
  have erase_last : ∀ {A : Type} (as_ : List A) (k : Nat) (hk : k < as_.length),
      k + 1 = as_.length → as_.eraseIdx k ++ [as_[k]] = as_ := by
    intro A as_ k hk he
    rw [List.eraseIdx_eq_take_drop_succ, he, List.drop_length, List.append_nil,
      ← List.take_succ_eq_append_getElem hk, he, List.take_length]
  by_cases ht : c.tail = row
  · have k : p = xs.length - 1 := nodup_get nd hrow (by simpa [ht] using last)
    have same := erase_last xs p hp (by omega)
    have rowsame : (rowsOf l c).eraseIdx p ++ [row.val] = rowsOf l c := by
      have hv : (rowsOf l c)[p]'(by omega) = row.val := by
        rw [List.getElem?_eq_getElem (by omega)] at hrow
        exact Option.some.inj hrow
      rw [← hv]
      exact erase_last _ p (by omega) (by omega)
    refine ⟨l, c, ?_, good, ?_, rowsame.symm, rfl, rfl, rfl, rfl⟩
    · simp [types.Links.move_to_back, rn, irun, core.option.Option.is_some, ht]
    · rw [same]; exact holds
  · have more : p + 1 < xs.length := by
      by_contra hn
      have e : p = xs.length - 1 := by omega
      rw [e, last] at hrow
      exact ht (UScalar.eq_of_val_eq (Option.some.inj hrow))
    obtain ⟨u, d, urun, ue⟩ := unlink_effect l c row rN (by omega)
    let lr : types.Links T N :=
      { u with items := u.items.set row none, next := u.next.set row l.free, free := row, len := d.len }
    have lrnext : ∀ j, nextOf lr j = if j = row.val then l.free.val else nextOf u j := by
      intro j
      by_cases e : j = row.val
      · subst j; simp [lr, nextOf, Array.set_val_eq, u.next.property, rN]
      · simp [lr, nextOf, Array.set_val_eq, e, Ne.symm e]
    have lritems : ∀ j, lr.items.val[j]? = if j = row.val then some none else l.items.val[j]? := by
      intro j
      by_cases e : j = row.val
      · subst j; simp [lr, ue.items, Array.set_val_eq, l.items.property, rN]
      · simp [lr, ue.items, Array.set_val_eq, e, Ne.symm e]
    have rem : Removed l lr row.val (prevOf l row.val) (nextOf l row.val) := by
      refine ⟨?_, ?_, lritems, rfl, ?_, ?_⟩
      · intro j; rw [lrnext, ue.next]; split_ifs <;> rfl
      · exact ue.prev
      · change u.fresh.val = l.fresh.val; rw [ue.fresh]
      · change d.len.val = l.len.val - 1; rw [ue.clen, lenc]
    obtain ⟨gr, hr, rr⟩ := remove_chain l lr c d xs p good holds hp row.val hrow rem
      ue.head ue.tail ue.clen
    have yslen : (xs.eraseIdx p).length = xs.length - 1 := List.length_eraseIdx_of_lt hp
    have dlen : d.len.val = xs.length - 1 := by rw [ue.clen, clenx]
    have drlen : (rowsOf lr d).length = d.len.val := chainRows_length lr _ _
    have tailget : (rowsOf lr d)[d.len.val - 1]? = some d.tail.val := by
      rcases hr.tail with h | ⟨empty, _⟩
      · simpa [List.getLast?_eq_getElem?, drlen] using h
      · have e := congrArg List.length empty
        rw [drlen] at e
        simp only [List.length_nil] at e
        omega
    have tailmem : d.tail.val ∈ rowsOf lr d := List.mem_of_getElem? tailget
    have tailN : d.tail.val < N.val := by
      have := gr.below d.tail.val (by simpa using tailmem)
      have := gr.fresh
      omega
    have tne : d.tail.val ≠ row.val := by
      intro e
      obtain ⟨v, hv⟩ := (gr.held d.tail.val tailN).mpr (by simpa using tailmem)
      rw [lritems, ite_yes e] at hv
      cases hv
    have rnot : row.val ∉ rowsOf lr d := by
      intro h
      obtain ⟨v, hv⟩ := (gr.held row.val rN).mpr (by simpa using h)
      rw [lritems, ite_yes rfl] at hv; cases hv
    obtain ⟨cl, clrun, clval⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := d.len) (y := 1#usize) (by scalar_tac))
    let lm : types.Links T N :=
      { u with next := (u.next.set row types.END).set d.tail row, prev := u.prev.set row d.tail }
    let cm : types.Chain := { d with tail := row, len := cl }
    have run : types.Links.move_to_back l c row = ok (true, lm, cm) := by
      simp [types.Links.move_to_back, rn, irun, core.option.Option.is_some, ht, urun,
        update_eq row rN, index_mut_eq row rN, show ¬ N.val ≤ d.tail.val by omega,
        update_eq d.tail tailN, clrun, lm, cm]
    have nx : ∀ j, nextOf lm j = if j = row.val then endRow else
        if j = d.tail.val ∧ d.tail.val < N.val then row.val else nextOf lr j := by
      intro j
      rw [lrnext]
      by_cases e : j = row.val
      · subst j
        simp [lm, nextOf, Array.set_val_eq, u.next.property, rN, tne, Ne.symm tne, end_val]
      · by_cases et : j = d.tail.val
        · subst j
          simp [lm, nextOf, Array.set_val_eq, u.next.property, tailN, tne]
        · simp [lm, nextOf, Array.set_val_eq, e, Ne.symm e, et, Ne.symm et]
    have pv : ∀ j, prevOf lm j = if j = row.val then
        (if d.tail.val < N.val then d.tail.val else endRow) else
        if j = endRow ∧ endRow < N.val then row.val else prevOf lr j := by
      intro j
      by_cases e : j = row.val
      · subst j
        simp [lm, prevOf, Array.set_val_eq, u.prev.property, rN, tailN]
      · simp [lm, lr, prevOf, Array.set_val_eq, e, Ne.symm e,
          show ¬ endRow < N.val by omega]
    have it : ∀ j, lm.items.val[j]? = if j = row.val then some (some xs[p]) else lr.items.val[j]? := by
      intro j
      change u.items.val[j]? = _
      rw [ue.items, lritems]
      by_cases e : j = row.val
      · subst j; simp [item]
      · simp [e]
    have cmhead : cm.head.val = if (xs.eraseIdx p).length = 0 then row.val else d.head.val := by
      simp [cm, yslen, show xs.length - 1 ≠ 0 by omega]
    have cmtail : cm.tail.val = if (xs.eraseIdx p).length = (xs.eraseIdx p).length then row.val else d.tail.val := by
      simp [cm]
    have cmlen : cm.len.val = d.len.val + 1 := by simpa [cm] using clval
    have bpos : 0 < (xs.eraseIdx p).length := by omega
    have bget : (rowsOf lr d)[(xs.eraseIdx p).length - 1]? = some d.tail.val := by
      simpa [yslen, dlen] using tailget
    have ndr : (rowsOf lr d).Nodup := by simpa using gr.disjoint
    have boundr : ∀ j ∈ rowsOf lr d, j < N.val := by
      intro j hj
      exact lt_of_lt_of_le (gr.below j (by simpa using hj)) gr.fresh
    obtain ⟨stored, rows⟩ := splice_chain lr lm d cm (xs.eraseIdx p) xs[p] hr
      (xs.eraseIdx p).length row.val d.tail.val endRow (by omega) ndr boundr rnot
      (Or.inr ⟨bpos, bget⟩) (Or.inr ⟨hr.length.symm, sized⟩) nx pv it cmhead cmtail cmlen sized
    have room : lr.len.val < N.val := by rw [rem.len]; have := good.lenFresh; have := good.fresh; omega
    have ff : lm.free.val = if lr.free.val < N.val then nextOf lr lr.free.val else lr.free.val := by
      simp [lm, lr, rN, lrnext, ue.free]
    have fr : lm.fresh.val = if lr.free.val < N.val then lr.fresh.val else lr.fresh.val + 1 := by
      simp [lm, lr, rN]
    have ll : lm.len.val = lr.len.val + 1 := by
      change u.len.val = d.len.val + 1
      rw [ue.len, dlen, lenc, clenx]; omega
    have good' := splice_table lr lm [] [] d cm (xs.eraseIdx p).length row.val d.tail.val endRow xs[p]
      gr room (by omega) rN (by simp [lritems]) (by simp [lr, rN])
      (fun _ => by simpa using tailmem) nx it ff fr ll cmlen rows (by simp)
    refine ⟨lm, cm, run, good', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using stored
    · rw [show (xs.eraseIdx p).length = (rowsOf lr d).length by omega,
        List.insertIdx_length_self, rr] at rows
      exact rows
    · exact ue.items
    · exact ue.free
    · exact ue.fresh
    · exact ue.len

/-- `get_mut` on the row at position `p` of chain `c`, written back with
`y`: the chain holds `xs` with `y` at `p`, and nothing else changes but that
row's item. -/
theorem get_mut_spec (l : types.Links T N) (cs : List types.Chain) (c : types.Chain)
    (hc : c ∈ cs) (xs : List T) (good : LinksOk l cs) (holds : ChainHolds l c xs)
    (p : Nat) (hp : p < xs.length) (row : Usize) (hrow : (rowsOf l c)[p]? = some row.val)
    (y : T) :
    ∃ back, types.Links.get_mut l row = ok (some xs[p], back) ∧
      LinksOk (back (some y)) cs ∧ ChainHolds (back (some y)) c (xs.set p y) ∧
      (∀ d ∈ cs, rowsOf (back (some y)) d = rowsOf l d) ∧
      (∀ d ∈ cs, d ≠ c → ∀ ys, ChainHolds l d ys → ChainHolds (back (some y)) d ys) ∧
      (back (some y)).items.val[row.val]? = some (some y) ∧
      (∀ z, z ≠ row.val → (back (some y)).items.val[z]? = l.items.val[z]?) := by
  classical
  have mem : row.val ∈ cs.flatMap (rowsOf l) :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_of_getElem? hrow⟩
  have rowN : row.val < N.val := lt_of_lt_of_le (good.below _ mem) good.fresh
  have rn : ¬ row ≥ N := fun h => by
    have := (UScalar.le_equiv _ _).mp h
    omega
  obtain ⟨r, hr, item⟩ := holds.items p hp
  rw [hrow] at hr
  cases hr
  obtain ⟨o, run, value⟩ := index_mut_ok l.items row rowN
  rw [item] at value
  cases value
  let back : Option T → types.Links T N := fun o =>
    { l with items := l.items.set row (some (o.getD xs[p])) }
  have items : ∀ z, (back (some y)).items.val[z]? =
      if z = row.val then some (some y) else l.items.val[z]? := by
    intro z
    by_cases e : z = row.val
    · subst z
      simp [back, Array.set_val_eq, l.items.property, rowN]
    · simp [back, Array.set_val_eq, e, Ne.symm e]
  have cr : chainRows (back (some y)) = chainRows l := by
    funext n h
    exact (chainRows_congr l (back (some y)) n h (by intros; rfl)).1
  have ce : chainEnd (back (some y)) = chainEnd l := by
    funext n h
    exact (chainRows_congr l (back (some y)) n h (by intros; rfl)).2
  have rows : ∀ d, rowsOf (back (some y)) d = rowsOf l d := fun _ => congrFun (congrFun cr _) _
  have rowfun : rowsOf (back (some y)) = rowsOf l := funext rows
  have other : ∀ d ∈ cs, d ≠ c → row.val ∉ rowsOf l d := by
    intro d hd ne hmem
    obtain ⟨pre, post, split⟩ := List.mem_iff_append.mp hc
    have nd := good.disjoint
    rw [split, flatMap_split] at nd
    have dc : d ∈ pre ++ post := by
      rw [split] at hd
      simpa only [List.mem_append, List.mem_cons, or_assoc,
        show d = c ↔ False from ⟨fun e => ne e, False.elim⟩, false_or] using hd
    have rc : row.val ∈ rowsOf l c := List.mem_of_getElem? hrow
    rcases List.mem_append.mp dc with hd | hd
    · exact (List.nodup_append.mp nd).2.2 _
        (List.mem_flatMap.mpr ⟨d, hd, hmem⟩) _ (by simp [rc]) rfl
    · exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 _ rc _
        (List.mem_flatMap.mpr ⟨d, hd, hmem⟩) rfl
  have same_ne : ∀ z, z ≠ row.val →
      (back (some y)).items.val[z]? = l.items.val[z]? := by
    intro z hz
    rw [items, ite_no hz]
  have stored : ChainHolds (back (some y)) c (xs.set p y) := by
    refine { length := ?_, items := ?_, ends := ?_,
             tail := ?_, first := ?_, prev := ?_ }
    · simpa using holds.length
    ·
      intro k hk
      have hk' : k < xs.length := by simpa using hk
      obtain ⟨r, hr, hv⟩ := holds.items k hk'
      refine ⟨r, by rw [rows]; exact hr, ?_⟩
      by_cases e : k = p
      · subst k
        rw [hrow] at hr
        cases hr
        simp [items]
      · have nd : (rowsOf l c).Nodup := by
          obtain ⟨pre, post, split⟩ := List.mem_iff_append.mp hc
          have nd := good.disjoint
          rw [split, flatMap_split] at nd
          exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
        have ne : r ≠ row.val := fun er => e (nodup_get nd (er ▸ hr) hrow)
        rw [same_ne r ne, hv]
        simp [Ne.symm e]
    · rw [ce]; exact holds.ends
    · rw [rows]; exact holds.tail
    · intro r hr; rw [rows] at hr; exact holds.first r hr
    · intro k hk; simpa only [rows, show prevOf (back (some y)) = prevOf l from rfl]
        using holds.prev k (by simpa only [rows] using hk)
  refine ⟨back, ?_, ?_, stored, fun d _ => rows d, ?_, ?_, same_ne⟩
  · simp [types.Links.get_mut, rn, run, back, Option.getD]
    funext o
    cases o <;> rfl
  · refine { fresh := good.fresh, disjoint := ?_, count := good.count,
             held := ?_, below := ?_, unused := ?_, freeDistinct := ?_,
             freeUsed := ?_, freeEnds := ?_, lenFresh := good.lenFresh }
    · rw [rowfun]; exact good.disjoint
    · intro r hr
      by_cases e : r = row.val
      · subst r
        simpa [items, rowfun] using mem
      · rw [same_ne r e]
        rw [rowfun]; exact good.held r hr
    · rw [rowfun]; exact good.below
    · intro r hf hr
      change l.fresh.val ≤ r at hf
      rw [same_ne r (by have := good.below _ mem; omega)]
      exact good.unused r hf hr
    · simpa only [freeRows, cr] using good.freeDistinct
    · intro r hr
      have old := good.freeUsed r (by simpa only [freeRows, cr] using hr)
      have ne : r ≠ row.val := by
        intro e
        rw [e, item] at old
        cases old.2
      exact ⟨old.1, (same_ne r ne).trans old.2⟩
    · simpa only [ce] using good.freeEnds
  · intro d hd ne ys h
    refine { length := h.length, items := ?_, ends := ?_, tail := ?_, first := ?_, prev := ?_ }
    · intro k hk
      obtain ⟨r, hr, hv⟩ := h.items k hk
      refine ⟨r, by rw [rows]; exact hr, ?_⟩
      exact (same_ne r (fun e => other d hd ne (e ▸ List.mem_of_getElem? hr))).trans hv
    · rw [ce]; exact h.ends
    · rw [rows]; exact h.tail
    · intro r hr; rw [rows] at hr; exact h.first r hr
    · intro k hk; simpa only [rows, show prevOf (back (some y)) = prevOf l from rfl]
        using h.prev k (by simpa only [rows] using hk)
  · simp [items]

end Keep

end IpRust

#print axioms IpRust.insert_after_spec
#print axioms IpRust.move_to_back_spec
#print axioms IpRust.get_mut_spec
