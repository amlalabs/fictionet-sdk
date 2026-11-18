module

public import QpackRefines.Integer
public import QpackRefines.HeldRows

@[expose] public section

set_option autoImplicit false

/-! # The held sections

The decoder keeps the sections it holds on blocked streams in `held`, a
vector allocated once, with `held_count` of them live, oldest first
(`rows`). Each question the decoder asks of them (`holds`, `blocks`,
`blocked_count`, `earliest`) is a list function of the rows, and each change
(`drop_held`, `abandon`) is a list operation on the rows that writes only
inside `held` and `held_count`.

`blocked_count` counts the rows that need more than `inserted` and have no
earlier such row on their stream. That is the number of distinct streams with
a blocked row: `firstCnt_nil` is the general list fact, that the positions
holding the first occurrence of their value number the length of
`eraseDups`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

/-! ## Reading and writing one slot -/

theorem vec_index {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]'hi) := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec v i hi)
  rw [hx, hxv]

theorem vec_index_mut {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val]'hi, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, y⟩, hx, hx1, hx2⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec v i hi)
  rw [hx, hx1, hx2]

/-- Slot `i` of the first `m` slots: what indexing it returns, and how it
splits the prefix. -/
theorem vec_at {α : Type} (v : alloc.vec.Vec α) (m : Nat) (i : Usize) (hi : i.val < m)
    (hm : m ≤ v.length) :
    ∃ r, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok r ∧
      (v.val.take m).drop i.val = r :: (v.val.take m).drop (i.val + 1) ∧
      v.val.take (i.val + 1) = v.val.take i.val ++ [r] := by
  have hlen : i.val < v.length := Nat.lt_of_lt_of_le hi hm
  refine ⟨v.val[i.val]'hlen, vec_index v i hlen, ?_, ?_⟩
  · have hlen' : i.val < v.val.length := hlen
    have ht : i.val < (v.val.take m).length := by simp; omega
    rw [List.drop_eq_getElem_cons ht, List.getElem_take]
  · rw [List.take_append_getElem]

theorem one_val : (1#usize).val = 1 := rfl

theorem succ_ok (i : Usize) (n : Nat) (hi : i.val < n) (hn : n ≤ Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
    (by rw [one_val]; omega))
  exact ⟨j, hj, by rw [hjv, one_val]⟩

theorem len_le_max (d : decoder.Decoder) (h : HeldOk d) : d.held_count.val ≤ Usize.max :=
  Nat.le_trans h d.held.len_ineq

/-! ## `holds` -/

theorem holds_loop_spec (d : decoder.Decoder) (h : HeldOk d) (stream : U64) :
    ∀ (k : Nat) (idx : Usize), idx.val ≤ d.held_count.val → d.held_count.val - idx.val = k →
      decoder.Decoder.holds_loop d stream idx =
        ok (((rows d).drop idx.val).any fun r => r.stream = stream) := by
  intro k
  induction k with
  | zero =>
    intro idx hle hk
    rw [decoder.Decoder.holds_loop]
    have hnot : ¬ idx < d.held_count := fun hl => by
      have := (UScalar.lt_equiv _ _).mp hl; omega
    have hnil : (rows d).drop idx.val = [] :=
      List.drop_eq_nil_of_le (by simp only [rows, List.length_take]; omega)
    simp only [hnot, ↓reduceIte, hnil, List.any_nil]
  | succ k ih =>
    intro idx hle hk
    have hlt : idx.val < d.held_count.val := by omega
    have hlt' : idx < d.held_count := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨r, hr, hdrop, _⟩ := vec_at d.held d.held_count.val idx hlt h
    obtain ⟨j, hj, hjv⟩ := succ_ok idx d.held_count.val hlt (len_le_max d h)
    rw [decoder.Decoder.holds_loop]
    simp only [hlt', ↓reduceIte, hr, bind_ok]
    simp only [rows] at ih ⊢
    rw [hdrop, List.any_cons]
    by_cases hs : r.stream = stream
    · simp [hs]
    · simp only [hs, ↓reduceIte, hj, bind_ok, decide_false, Bool.false_or]
      rw [ih j (by omega) (by omega), hjv]

theorem holds_spec (d : decoder.Decoder) (h : HeldOk d) (stream : U64) :
    decoder.Decoder.holds d stream = ok ((rows d).any fun r => r.stream = stream) := by
  rw [decoder.Decoder.holds, holds_loop_spec d h stream _ 0#usize (Nat.zero_le _) rfl]
  rfl

/-! ## `blocks` -/

theorem blocks_loop_spec (d : decoder.Decoder) (h : HeldOk d) (stream inserted : U64) :
    ∀ (k : Nat) (idx : Usize), idx.val ≤ d.held_count.val → d.held_count.val - idx.val = k →
      decoder.Decoder.blocks_loop d stream inserted idx =
        ok (((rows d).drop idx.val).any
          fun r => r.stream = stream && decide (r.required.val > inserted.val)) := by
  intro k
  induction k with
  | zero =>
    intro idx hle hk
    rw [decoder.Decoder.blocks_loop]
    have hnot : ¬ idx < d.held_count := fun hl => by
      have := (UScalar.lt_equiv _ _).mp hl; omega
    have hnil : (rows d).drop idx.val = [] :=
      List.drop_eq_nil_of_le (by simp only [rows, List.length_take]; omega)
    simp only [hnot, ↓reduceIte, hnil, List.any_nil]
  | succ k ih =>
    intro idx hle hk
    have hlt : idx.val < d.held_count.val := by omega
    have hlt' : idx < d.held_count := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨r, hr, hdrop, _⟩ := vec_at d.held d.held_count.val idx hlt h
    obtain ⟨j, hj, hjv⟩ := succ_ok idx d.held_count.val hlt (len_le_max d h)
    rw [decoder.Decoder.blocks_loop]
    simp only [hlt', ↓reduceIte, hr, bind_ok]
    simp only [rows] at ih ⊢
    rw [hdrop, List.any_cons]
    have rest := ih j (by omega) (by omega)
    rw [hjv] at rest
    by_cases hs : r.stream = stream
    · by_cases hq : inserted < r.required
      · have hqv : inserted.val < r.required.val := (UScalar.lt_equiv _ _).mp hq
        simp [hs, hq, hqv]
      · have hqv : ¬ inserted.val < r.required.val := fun x => hq ((UScalar.lt_equiv _ _).mpr x)
        simp [hs, hq, hqv, hj, rest]
    · simp [hs, hj, rest]

theorem blocks_spec (d : decoder.Decoder) (h : HeldOk d) (stream inserted : U64) :
    decoder.Decoder.blocks d stream inserted =
      ok ((rows d).any fun r => r.stream = stream && decide (r.required.val > inserted.val)) := by
  rw [decoder.Decoder.blocks, blocks_loop_spec d h stream inserted _ 0#usize (Nat.zero_le _) rfl]
  rfl

/-! ## `earliest` -/

theorem earliest_loop_spec (d : decoder.Decoder) (h : HeldOk d) (stream : U64) :
    ∀ (k : Nat) (idx : Usize), idx.val ≤ d.held_count.val → d.held_count.val - idx.val = k →
      ∃ i, decoder.Decoder.earliest_loop d stream idx = ok i ∧
        i.val = idx.val + ((rows d).drop idx.val).findIdx fun r => r.stream = stream := by
  intro k
  induction k with
  | zero =>
    intro idx hle hk
    rw [decoder.Decoder.earliest_loop]
    have hnot : ¬ idx < d.held_count := fun hl => by
      have := (UScalar.lt_equiv _ _).mp hl; omega
    have hnil : (rows d).drop idx.val = [] :=
      List.drop_eq_nil_of_le (by simp only [rows, List.length_take]; omega)
    simp only [hnot, ↓reduceIte, hnil, List.findIdx_nil]
    exact ⟨_, rfl, by omega⟩
  | succ k ih =>
    intro idx hle hk
    have hlt : idx.val < d.held_count.val := by omega
    have hlt' : idx < d.held_count := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨r, hr, hdrop, _⟩ := vec_at d.held d.held_count.val idx hlt h
    obtain ⟨j, hj, hjv⟩ := succ_ok idx d.held_count.val hlt (len_le_max d h)
    rw [decoder.Decoder.earliest_loop]
    simp only [hlt', ↓reduceIte, hr, bind_ok]
    simp only [rows] at ih ⊢
    rw [hdrop, List.findIdx_cons]
    by_cases hs : r.stream = stream
    · simp only [hs, ↓reduceIte, decide_true]
      exact ⟨_, rfl, by omega⟩
    · simp only [hs, ↓reduceIte, hj, bind_ok, decide_false, Bool.false_eq_true]
      obtain ⟨i, hi, hiv⟩ := ih j (by omega) (by omega)
      rw [hjv] at hiv
      exact ⟨i, hi, by omega⟩

theorem earliest_spec (d : decoder.Decoder) (h : HeldOk d) (stream : U64) :
    ∃ i, decoder.Decoder.earliest d stream = ok i ∧
      i.val = (rows d).findIdx fun r => r.stream = stream := by
  obtain ⟨i, hi, hiv⟩ := earliest_loop_spec d h stream _ 0#usize (Nat.zero_le _) rfl
  refine ⟨i, hi, ?_⟩
  rw [hiv]
  simp

/-! ## `blocked_count` -/

/-- Row `r` needs more than `inserted`. -/
def blocked (inserted : U64) (r : decoder.Held) : Bool := decide (r.required.val > inserted.val)

/-- Row `r`, after the rows `pre`, is blocked and no earlier blocked row is
on its stream. -/
def firstBlocked (inserted : U64) (pre : List decoder.Held) (r : decoder.Held) : Bool :=
  blocked inserted r && !(pre.any fun q => decide (q.stream = r.stream) && blocked inserted q)

/-- The rows of `rs`, after the rows `pre`, that `firstBlocked` counts. -/
def fbCount (inserted : U64) : List decoder.Held → List decoder.Held → Nat
  | _, [] => 0
  | pre, r :: rs => (if firstBlocked inserted pre r then 1 else 0) + fbCount inserted (pre ++ [r]) rs

theorem first_blocked_loop_spec (v : alloc.vec.Vec decoder.Held) (idx : Usize) (ins i : U64)
    (hidx : idx.val ≤ v.length) :
    ∀ (k : Nat) (e : Usize), e.val ≤ idx.val → idx.val - e.val = k →
      decoder.Decoder.first_blocked_loop v idx ins i e =
        ok (!(((v.val.take idx.val).drop e.val).any
          fun q => decide (q.stream = i) && blocked ins q)) := by
  intro k
  induction k with
  | zero =>
    intro e hle hk
    rw [decoder.Decoder.first_blocked_loop]
    have hnot : ¬ e < idx := fun hl => by
      have := (UScalar.lt_equiv _ _).mp hl; omega
    have hnil : (v.val.take idx.val).drop e.val = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_take]; omega)
    simp only [hnot, ↓reduceIte, hnil, List.any_nil, Bool.not_false]
  | succ k ih =>
    intro e hle hk
    have hlt : e.val < idx.val := by omega
    have hlt' : e < idx := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨r, hr, hdrop, _⟩ := vec_at v idx.val e hlt hidx
    obtain ⟨j, hj, hjv⟩ := succ_ok e idx.val hlt (Nat.le_trans hidx v.len_ineq)
    rw [decoder.Decoder.first_blocked_loop]
    simp only [hlt', ↓reduceIte, hr, bind_ok]
    rw [hdrop, List.any_cons]
    have rest := ih j (by omega) (by omega)
    rw [hjv] at rest
    by_cases hs : r.stream = i
    · by_cases hq : ins < r.required
      · have hqv : ins.val < r.required.val := (UScalar.lt_equiv _ _).mp hq
        simp [hs, hq, hqv, blocked]
      · have hqv : ¬ ins.val < r.required.val := fun x => hq ((UScalar.lt_equiv _ _).mpr x)
        simp [hs, hq, hqv, hj, rest, blocked]
    · simp [hs, hj, rest]

theorem first_blocked_spec (d : decoder.Decoder) (h : HeldOk d) (idx : Usize) (ins : U64)
    (hi : idx.val < d.held_count.val) (r : decoder.Held)
    (hr : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice decoder.Held) d.held idx =
      ok r) :
    decoder.Decoder.first_blocked d idx ins = ok (firstBlocked ins (d.held.val.take idx.val) r) := by
  rw [decoder.Decoder.first_blocked]
  simp only [hr, bind_ok]
  by_cases hle : r.required ≤ ins
  · have hlev : r.required.val ≤ ins.val := (UScalar.le_equiv _ _).mp hle
    have hb : blocked ins r = false := by simp [blocked]; omega
    simp only [hle, ↓reduceIte, firstBlocked, hb, Bool.false_and]
  · have hlev : ¬ r.required.val ≤ ins.val := fun x => hle ((UScalar.le_equiv _ _).mpr x)
    have hb : blocked ins r = true := by simp [blocked]; omega
    simp only [hle, ↓reduceIte, firstBlocked, hb, Bool.true_and]
    rw [first_blocked_loop_spec d.held idx ins r.stream (by have : d.held_count.val ≤ d.held.length := h; omega)
      _ 0#usize (Nat.zero_le _) rfl]
    simp

theorem rows_take (d : decoder.Decoder) (i : Nat) (hi : i ≤ d.held_count.val) :
    (rows d).take i = d.held.val.take i := by
  rw [rows, List.take_take, Nat.min_eq_left hi]

theorem blocked_count_loop_spec (d : decoder.Decoder) (h : HeldOk d) (ins : U64) :
    ∀ (k : Nat) (count idx : Usize), count.val ≤ idx.val → idx.val ≤ d.held_count.val →
      d.held_count.val - idx.val = k →
      ∃ c : Usize, decoder.Decoder.blocked_count_loop d ins count idx = ok c ∧
        c.val = count.val + fbCount ins ((rows d).take idx.val) ((rows d).drop idx.val) := by
  intro k
  induction k with
  | zero =>
    intro count idx hc hle hk
    rw [decoder.Decoder.blocked_count_loop]
    have hnot : ¬ idx < d.held_count := fun hl => by
      have := (UScalar.lt_equiv _ _).mp hl; omega
    have hnil : (rows d).drop idx.val = [] :=
      List.drop_eq_nil_of_le (by simp only [rows, List.length_take]; omega)
    simp only [hnot, ↓reduceIte, hnil, fbCount]
    exact ⟨_, rfl, by omega⟩
  | succ k ih =>
    intro count idx hc hle hk
    have hlt : idx.val < d.held_count.val := by omega
    have hlt' : idx < d.held_count := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨r, hr, hdrop, htake⟩ := vec_at d.held d.held_count.val idx hlt h
    obtain ⟨j, hj, hjv⟩ := succ_ok idx d.held_count.val hlt (len_le_max d h)
    have fb := first_blocked_spec d h idx ins hlt r hr
    rw [decoder.Decoder.blocked_count_loop]
    simp only [hlt', ↓reduceIte, fb, bind_ok]
    have hd : (rows d).drop idx.val = r :: (rows d).drop (idx.val + 1) := hdrop
    rw [hd, rows_take d idx.val (by omega), fbCount]
    cases hb : firstBlocked ins (d.held.val.take idx.val) r with
    | true =>
      obtain ⟨c1, hc1, hc1v⟩ := succ_ok count d.held_count.val (by omega) (len_le_max d h)
      simp only [↓reduceIte, hc1, hj, bind_ok]
      obtain ⟨c, hcr, hcv⟩ := ih c1 j (by omega) (by omega) (by omega)
      rw [hjv, rows_take d (idx.val + 1) (by omega), htake] at hcv
      exact ⟨c, hcr, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hj, bind_ok]
      obtain ⟨c, hcr, hcv⟩ := ih count j (by omega) (by omega) (by omega)
      rw [hjv, rows_take d (idx.val + 1) (by omega), htake] at hcv
      exact ⟨c, hcr, by omega⟩

/-- The positions of `l` whose value is neither in `s` nor earlier in `l`. -/
def firstCnt : List Nat → List Nat → Nat
  | _, [] => 0
  | s, a :: xs => (if a ∈ s then 0 else 1) + firstCnt (s ++ [a]) xs

theorem firstCnt_filter (s l : List Nat) :
    firstCnt s l = (l.filter fun a => decide (a ∉ s)).eraseDups.length := by
  induction l generalizing s with
  | nil => simp [firstCnt, List.eraseDups]
  | cons a xs ih =>
    rw [firstCnt, ih (s ++ [a])]
    by_cases ha : a ∈ s
    · have hf : (xs.filter fun x => decide (x ∉ s ++ [a])) = xs.filter fun x => decide (x ∉ s) := by
        apply List.filter_congr
        intro x _
        by_cases hx : x ∈ s
        · simp [hx]
        · have : x ≠ a := fun e => hx (e ▸ ha)
          simp [hx, this]
      rw [hf]; simp [ha]
    · rw [List.filter_cons]
      simp only [ha, not_false_eq_true, decide_true, ↓reduceIte, List.eraseDups_cons,
        List.length_cons, List.filter_filter]
      have hf : (xs.filter fun x => decide (x ∉ s ++ [a])) =
          xs.filter fun x => (!x == a) && decide (x ∉ s) := by
        apply List.filter_congr
        intro x _
        by_cases hx : x = a
        · simp [hx]
        · simp [hx]
      rw [hf]
      omega

/-- The positions of a list holding the first occurrence of their value
number the length of its `eraseDups`. -/
theorem firstCnt_nil (l : List Nat) : firstCnt [] l = l.eraseDups.length := by
  rw [firstCnt_filter]
  simp

/-- The streams of the blocked rows, in order. -/
def keys (ins : U64) (l : List decoder.Held) : List Nat :=
  (l.filter (blocked ins)).map fun r => r.stream.val

theorem fbCount_eq (ins : U64) (pre rs : List decoder.Held) :
    fbCount ins pre rs = firstCnt (keys ins pre) (keys ins rs) := by
  induction rs generalizing pre with
  | nil => simp [fbCount, keys, firstCnt]
  | cons r rs ih =>
    rw [fbCount, ih]
    cases hb : blocked ins r with
    | false =>
      have hf : firstBlocked ins pre r = false := by simp [firstBlocked, hb]
      have hk : keys ins (pre ++ [r]) = keys ins pre := by simp [keys, List.filter_append, hb]
      have hk' : keys ins (r :: rs) = keys ins rs := by simp [keys, hb]
      rw [hf, hk, hk']
      simp
    | true =>
      have hk : keys ins (pre ++ [r]) = keys ins pre ++ [r.stream.val] := by
        simp [keys, List.filter_append, hb]
      have hk' : keys ins (r :: rs) = r.stream.val :: keys ins rs := by
        simp [keys, hb]
      have hiff : (pre.any fun q => decide (q.stream = r.stream) && blocked ins q) = true ↔
          r.stream.val ∈ keys ins pre := by
        simp only [keys, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_map,
          List.mem_filter]
        constructor
        · rintro ⟨q, hq, hs, hbq⟩; exact ⟨q, ⟨hq, hbq⟩, by rw [hs]⟩
        · rintro ⟨q, ⟨hq, hbq⟩, hs⟩; exact ⟨q, hq, UScalar.val_eq_imp _ _ hs, hbq⟩
      rw [hk, hk', firstCnt]
      by_cases hm : r.stream.val ∈ keys ins pre
      · have hf : firstBlocked ins pre r = false := by simp [firstBlocked, hb, hiff.mpr hm]
        simp [hf, hm]
      · have hf : firstBlocked ins pre r = true := by
          have : (pre.any fun q => decide (q.stream = r.stream) && blocked ins q) = false := by
            cases e : (pre.any fun q => decide (q.stream = r.stream) && blocked ins q) with
            | false => rfl
            | true => exact absurd (hiff.mp e) hm
          simp only [firstBlocked, hb, this, Bool.not_false, Bool.and_self]
        simp [hf, hm]

theorem blocked_count_spec (d : decoder.Decoder) (h : HeldOk d) (inserted : U64) :
    ∃ n, decoder.Decoder.blocked_count d inserted = ok n ∧
      n.val = (((rows d).filter fun r => decide (r.required.val > inserted.val)).map
        fun r => r.stream.val).eraseDups.length := by
  obtain ⟨c, hc, hcv⟩ := blocked_count_loop_spec d h inserted _ 0#usize 0#usize
    (Nat.le_refl _) (Nat.zero_le _) rfl
  refine ⟨c, hc, ?_⟩
  have h0 : (0#usize).val = 0 := rfl
  have hk0 : keys inserted [] = [] := rfl
  rw [hcv, h0, List.take_zero, List.drop_zero, fbCount_eq, hk0, firstCnt_nil, Nat.zero_add]
  rfl

/-! ## `drop_held` -/

theorem set_eraseIdx {α : Type} (T : List α) (a : Nat) (ha : a + 1 < T.length) :
    (T.set a (T[a + 1]'ha)).eraseIdx (a + 1) = T.eraseIdx a := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, ha, show a < T.length by omega]
  · intro j h1 h2
    simp only [List.getElem_eraseIdx, List.getElem_set]
    by_cases hj : j < a
    · have : j < a + 1 := by omega
      have hne : a ≠ j := by omega
      simp [hj, this, hne]
    · by_cases hja : j = a
      · subst hja; simp
      · have h3 : ¬ j < a + 1 := by omega
        have hne : a ≠ j + 1 := by omega
        simp [hj, h3, hne]

theorem drop_held_loop_spec :
    ∀ (k : Nat) (s : decoder.Decoder) (a : Usize), a.val < s.held_count.val →
      s.held_count.val ≤ s.held.length → s.held_count.val - a.val = k →
      ∃ H : alloc.vec.Vec decoder.Held, decoder.Decoder.drop_held_loop s a =
          ok (s.table, s.scratch, s.capacity, s.max_capacity, s.inserted, s.blocked_streams, H,
            s.held_count, s.limits, s.excess) ∧
        H.length = s.held.length ∧
        H.val.take (s.held_count.val - 1) = (s.held.val.take s.held_count.val).eraseIdx a.val := by
  intro k
  induction k with
  | zero => intro s a ha _ hk; omega
  | succ k ih =>
    intro s a ha hn hk
    have hn' : s.held_count.val ≤ s.held.val.length := hn
    obtain ⟨j, hj, hjv⟩ := succ_ok a s.held_count.val ha (Nat.le_trans hn s.held.len_ineq)
    rw [decoder.Decoder.drop_held_loop]
    simp only [hj, bind_ok]
    by_cases hlt : j.val < s.held_count.val
    · have hlt' : j < s.held_count := (UScalar.lt_equiv _ _).mpr hlt
      have hjl : j.val < s.held.length := by omega
      have hal : a.val < s.held.length := by omega
      simp only [hlt', ↓reduceIte, vec_index s.held j hjl, vec_index_mut s.held a hal, bind_ok]
      obtain ⟨H, hH, hHl, hHt⟩ := ih { s with held := s.held.set a (s.held.val[j.val]'hjl) } j
        hlt (by show s.held_count.val ≤ (s.held.set a _).length; rw [alloc.vec.Vec.set_length]; exact hn) (by show s.held_count.val - j.val = k; omega)
      refine ⟨H, hH, by simpa using hHl, ?_⟩
      rw [hHt]
      simp only [alloc.vec.Vec.set_val_eq, List.take_set, hjv]
      have hT : a.val + 1 < (s.held.val.take s.held_count.val).length := by simp; omega
      have e := set_eraseIdx (s.held.val.take s.held_count.val) a.val hT
      rw [List.getElem_take] at e
      exact e
    · have hnot : ¬ j < s.held_count := fun x => hlt ((UScalar.lt_equiv _ _).mp x)
      simp only [hnot, ↓reduceIte]
      refine ⟨s.held, rfl, rfl, ?_⟩
      have hav : a.val = s.held_count.val - 1 := by omega
      rw [List.eraseIdx_eq_take_drop_succ, List.take_take, hav]
      have hd : (s.held.val.take s.held_count.val).drop (s.held_count.val - 1 + 1) = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      rw [hd, List.append_nil, Nat.min_eq_left (by omega)]

theorem drop_held_spec (d : decoder.Decoder) (h : HeldOk d) (index : Usize)
    (hi : index.val < d.held_count.val) :
    ∃ d', decoder.Decoder.drop_held d index = ok d' ∧ HeldOk d' ∧
      rows d' = (rows d).eraseIdx index.val ∧ d'.held.length = d.held.length ∧
      { d' with held := d.held, held_count := d.held_count } = d := by
  obtain ⟨H, hH, hHl, hHt⟩ := drop_held_loop_spec _ d index hi h rfl
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.sub_spec (x := d.held_count) (y := 1#usize)
    (by rw [one_val]; omega))
  have hcall : decoder.Decoder.drop_held d index = ok { d with held := H, held_count := m } := by
    rw [decoder.Decoder.drop_held, hH]
    simp [hm]
  refine ⟨_, hcall, ?_, ?_, ?_, rfl⟩
  · show m.val ≤ H.length
    rw [hmv.1, one_val, hHl]; have : d.held_count.val ≤ d.held.length := h; omega
  · show H.val.take m.val = _
    rw [hmv.1, one_val, hHt]; rfl
  · exact hHl

/-! ## `abandon` -/

theorem held_take_set_succ {α : Type} (H : List α) (k : Nat) (x : α) (hk : k < H.length) :
    (H.set k x).take (k + 1) = H.take k ++ [x] := by
  have hl : k < (H.set k x).length := by simp; omega
  rw [← List.take_append_getElem hl, List.getElem_set_self, List.take_set,
    List.set_eq_of_length_le (by simp)]

theorem abandon_loop_spec (stream : U64) :
    ∀ (k : Nat) (s : decoder.Decoder) (kept idx : Usize), kept.val ≤ idx.val →
      idx.val ≤ s.held_count.val → s.held_count.val ≤ s.held.length →
      s.held_count.val - idx.val = k →
      ∃ (H : alloc.vec.Vec decoder.Held) (kept' : Usize),
        decoder.Decoder.abandon_loop s stream kept idx =
          ok (s.table, s.scratch, s.capacity, s.max_capacity, s.inserted, s.blocked_streams, H,
            s.limits, s.excess, kept') ∧
        H.length = s.held.length ∧
        kept'.val = kept.val + (((s.held.val.take s.held_count.val).drop idx.val).filter
          fun r => r.stream != stream).length ∧
        H.val.take kept'.val = s.held.val.take kept.val ++
          (((s.held.val.take s.held_count.val).drop idx.val).filter fun r => r.stream != stream) := by
  intro k
  induction k with
  | zero =>
    intro s kept idx hki hle hn hk
    rw [decoder.Decoder.abandon_loop]
    have hnot : ¬ idx < s.held_count := fun hl => by
      have := (UScalar.lt_equiv _ _).mp hl; omega
    have hnil : (s.held.val.take s.held_count.val).drop idx.val = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_take]; omega)
    simp only [hnot, ↓reduceIte, hnil, List.filter_nil, List.length_nil, List.append_nil]
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro s kept idx hki hle hn hk
    have hn' : s.held_count.val ≤ s.held.val.length := hn
    have hlt : idx.val < s.held_count.val := by omega
    have hlt' : idx < s.held_count := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨r, hr, hdrop, _⟩ := vec_at s.held s.held_count.val idx hlt hn
    obtain ⟨j, hj, hjv⟩ := succ_ok idx s.held_count.val hlt (Nat.le_trans hn s.held.len_ineq)
    rw [hdrop, List.filter_cons]
    cases hp : (r.stream != stream) with
    | true =>
      have hkl : kept.val < s.held.length := by omega
      obtain ⟨k1, hk1, hk1v⟩ := succ_ok kept s.held_count.val (by omega)
        (Nat.le_trans hn s.held.len_ineq)
      have hstep : decoder.Decoder.abandon_loop s stream kept idx =
          decoder.Decoder.abandon_loop { s with held := s.held.set kept r } stream k1 j := by
        rw [decoder.Decoder.abandon_loop]
        have hne : r.stream.val ≠ stream.val := fun e => by
          simp [UScalar.val_eq_imp _ _ e] at hp
        simp [hlt', hr, hne, vec_index_mut s.held kept hkl, hk1, hj]
      rw [hstep]
      simp only [↓reduceIte]
      obtain ⟨H, kept', hH, hHl, hkv, hHt⟩ := ih { s with held := s.held.set kept r } k1 j
        (by show k1.val ≤ j.val; omega) (by show j.val ≤ s.held_count.val; omega)
        (by show s.held_count.val ≤ (s.held.set kept r).val.length
            simp only [alloc.vec.Vec.set_val_eq, List.length_set]; exact hn')
        (by show s.held_count.val - j.val = k; omega)
      have hsame : ((s.held.set kept r).val.take s.held_count.val).drop j.val =
          (s.held.val.take s.held_count.val).drop (idx.val + 1) := by
        have hkj : kept.val < idx.val + 1 := by omega
        rw [hjv]
        simp only [alloc.vec.Vec.set_val_eq, List.take_set, List.drop_set, hkj, ↓reduceIte]
      simp only at hH hHl hkv hHt
      refine ⟨H, kept', hH, by simpa using hHl, ?_, ?_⟩
      · rw [hkv, hsame, hk1v, List.length_cons]; omega
      · rw [hHt, hsame, hk1v, alloc.vec.Vec.set_val_eq, held_take_set_succ _ _ _ hkl,
          List.append_assoc, List.singleton_append]
    | false =>
      have hstep : decoder.Decoder.abandon_loop s stream kept idx =
          decoder.Decoder.abandon_loop { s with held := s.held } stream kept j := by
        rw [decoder.Decoder.abandon_loop]
        have heq : r.stream = stream := by simpa using hp
        simp [hlt', hr, heq, hj]
      rw [hstep]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨H, kept', hH, hHl, hkv, hHt⟩ := ih { s with held := s.held } kept j
        (by show kept.val ≤ j.val; omega) (by show j.val ≤ s.held_count.val; omega)
        (by show s.held_count.val ≤ s.held.val.length; exact hn')
        (by show s.held_count.val - j.val = k; omega)
      refine ⟨H, kept', hH, hHl, ?_, ?_⟩
      · rw [hkv, hjv]
      · rw [hHt, hjv]

theorem abandon_spec (d : decoder.Decoder) (h : HeldOk d) (stream : U64) :
    ∃ d', decoder.Decoder.abandon d stream = ok d' ∧ HeldOk d' ∧
      rows d' = (rows d).filter (fun r => r.stream != stream) ∧ d'.held.length = d.held.length ∧
      { d' with held := d.held, held_count := d.held_count } = d := by
  obtain ⟨H, kept', hH, hHl, hkv, hHt⟩ := abandon_loop_spec stream _ d 0#usize 0#usize
    (Nat.le_refl _) (Nat.zero_le _) h rfl
  have hcall : decoder.Decoder.abandon d stream = ok { d with held := H, held_count := kept' } := by
    rw [decoder.Decoder.abandon, hH]
    simp
  refine ⟨_, hcall, ?_, ?_, ?_, rfl⟩
  · show kept'.val ≤ H.length
    rw [hkv, hHl]
    have h1 := List.length_filter_le (fun r : decoder.Held => r.stream != stream)
      ((d.held.val.take d.held_count.val).drop (0#usize).val)
    have h2 : ((d.held.val.take d.held_count.val).drop (0#usize).val).length ≤ d.held_count.val := by
      simp
    have h3 : (0#usize).val = 0 := rfl
    have : d.held_count.val ≤ d.held.length := h
    omega
  · show H.val.take kept'.val = _
    rw [hHt]
    simp [rows]
  · exact hHl

end QpackRefines
