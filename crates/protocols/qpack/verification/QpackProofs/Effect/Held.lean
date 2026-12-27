module

public import QpackProofs.Effect.Integer
public import QpackProofs.Lemmas.HeldRows
import all FictionetProtoQpack.Groups.decoder_Decoder_abandon_loop
import all FictionetProtoQpack.Groups.decoder_Decoder_blocked_count_loop
import all FictionetProtoQpack.Groups.decoder_Decoder_blocks_loop
import all FictionetProtoQpack.Groups.decoder_Decoder_drop_held_loop
import all FictionetProtoQpack.Groups.decoder_Decoder_earliest_loop
import all FictionetProtoQpack.Groups.decoder_Decoder_first_blocked_loop
import all FictionetProtoQpack.Groups.decoder_Decoder_holds_loop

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

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]

/-! ## Reading and writing one slot -/

theorem slice_index {α : Type} (v : Slice α) (i : Usize) (hi : i.val < v.length) :
    Slice.index_usize v i = ok (v.val[i.val]'hi) := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec v i hi)
  rw [hx, hxv]

theorem slice_update {α : Type} (v : Slice α) (i : Usize) (x : α) (hi : i.val < v.length) :
    Slice.update v i x = ok (v.set i x) := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.update_spec v i x hi)
  rw [hy, hyv]

/-- Slot `i` of the first `m` slots: what indexing it returns, and how it
splits the prefix. -/
theorem slice_at {α : Type} (v : Slice α) (m : Nat) (i : Usize) (hi : i.val < m)
    (hm : m ≤ v.length) :
    ∃ r, Slice.index_usize v i = ok r ∧
      (v.val.take m).drop i.val = r :: (v.val.take m).drop (i.val + 1) ∧
      v.val.take (i.val + 1) = v.val.take i.val ++ [r] := by
  have hlen : i.val < v.length := Nat.lt_of_lt_of_le hi hm
  refine ⟨v.val[i.val]'hlen, slice_index v i hlen, ?_, ?_⟩
  · have hlen' : i.val < v.val.length := hlen
    have ht : i.val < (v.val.take m).length := by simp; omega
    rw [List.drop_eq_getElem_cons ht, List.getElem_take]
  · rw [List.take_append_getElem]

/-- The held rows after slot `i` is written through `AsMut`: the old rows
with slot `i` set. -/
theorem held_set (h : H) (back : Slice decoder.Held → H)
    (hback : ∀ x : Slice decoder.Held, x.length = (sh.view h).length → sh.view (back x) = x)
    (i : Usize) (x : decoder.Held) :
    sh.view (back ((sh.view h).set i x)) = (sh.view h).set i x :=
  hback _ (by simp)

theorem one_val : (1#usize).val = 1 := rfl

theorem succ_ok (i : Usize) (n : Nat) (hi : i.val < n) (hn : n ≤ Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
    (by rw [one_val]; omega))
  exact ⟨j, hj, by rw [hjv, one_val]⟩

omit so sr ss in
theorem len_le_max (d : decoder.Decoder O R S H) (h : HeldOk d) : d.held_count.val ≤ Usize.max :=
  Nat.le_trans h (sh.view d.held).property

/-! ## `holds` -/

omit so sr ss in
theorem holds_loop_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (stream : U64) :
    ∀ (k : Nat) (idx : Usize), idx.val ≤ d.held_count.val → d.held_count.val - idx.val = k →
      decoder.Decoder.holds_loop sh.r d stream idx =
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
    obtain ⟨r, hr, hdrop, _⟩ := slice_at (sh.view d.held) d.held_count.val idx hlt h
    obtain ⟨j, hj, hjv⟩ := succ_ok idx d.held_count.val hlt (len_le_max d h)
    rw [decoder.Decoder.holds_loop]
    simp only [hlt', ↓reduceIte, sh.as_ref, hr, bind_ok]
    simp only [rows] at ih ⊢
    rw [hdrop, List.any_cons]
    by_cases hs : r.stream = stream
    · simp [hs]
    · simp only [hs, ↓reduceIte, hj, bind_ok, decide_false, Bool.false_or]
      rw [ih j (by omega) (by omega), hjv]

theorem holds_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (stream : U64) :
    decoder.Decoder.holds so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream = ok ((rows d).any fun r => r.stream = stream) := by
  rw [decoder.Decoder.holds, holds_loop_spec d h stream _ 0#usize (Nat.zero_le _) rfl]
  rfl

/-! ## `blocks` -/

omit so sr ss in
theorem blocks_loop_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (stream inserted : U64) :
    ∀ (k : Nat) (idx : Usize), idx.val ≤ d.held_count.val → d.held_count.val - idx.val = k →
      decoder.Decoder.blocks_loop sh.r d stream inserted idx =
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
    obtain ⟨r, hr, hdrop, _⟩ := slice_at (sh.view d.held) d.held_count.val idx hlt h
    obtain ⟨j, hj, hjv⟩ := succ_ok idx d.held_count.val hlt (len_le_max d h)
    rw [decoder.Decoder.blocks_loop]
    simp only [hlt', ↓reduceIte, sh.as_ref, hr, bind_ok]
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

theorem blocks_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (stream inserted : U64) :
    decoder.Decoder.blocks so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream inserted =
      ok ((rows d).any fun r => r.stream = stream && decide (r.required.val > inserted.val)) := by
  rw [decoder.Decoder.blocks, blocks_loop_spec d h stream inserted _ 0#usize (Nat.zero_le _) rfl]
  rfl

/-! ## `earliest` -/

omit so sr ss in
theorem earliest_loop_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (stream : U64) :
    ∀ (k : Nat) (idx : Usize), idx.val ≤ d.held_count.val → d.held_count.val - idx.val = k →
      ∃ i, decoder.Decoder.earliest_loop sh.r d stream idx = ok i ∧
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
    obtain ⟨r, hr, hdrop, _⟩ := slice_at (sh.view d.held) d.held_count.val idx hlt h
    obtain ⟨j, hj, hjv⟩ := succ_ok idx d.held_count.val hlt (len_le_max d h)
    rw [decoder.Decoder.earliest_loop]
    simp only [hlt', ↓reduceIte, sh.as_ref, hr, bind_ok]
    simp only [rows] at ih ⊢
    rw [hdrop, List.findIdx_cons]
    by_cases hs : r.stream = stream
    · simp only [hs, ↓reduceIte, decide_true]
      exact ⟨_, rfl, by omega⟩
    · simp only [hs, ↓reduceIte, hj, bind_ok, decide_false, Bool.false_eq_true]
      obtain ⟨i, hi, hiv⟩ := ih j (by omega) (by omega)
      rw [hjv] at hiv
      exact ⟨i, hi, by omega⟩

theorem earliest_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (stream : U64) :
    ∃ i, decoder.Decoder.earliest so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream = ok i ∧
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

theorem first_blocked_loop_spec (v : H) (idx : Usize) (ins i : U64)
    (hidx : idx.val ≤ (sh.view v).length) :
    ∀ (k : Nat) (e : Usize), e.val ≤ idx.val → idx.val - e.val = k →
      decoder.Decoder.first_blocked_loop sh.r v idx ins i e =
        ok (!((((sh.view v).val.take idx.val).drop e.val).any
          fun q => decide (q.stream = i) && blocked ins q)) := by
  intro k
  induction k with
  | zero =>
    intro e hle hk
    rw [decoder.Decoder.first_blocked_loop]
    have hnot : ¬ e < idx := fun hl => by
      have := (UScalar.lt_equiv _ _).mp hl; omega
    have hnil : ((sh.view v).val.take idx.val).drop e.val = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_take]; omega)
    simp only [hnot, ↓reduceIte, hnil, List.any_nil, Bool.not_false]
  | succ k ih =>
    intro e hle hk
    have hlt : e.val < idx.val := by omega
    have hlt' : e < idx := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨r, hr, hdrop, _⟩ := slice_at (sh.view v) idx.val e hlt hidx
    obtain ⟨j, hj, hjv⟩ := succ_ok e idx.val hlt (Nat.le_trans hidx (sh.view v).property)
    rw [decoder.Decoder.first_blocked_loop]
    simp only [hlt', ↓reduceIte, sh.as_ref, hr, bind_ok]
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

theorem first_blocked_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (idx : Usize) (ins : U64)
    (hi : idx.val < d.held_count.val) (r : decoder.Held)
    (hr : Slice.index_usize (sh.view d.held) idx = ok r) :
    decoder.Decoder.first_blocked so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d idx ins = ok (firstBlocked ins ((sh.view d.held).val.take idx.val) r) := by
  rw [decoder.Decoder.first_blocked]
  simp only [sh.as_ref, hr, bind_ok]
  by_cases hle : r.required ≤ ins
  · have hlev : r.required.val ≤ ins.val := (UScalar.le_equiv _ _).mp hle
    have hb : blocked ins r = false := by simp [blocked]; omega
    simp only [hle, ↓reduceIte, firstBlocked, hb, Bool.false_and]
  · have hlev : ¬ r.required.val ≤ ins.val := fun x => hle ((UScalar.le_equiv _ _).mpr x)
    have hb : blocked ins r = true := by simp [blocked]; omega
    simp only [hle, ↓reduceIte, firstBlocked, hb, Bool.true_and]
    rw [first_blocked_loop_spec d.held idx ins r.stream (by have : d.held_count.val ≤ (sh.view d.held).length := h; omega)
      _ 0#usize (Nat.zero_le _) rfl]
    simp

omit so sr ss in
theorem rows_take (d : decoder.Decoder O R S H) (i : Nat) (hi : i ≤ d.held_count.val) :
    (rows d).take i = (sh.view d.held).val.take i := by
  rw [rows, List.take_take, Nat.min_eq_left hi]

theorem blocked_count_loop_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (ins : U64) :
    ∀ (k : Nat) (count idx : Usize), count.val ≤ idx.val → idx.val ≤ d.held_count.val →
      d.held_count.val - idx.val = k →
      ∃ c : Usize, decoder.Decoder.blocked_count_loop so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d ins count idx = ok c ∧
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
    obtain ⟨r, hr, hdrop, htake⟩ := slice_at (sh.view d.held) d.held_count.val idx hlt h
    obtain ⟨j, hj, hjv⟩ := succ_ok idx d.held_count.val hlt (len_le_max d h)
    have fb := first_blocked_spec d h idx ins hlt r hr
    rw [decoder.Decoder.blocked_count_loop]
    simp only [hlt', ↓reduceIte, fb, bind_ok]
    have hd : (rows d).drop idx.val = r :: (rows d).drop (idx.val + 1) := hdrop
    rw [hd, rows_take d idx.val (by omega), fbCount]
    cases hb : firstBlocked ins ((sh.view d.held).val.take idx.val) r with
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

theorem blocked_count_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (inserted : U64) :
    ∃ n, decoder.Decoder.blocked_count so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d inserted = ok n ∧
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

omit so sr ss in
theorem drop_held_loop_spec :
    ∀ (k : Nat) (s : decoder.Decoder O R S H) (a : Usize), a.val < s.held_count.val →
      s.held_count.val ≤ (sh.view s.held).length → s.held_count.val - a.val = k →
      ∃ H' : H, decoder.Decoder.drop_held_loop sh.r sh.m s a =
          ok (s.table, s.scratch, s.capacity, s.max_capacity, s.inserted, s.blocked_streams, H',
            s.held_count, s.limits, s.excess) ∧
        (sh.view H').length = (sh.view s.held).length ∧
        (sh.view H').val.take (s.held_count.val - 1) =
          ((sh.view s.held).val.take s.held_count.val).eraseIdx a.val := by
  intro k
  induction k with
  | zero => intro s a ha _ hk; omega
  | succ k ih =>
    intro s a ha hn hk
    have hn' : s.held_count.val ≤ (sh.view s.held).val.length := hn
    obtain ⟨j, hj, hjv⟩ := succ_ok a s.held_count.val ha
      (Nat.le_trans hn (sh.view s.held).property)
    rw [decoder.Decoder.drop_held_loop]
    simp only [hj, bind_ok]
    by_cases hlt : j.val < s.held_count.val
    · have hlt' : j < s.held_count := (UScalar.lt_equiv _ _).mpr hlt
      have hjl : j.val < (sh.view s.held).length := by omega
      have hal : a.val < (sh.view s.held).length := by omega
      obtain ⟨back, hm, hback⟩ := sh.as_mut s.held
      simp only [hlt', ↓reduceIte, sh.as_ref, slice_index (sh.view s.held) j hjl, hm, bind_ok,
        uncurry_apply_pair, slice_update (sh.view s.held) a _ hal]
      have hv := held_set s.held back hback a ((sh.view s.held).val[j.val]'hjl)
      obtain ⟨H', hH, hHl, hHt⟩ := ih { s with held := back ((sh.view s.held).set a
          ((sh.view s.held).val[j.val]'hjl)) } j hlt
        (by show s.held_count.val ≤ (sh.view (back _)).length
            rw [hv, Slice.set_length]; exact hn)
        (by show s.held_count.val - j.val = k; omega)
      refine ⟨H', hH, by rw [hHl]; show (sh.view (back _)).length = _; rw [hv, Slice.set_length], ?_⟩
      rw [hHt]
      show ((sh.view (back _)).val.take s.held_count.val).eraseIdx j.val = _
      rw [hv]
      simp only [Slice.set_val_eq, List.take_set, hjv]
      have hT : a.val + 1 < ((sh.view s.held).val.take s.held_count.val).length := by simp; omega
      have e := set_eraseIdx ((sh.view s.held).val.take s.held_count.val) a.val hT
      rw [List.getElem_take] at e
      exact e
    · have hnot : ¬ j < s.held_count := fun x => hlt ((UScalar.lt_equiv _ _).mp x)
      simp only [hnot, ↓reduceIte]
      refine ⟨s.held, rfl, rfl, ?_⟩
      have hav : a.val = s.held_count.val - 1 := by omega
      rw [List.eraseIdx_eq_take_drop_succ, List.take_take, hav]
      have hd : ((sh.view s.held).val.take s.held_count.val).drop (s.held_count.val - 1 + 1) = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      rw [hd, List.append_nil, Nat.min_eq_left (by omega)]

/-- Named result of `decoder.Decoder.drop_held`. -/
structure DropHeldOut (d : decoder.Decoder O R S H) (index : Usize) where
  d' : decoder.Decoder O R S H
  eq : decoder.Decoder.drop_held so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d index = ok d'
  held : HeldOk d'
  rowsEq : rows d' = (rows d).eraseIdx index.val
  lenEq : (sh.view d'.held).length = (sh.view d.held).length
  same : { d' with held := d.held, held_count := d.held_count } = d

theorem drop_held_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (index : Usize)
    (hi : index.val < d.held_count.val) :
    Nonempty (DropHeldOut d index) := by
  obtain ⟨H1, hH, hHl, hHt⟩ := drop_held_loop_spec _ d index hi h rfl
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.sub_spec (x := d.held_count) (y := 1#usize)
    (by rw [one_val]; omega))
  have hcall : decoder.Decoder.drop_held so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d index = ok { d with held := H1, held_count := m } := by
    rw [decoder.Decoder.drop_held, hH]
    simp [hm]
  exact ⟨{
    d' := { d with held := H1, held_count := m }
    eq := hcall
    held := by
      show m.val ≤ (sh.view H1).length
      rw [hmv.1, one_val, hHl]; have : d.held_count.val ≤ (sh.view d.held).length := h; omega
    rowsEq := by
      show (sh.view H1).val.take m.val = _
      rw [hmv.1, one_val, hHt]; rfl
    lenEq := hHl
    same := rfl
  }⟩

/-! ## `abandon` -/

theorem held_take_set_succ {α : Type} (H : List α) (k : Nat) (x : α) (hk : k < H.length) :
    (H.set k x).take (k + 1) = H.take k ++ [x] := by
  have hl : k < (H.set k x).length := by simp; omega
  rw [← List.take_append_getElem hl, List.getElem_set_self, List.take_set,
    List.set_eq_of_length_le (by simp)]

/-- Result of running `decoder.Decoder.abandon_loop`. -/
structure AbandonLoopResult (s : decoder.Decoder O R S H) (stream : U64) (kept idx : Usize) where
  held' : H
  kept' : Usize
  eq : decoder.Decoder.abandon_loop sh.r sh.m s stream kept idx =
    ok (s.table, s.scratch, s.capacity, s.max_capacity, s.inserted, s.blocked_streams, held',
      s.limits, s.excess, kept')
  lenEq : (sh.view held').length = (sh.view s.held).length
  keptVal : kept'.val = kept.val + ((((sh.view s.held).val.take s.held_count.val).drop idx.val).filter
    fun r => r.stream != stream).length
  takeEq : (sh.view held').val.take kept'.val = (sh.view s.held).val.take kept.val ++
    ((((sh.view s.held).val.take s.held_count.val).drop idx.val).filter
      fun r => r.stream != stream)

omit so sr ss in
theorem abandon_loop_spec (stream : U64) :
    ∀ (k : Nat) (s : decoder.Decoder O R S H) (kept idx : Usize), kept.val ≤ idx.val →
      idx.val ≤ s.held_count.val → s.held_count.val ≤ (sh.view s.held).length →
      s.held_count.val - idx.val = k →
      Nonempty (AbandonLoopResult s stream kept idx) := by
  intro k
  induction k with
  | zero =>
    intro s kept idx hki hle hn hk
    have hnot : ¬ idx < s.held_count := fun hl => by
      have := (UScalar.lt_equiv _ _).mp hl; omega
    have hnil : ((sh.view s.held).val.take s.held_count.val).drop idx.val = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_take]; omega)
    refine ⟨{
      held' := s.held, kept' := kept, eq := ?_, lenEq := rfl,
      keptVal := by simp [hnil], takeEq := by simp [hnil] }⟩
    rw [decoder.Decoder.abandon_loop]
    simp only [hnot, ↓reduceIte]
  | succ k ih =>
    intro s kept idx hki hle hn hk
    have hn' : s.held_count.val ≤ (sh.view s.held).val.length := hn
    have hlt : idx.val < s.held_count.val := by omega
    have hlt' : idx < s.held_count := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨r, hr, hdrop, _⟩ := slice_at (sh.view s.held) s.held_count.val idx hlt hn
    obtain ⟨j, hj, hjv⟩ := succ_ok idx s.held_count.val hlt
      (Nat.le_trans hn (sh.view s.held).property)
    cases hp : (r.stream != stream) with
    | true =>
      have hkl : kept.val < (sh.view s.held).length := by omega
      obtain ⟨k1, hk1, hk1v⟩ := succ_ok kept s.held_count.val (by omega)
        (Nat.le_trans hn (sh.view s.held).property)
      obtain ⟨back, hm, hback⟩ := sh.as_mut s.held
      have hv := held_set s.held back hback kept r
      have hstep : decoder.Decoder.abandon_loop sh.r sh.m s stream kept idx =
          decoder.Decoder.abandon_loop sh.r sh.m
            { s with held := back ((sh.view s.held).set kept r) } stream k1 j := by
        rw [decoder.Decoder.abandon_loop]
        have hne : r.stream.val ≠ stream.val := fun e => by
          simp [UScalar.val_eq_imp _ _ e] at hp
        simp [hlt', sh.as_ref, hr, hne, hm, slice_update (sh.view s.held) kept r hkl, hk1, hj]
      obtain ⟨res⟩ := ih { s with held := back ((sh.view s.held).set kept r) }
        k1 j (by show k1.val ≤ j.val; omega) (by show j.val ≤ s.held_count.val; omega)
        (by show s.held_count.val ≤ (sh.view (back _)).val.length
            rw [hv, Slice.set_val_eq, List.length_set]; exact hn')
        (by show s.held_count.val - j.val = k; omega)
      have hsame : ((((sh.view s.held).set kept r).val.take s.held_count.val).drop j.val) =
          ((sh.view s.held).val.take s.held_count.val).drop (idx.val + 1) := by
        have hkj : kept.val < idx.val + 1 := by omega
        rw [hjv]
        simp only [Slice.set_val_eq, List.take_set, List.drop_set, hkj, ↓reduceIte]
      have hH := res.eq
      have hHl := res.lenEq
      have hkv := res.keptVal
      have hHt := res.takeEq
      simp only [hv] at hH hHl hkv hHt
      refine ⟨{
        held' := res.held', kept' := res.kept',
        eq := by rw [hstep]; exact hH,
        lenEq := by rw [hHl, Slice.set_length],
        keptVal := ?_, takeEq := ?_ }⟩
      · rw [hdrop, List.filter_cons, hp]; simp only [↓reduceIte]
        rw [hkv, hsame, hk1v, List.length_cons]; omega
      · rw [hdrop, List.filter_cons, hp]; simp only [↓reduceIte]
        rw [hHt, hsame, hk1v, Slice.set_val_eq, held_take_set_succ _ _ _ hkl,
          List.append_assoc, List.singleton_append]
    | false =>
      have hstep : decoder.Decoder.abandon_loop sh.r sh.m s stream kept idx =
          decoder.Decoder.abandon_loop sh.r sh.m s stream kept j := by
        rw [decoder.Decoder.abandon_loop]
        have heq : r.stream = stream := by simpa using hp
        simp [hlt', sh.as_ref, hr, heq, hj]
      obtain ⟨res⟩ := ih s kept j
        (by show kept.val ≤ j.val; omega) (by show j.val ≤ s.held_count.val; omega)
        hn (by show s.held_count.val - j.val = k; omega)
      refine ⟨{
        held' := res.held', kept' := res.kept',
        eq := by rw [hstep]; exact res.eq,
        lenEq := res.lenEq,
        keptVal := by rw [hdrop, List.filter_cons, hp]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [res.keptVal, hjv],
        takeEq := by rw [hdrop, List.filter_cons, hp]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [res.takeEq, hjv] }⟩

/-- Named result of `decoder.Decoder.abandon`. -/
structure AbandonOut (d : decoder.Decoder O R S H) (stream : U64) where
  d' : decoder.Decoder O R S H
  eq : decoder.Decoder.abandon so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream = ok d'
  held : HeldOk d'
  rowsEq : rows d' = (rows d).filter (fun r => r.stream != stream)
  lenEq : (sh.view d'.held).length = (sh.view d.held).length
  same : { d' with held := d.held, held_count := d.held_count } = d

theorem abandon_spec (d : decoder.Decoder O R S H) (h : HeldOk d) (stream : U64) :
    Nonempty (AbandonOut d stream) := by
  obtain ⟨res⟩ := abandon_loop_spec stream _ d 0#usize 0#usize
    (Nat.le_refl _) (Nat.zero_le _) h rfl
  have hH := res.eq
  have hHl := res.lenEq
  have hkv := res.keptVal
  have hHt := res.takeEq
  have hcall : decoder.Decoder.abandon so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream =
      ok { d with held := res.held', held_count := res.kept' } := by
    rw [decoder.Decoder.abandon, hH]
    simp
  exact ⟨{
    d' := { d with held := res.held', held_count := res.kept' }
    eq := hcall
    held := by
      show res.kept'.val ≤ (sh.view res.held').length
      rw [hkv, hHl]
      have h1 := List.length_filter_le (fun r : decoder.Held => r.stream != stream)
        (((sh.view d.held).val.take d.held_count.val).drop (0#usize).val)
      have h2 : (((sh.view d.held).val.take d.held_count.val).drop (0#usize).val).length ≤ d.held_count.val := by
        simp
      have h3 : (0#usize).val = 0 := rfl
      have : d.held_count.val ≤ (sh.view d.held).length := h
      omega
    rowsEq := by
      show (sh.view res.held').val.take res.kept'.val = _
      rw [hHt]
      simp [rows]
    lenEq := hHl
    same := rfl
  }⟩

end QpackRefines
