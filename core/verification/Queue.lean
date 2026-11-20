module

public import FictionetCore
public import Table
public import QueueFacts

@[expose] public section

/-! # The fixed queue

Theorems about the Aeneas translation of `core/src/queue.rs`, one per
translated function, for every input. A queue `q` holds the list `xs` when
`Holds q xs`: its count is `xs.length`, at most `N`, and item `k` of `xs`
sits in slot `pos N q.head k`, counting on from the head slot and wrapping at
the end of the slots. Slots at offsets from the count to capacity are empty.
-/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)

namespace QueueProofs

variable {T : Type} {N : Usize}

/-- The slot `k` places after `head`, wrapping once at `N`. -/
def pos (N : Nat) (head k : Nat) : Nat := if head + k < N then head + k else head + k - N

/-- The queue `q` holds `xs`, oldest first. -/
def Holds (q : queue.Queue T N) (xs : List T) : Prop :=
  q.len.val = xs.length ∧ xs.length ≤ N.val ∧
    ((0 < N.val → q.head.val < N.val) ∧
      ∀ k, xs.length ≤ k → k < N.val → q.slots.val[pos N.val q.head.val k]? = some none) ∧
    ∀ k (hk : k < xs.length), q.slots.val[pos N.val q.head.val k]? = some (some xs[k])

theorem slots_length (q : queue.Queue T N) : q.slots.val.length = N.val := q.slots.property

/-- A physical slot outside the occupied window contains no item. -/
theorem vacant_slot (q : queue.Queue T N) (xs : List T) (held : Holds q xs)
    (i : Nat) (inside : i < N.val)
    (outside : ∀ k, k < xs.length → pos N.val q.head.val k ≠ i) :
    q.slots.val[i]? = some none := by
  have head := held.2.2.1.1 (by omega)
  let k := if q.head.val ≤ i then i - q.head.val else N.val - q.head.val + i
  have offset : k < N.val := by dsimp [k]; split <;> omega
  have address : pos N.val q.head.val k = i := by
    unfold pos
    dsimp [k]
    split <;> rename_i order <;> split <;> omega
  have lower : xs.length ≤ k := by
    by_contra! occupied
    exact outside k occupied address
  rw [← address]
  exact held.2.2.1.2 k lower offset

theorem new_spec (T : Type) (N : Usize) :
    ∃ q, queue.Queue.new T N = ok q ∧ Holds q [] := by
  unfold queue.Queue.new
  have hs := core.array.from_fn.spec N
    (queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N) ()
    (fun _ _ => True) (fun _ (o : Option T) => o = none) trivial
    (fun i g _ _ => by
      simp [queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut])
  obtain ⟨a, ha, empty⟩ := ok_of_spec hs
  refine ⟨{ slots := a, head := 0#usize, len := 0#usize }, by simp [ha], ?_⟩
  refine ⟨rfl, by simp, ⟨fun h => by simpa using h, ?_⟩, fun k hk => by simp at hk⟩
  intro k _ hk
  have inside : k < a.val.length := by simpa only [a.property] using hk
  change a.val[pos N.val 0 k]? = some none
  rw [show pos N.val 0 k = k by simp [pos, hk], List.getElem?_eq_getElem inside, empty k inside]

theorem default_spec (T : Type) (N : Usize) :
    ∃ q, queue.Queue.Insts.CoreDefaultDefault.default T N = ok q ∧ Holds q [] :=
  new_spec T N

theorem len_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) :
    ∃ n, queue.Queue.impl.len q = ok n ∧ n.val = xs.length :=
  ⟨q.len, rfl, h.1⟩

theorem is_empty_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) :
    queue.Queue.is_empty q = ok (decide (xs = [])) := by
  unfold queue.Queue.is_empty
  have hl := h.1
  cases xs with
  | nil =>
    have hz : q.len = 0#usize := by simp at hl; scalar_tac
    simp [hz]
  | cons x rest =>
    have hz : q.len ≠ 0#usize := by
      intro he
      have : q.len.val = 0 := by rw [he]; rfl
      simp at hl
      omega
    simp [hz]

theorem get_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) (i : Usize) :
    queue.Queue.get q i = ok xs[i.val]? := by
  unfold queue.Queue.get
  have len := h.1
  have capacity := h.2.1
  by_cases outside : i ≥ q.len
  · have lower := (UScalar.le_equiv _ _).mp outside
    simp only [outside, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega)]
  · have inside : i.val < xs.length := by
      have := h.1
      have := (UScalar.le_equiv _ _).not.mp outside
      omega
    have head := h.2.2.1.1 (by omega)
    obtain ⟨room, sub, roomVal⟩ := ok_of_spec
      (Usize.sub_spec (x := N) (y := q.head) (by omega))
    have address : ∃ slot : Usize,
        (if i < room then q.head + i else i - room) = ok slot ∧
        slot.val = pos N.val q.head.val i.val := by
      by_cases before : i < room
      · have order := (UScalar.lt_equiv _ _).mp before
        obtain ⟨slot, add, value⟩ := ok_of_spec
          (Usize.add_spec (x := q.head) (y := i) (by scalar_tac))
        exact ⟨slot, by simp [before, add], by rw [value]; unfold pos; split <;> omega⟩
      · have order := (UScalar.lt_equiv _ _).not.mp before
        obtain ⟨slot, sub, value⟩ := ok_of_spec
          (Usize.sub_spec (x := i) (y := room) (by omega))
        exact ⟨slot, by simp [before, sub], by rw [value.1]; unfold pos; split <;> omega⟩
    obtain ⟨slot, address, value⟩ := address
    have slot := h.2.2.2 i.val inside
    simp only [outside, ↓reduceIte, sub, bind_ok, address]
    simp [Array.index_usize, value, slot, List.getElem?_eq_getElem inside]

/-- `push` puts the item after the newest, or, on a full queue, hands it back
and leaves the queue as it was. -/
theorem push_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) (item : T) :
    ∃ r q', queue.Queue.push q item = ok (r, q') ∧
      ((xs.length < N.val ∧ r = .Ok () ∧ Holds q' (xs ++ [item])) ∨
       (N.val ≤ xs.length ∧ r = .Err item ∧ q' = q)) := by
  obtain ⟨hl, hle, ⟨hhead, vacant⟩, hslots⟩ := h
  unfold queue.Queue.push
  by_cases hfull : N.val ≤ xs.length
  · have hge : q.len ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    simp only [hge, ↓reduceIte]
    exact ⟨_, _, rfl, Or.inr ⟨hfull, rfl, rfl⟩⟩
  · have hlt : xs.length < N.val := by omega
    have hng : ¬ q.len ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hN : 0 < N.val := by omega
    have hh := hhead hN
    simp only [hng, ↓reduceIte]
    obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := q.head) (by omega))
    simp only [hroom, bind_ok]
    -- The slot after the newest.
    have hat : ∃ slot : Usize, (if q.len < room then q.head + q.len else q.len - room) = ok slot ∧
        slot.val = pos N.val q.head.val xs.length := by
      by_cases hr : q.len < room
      · have hrv : q.len.val < room.val := (UScalar.lt_equiv _ _).mp hr
        obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := q.head) (y := q.len) (by scalar_tac))
        refine ⟨s, by simp [hr, hs], ?_⟩
        rw [hsv]; unfold pos; split <;> omega
      · have hrv : ¬ q.len.val < room.val := fun h' => hr ((UScalar.lt_equiv _ _).mpr h')
        obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := room) (by omega))
        refine ⟨s, by simp [hr, hs], ?_⟩
        rw [hsv.1]; unfold pos; split <;> omega
    obtain ⟨slot, hat, hatv⟩ := hat
    have hatN : slot.val < N.val := by rw [hatv, pos]; split <;> omega
    have hatN' : slot < N := (UScalar.lt_equiv _ _).mpr hatN
    have hatl : slot.val < q.slots.val.length := by rw [slots_length]; exact hatN
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
    have hidx : Array.index_usize q.slots slot = ok q.slots.val[slot.val] := by
      simp [Array.index_usize, List.getElem?_eq_getElem hatl]
    have hupd0 : ∀ a : Array (Option T) N, slot.val < a.val.length →
        Array.update a slot (some item) = ok (a.set slot (some item)) := by
      intro a ha
      simp [Array.update, List.getElem?_eq_getElem ha]
      rfl
    have hupd : Array.update (q.slots.set slot q.slots.val[slot.val]) slot (some item) =
        ok (q.slots.set slot (some item)) := by
      rw [hupd0 _ (by simpa using hatl)]
      congr 1
      simp only [Array.eq_iff, Array.set_val_eq, List.set_set]
    simp only [hat, bind_ok, massert, hatN', ↓reduceIte, Array.index_mut_usize, hidx, bind_tc_ok]
    refine ⟨.Ok (), { q with slots := q.slots.set slot (some item), len := i },
      by simp [hupd, hi], Or.inl ⟨hlt, rfl, ?_⟩⟩
    refine ⟨by simp [hiv, hl], by simp; omega, ⟨fun _ => hh, ?_⟩, fun k hk => ?_⟩
    · intro k lower upper
      simp only [List.length_append, List.length_singleton] at lower
      have different : slot.val ≠ pos N.val q.head.val k := by
        rw [hatv]; unfold pos; split <;> split <;> omega
      rw [Array.set_val_eq, List.getElem?_set_ne different, vacant k (by omega) upper]
    · simp only [List.length_append, List.length_singleton] at hk
      simp only [Array.set_val_eq]
      by_cases hkl : k = xs.length
      · subst hkl
        rw [← hatv, List.getElem?_set_self hatl]
        simp
      · have hk' : k < xs.length := by omega
        have hne : slot.val ≠ pos N.val q.head.val k := by
          rw [hatv]; unfold pos; split <;> split <;> omega
        rw [List.getElem?_set_ne hne, hslots k hk', List.getElem_append_left hk']

/-- `pop` takes out the oldest item, or nothing from an empty queue. -/
theorem pop_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) :
    ∃ q', queue.Queue.pop q = ok (xs.head?, q') ∧ Holds q' xs.tail := by
  unfold queue.Queue.pop
  cases xs with
  | nil =>
    have hl := h.1
    have hz : q.len = 0#usize := by scalar_tac
    simp only [hz, ↓reduceIte]
    exact ⟨q, rfl, h⟩
  | cons x rest =>
    obtain ⟨hl, hle, ⟨hhead, vacant⟩, hslots⟩ := h
    simp only [List.length_cons] at hl hle
    have hN : 0 < N.val := by omega
    have hh := hhead hN
    have hnz : ¬ q.len = 0#usize := by
      intro hz
      have : q.len.val = 0 := by rw [hz]; rfl
      omega
    have hng : ¬ q.head ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hhl : q.head.val < q.slots.val.length := by rw [slots_length]; exact hh
    have hidx : Array.index_usize q.slots q.head = ok q.slots.val[q.head.val] := by
      simp [Array.index_usize, List.getElem?_eq_getElem hhl]
    have hfirst : q.slots.val[q.head.val] = some x := by
      have := hslots 0 (by simp)
      have hp0 : pos N.val q.head.val 0 = q.head.val := by unfold pos; split <;> omega
      rw [hp0, List.getElem?_eq_getElem hhl] at this
      simpa using this
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.head) (y := 1#usize) (by scalar_tac))
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
    have h1v : (1#usize).val = 1 := rfl
    rw [h1v] at hiv
    have hdv' : d.val = q.len.val - 1 := by rw [hdv.1, h1v]
    simp only [hnz, hng, ↓reduceIte, Array.index_mut_usize, hidx, bind_tc_ok, bind_ok,
      core.option.Option.take, hfirst, hi, hd]
    -- The new head: one on, wrapping at the end.
    have hnew : ∃ h1 : Usize, (if i ≥ N then ok 0#usize else ok i) = ok h1 ∧
        h1.val = pos N.val q.head.val 1 := by
      by_cases hw : i ≥ N
      · have hwv : N.val ≤ i.val := (UScalar.le_equiv _ _).mp hw
        refine ⟨0#usize, by simp [hw], ?_⟩
        have h0 : (0#usize).val = 0 := rfl
        rw [h0]; unfold pos; split <;> omega
      · have hwv : ¬ N.val ≤ i.val := fun h' => hw ((UScalar.le_equiv _ _).mpr h')
        refine ⟨i, by simp [hw], ?_⟩
        unfold pos; split <;> omega
    obtain ⟨h1, hh1, hh1v⟩ := hnew
    simp only [hh1, bind_ok, List.head?_cons, List.tail_cons]
    refine ⟨_, rfl, by show d.val = rest.length; omega, by show rest.length ≤ N.val; omega,
      ⟨fun _ => ?_, fun k lower upper => ?_⟩, fun k hk => ?_⟩
    · rw [hh1v]; unfold pos; split <;> omega
    · simp only [Array.set_val_eq]
      by_cases last : k + 1 = N.val
      · have atOldHead : pos N.val h1.val k = q.head.val := by
          rw [hh1v]; unfold pos; split <;> split <;> omega
        rw [atOldHead, List.getElem?_set_self hhl]
      · have atNext : pos N.val h1.val k = pos N.val q.head.val (k + 1) := by
          rw [hh1v]; unfold pos; split <;> split <;> split <;> omega
        have different : q.head.val ≠ pos N.val q.head.val (k + 1) := by
          unfold pos; split <;> omega
        rw [atNext, List.getElem?_set_ne different, vacant (k + 1) (by simp; omega) (by omega)]
    · simp only [Array.set_val_eq]
      have hk' : k + 1 < (x :: rest).length := by simp; omega
      have hp : pos N.val h1.val k = pos N.val q.head.val (k + 1) := by
        rw [hh1v]; unfold pos; split <;> split <;> split <;> omega
      have hne : q.head.val ≠ pos N.val q.head.val (k + 1) := by
        unfold pos; split <;> omega
      rw [hp, List.getElem?_set_ne hne, hslots (k + 1) hk']
      simp

/-- `front_mut` gives the oldest item where it lies: on a queue that holds
`x :: rest`, putting `y` back through it leaves the queue holding
`y :: rest`; on an empty queue it gives nothing. -/
theorem front_mut_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) :
    ∃ back, queue.Queue.front_mut q = ok (xs.head?, back) ∧
      ∀ x rest y, xs = x :: rest → Holds (back (some y)) (y :: rest) := by
  unfold queue.Queue.front_mut
  cases xs with
  | nil =>
    have hl := h.1
    have hz : q.len = 0#usize := by scalar_tac
    simp only [hz, ↓reduceIte]
    exact ⟨_, rfl, fun _ _ _ heq => by simp at heq⟩
  | cons x rest =>
    obtain ⟨hl, hle, ⟨hhead, vacant⟩, hslots⟩ := h
    simp only [List.length_cons] at hl hle
    have hN : 0 < N.val := by omega
    have hh := hhead hN
    have hnz : ¬ q.len = 0#usize := by
      intro hz
      have : q.len.val = 0 := by rw [hz]; rfl
      omega
    have hng : ¬ q.head ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hhl : q.head.val < q.slots.val.length := by rw [slots_length]; exact hh
    have hidx : Array.index_usize q.slots q.head = ok q.slots.val[q.head.val] := by
      simp [Array.index_usize, List.getElem?_eq_getElem hhl]
    have hp0 : pos N.val q.head.val 0 = q.head.val := by unfold pos; split <;> omega
    have hfirst : q.slots.val[q.head.val] = some x := by
      have := hslots 0 (by simp)
      rw [hp0, List.getElem?_eq_getElem hhl] at this
      simpa using this
    simp only [hnz, hng, ↓reduceIte, Array.index_mut_usize, hidx, bind_tc_ok, bind_ok, hfirst,
      List.head?_cons]
    refine ⟨_, rfl, fun x' rest' y heq => ?_⟩
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨by simpa using hl, by simpa using hle, ⟨fun _ => hh, fun k lower upper => ?_⟩,
      fun k hk => ?_⟩
    · simp only [List.length_cons] at lower
      have hne : q.head.val ≠ pos N.val q.head.val k := by unfold pos; split <;> omega
      simp only [Array.set_val_eq]
      rw [List.getElem?_set_ne hne, vacant k (by simp; omega) upper]
    · simp only [Array.set_val_eq]
      cases k with
      | zero =>
        rw [hp0, List.getElem?_set_self hhl]
        simp
      | succ j =>
        have hne : q.head.val ≠ pos N.val q.head.val (j + 1) := by
          simp only [List.length_cons] at hk
          unfold pos; split <;> omega
        rw [List.getElem?_set_ne hne, hslots (j + 1) hk]
        simp

/-- `discard` leaves the queue `pop` leaves: the item is dropped in its
slot instead of moved out. -/
theorem discard_eq_pop (q : queue.Queue T N) :
    queue.Queue.discard q = (do let r ← queue.Queue.pop q; ok r.2) := by
  unfold queue.Queue.discard queue.Queue.pop
  by_cases h0 : q.len = 0#usize
  · simp [massert, h0]
  · by_cases hg : q.head ≥ N
    · simp [massert, h0, hg]
    · have hlt : q.head < N := by
        have := (UScalar.le_equiv _ _).not.mp hg
        exact (UScalar.lt_equiv _ _).mpr (by omega)
      have hhl : q.head.val < q.slots.val.length := by
        rw [slots_length]; exact (UScalar.lt_equiv _ _).mp hlt
      have hidx : Array.index_usize q.slots q.head = ok q.slots.val[q.head.val] := by
        simp [Array.index_usize, List.getElem?_eq_getElem hhl]
      have hup : Array.update (Std.Array.set q.slots q.head q.slots.val[q.head.val]) q.head none =
          ok (Std.Array.set q.slots q.head none) := by
        have hin : (Std.Array.set q.slots q.head q.slots.val[q.head.val])[q.head]? =
            some q.slots.val[q.head.val] := by
          simp only [Array.getElem?_Usize_eq, Array.set_val_eq]
          rw [List.getElem?_set_self hhl]
        simp only [Array.update, hin]
        congr 1
        rw [Std.Array.eq_iff]
        simp [Array.set_val_eq]
      simp only [massert, h0, hg, hlt, decide_true, decide_false, Bool.or_true,
        ↓reduceIte, bind_ok, Array.index_mut_usize, hidx, bind_tc_ok, core.option.Option.take]
      simp only [uncurry_apply_pair]
      rw [hup]
      simp only [bind_ok, Std.bind_assoc]

/-- `discard` drops the oldest item, as `pop` takes it out; an empty queue
is left as it was. -/
theorem discard_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) :
    ∃ q', queue.Queue.discard q = ok q' ∧ Holds q' xs.tail := by
  obtain ⟨q', hpop, held⟩ := pop_spec q xs h
  exact ⟨q', by rw [discard_eq_pop, hpop, bind_ok], held⟩

/-- `front` shows the item `pop` takes out, for every queue, whatever its
slots hold. -/
theorem front_eq_pop (q : queue.Queue T N) :
    queue.Queue.front q = (do let r ← queue.Queue.pop q; ok r.1) := by
  unfold queue.Queue.front queue.Queue.pop
  by_cases h0 : q.len = 0#usize
  · simp [h0]
  · by_cases hg : q.head ≥ N
    · simp [h0, hg]
    · have hlt : q.head.val < N.val := by
        have := (UScalar.le_equiv _ _).not.mp hg
        omega
      have hhl : q.head.val < q.slots.val.length := by rw [slots_length]; exact hlt
      have hidx : Array.index_usize q.slots q.head = ok q.slots.val[q.head.val] := by
        simp [Array.index_usize, List.getElem?_eq_getElem hhl]
      have hlen : 0 < q.len.val := by
        rcases Nat.eq_zero_or_pos q.len.val with z | p
        · exact absurd (by scalar_tac : q.len = 0#usize) h0
        · exact p
      obtain ⟨i, hi, -⟩ :=
        ok_of_spec (Usize.add_spec (x := q.head) (y := 1#usize) (by scalar_tac))
      obtain ⟨d, hd, -⟩ :=
        ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
      simp only [h0, hg, ↓reduceIte, Array.index_mut_usize, hidx, bind_tc_ok, bind_ok,
        core.option.Option.take, hi, hd]
      by_cases hw : i ≥ N <;> cases q.slots.val[q.head.val] <;> simp [hw]

/-- `pop` never fails, whatever the queue's slots hold. -/
theorem pop_total (q : queue.Queue T N) : ∃ o q', queue.Queue.pop q = ok (o, q') := by
  unfold queue.Queue.pop
  by_cases h0 : q.len = 0#usize
  · exact ⟨none, q, by simp [h0]⟩
  · by_cases hg : q.head ≥ N
    · exact ⟨none, q, by simp [h0, hg]⟩
    · have hlt : q.head.val < N.val := by
        have := (UScalar.le_equiv _ _).not.mp hg
        omega
      have hhl : q.head.val < q.slots.val.length := by rw [slots_length]; exact hlt
      have hidx : Array.index_usize q.slots q.head = ok q.slots.val[q.head.val] := by
        simp [Array.index_usize, List.getElem?_eq_getElem hhl]
      have hlen : 0 < q.len.val := by
        rcases Nat.eq_zero_or_pos q.len.val with z | p
        · exact absurd (by scalar_tac : q.len = 0#usize) h0
        · exact p
      obtain ⟨i, hi, -⟩ :=
        ok_of_spec (Usize.add_spec (x := q.head) (y := 1#usize) (by scalar_tac))
      obtain ⟨d, hd, -⟩ :=
        ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
      simp only [h0, hg, ↓reduceIte, Array.index_mut_usize, hidx, bind_tc_ok, bind_ok,
        core.option.Option.take, hi, hd]
      by_cases hw : i ≥ N <;> simp [hw]

/-- Reading the oldest item where it sits and then dropping it is taking it
out: `front` shows the item `pop` gives, and `discard` leaves the queue
`pop` leaves. For every queue, whatever its slots hold. -/
theorem front_discard_eq_pop (q : queue.Queue T N) :
    ∃ o q', queue.Queue.pop q = ok (o, q') ∧ queue.Queue.front q = ok o ∧
      queue.Queue.discard q = ok q' := by
  obtain ⟨o, q', hpop⟩ := pop_total q
  exact ⟨o, q', hpop, by rw [front_eq_pop, hpop, bind_ok], by rw [discard_eq_pop, hpop, bind_ok]⟩

/-- The queue as a source is in place: from every state, `front` then
`discard` is `next`. -/
theorem source_front_discard_eq_next (q : queue.Queue T N) :
    ∃ o q', (queue.Queue.Insts.Fictionet_coreSource T N).front q = ok o ∧
      (queue.Queue.Insts.Fictionet_coreSource T N).discard q = ok q' ∧
      (queue.Queue.Insts.Fictionet_coreSource T N).next q = ok (o, q') := by
  obtain ⟨o, q', hpop, hfront, hdiscard⟩ := front_discard_eq_pop q
  exact ⟨o, q', hfront, hdiscard, hpop⟩

/-- The same on a queue that holds `xs`: `front` shows the oldest item,
`discard` leaves the rest, and they are the item and the queue `pop` gives. -/
theorem front_discard_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) :
    ∃ q', queue.Queue.front q = ok xs.head? ∧ queue.Queue.discard q = ok q' ∧
      queue.Queue.pop q = ok (xs.head?, q') ∧ Holds q' xs.tail := by
  obtain ⟨q', hpop, held⟩ := pop_spec q xs h
  exact ⟨q', by rw [front_eq_pop, hpop, bind_ok], by rw [discard_eq_pop, hpop, bind_ok], hpop,
    held⟩

/-- The queue as a source: on a queue that holds `xs`, `front` then
`discard` gives the item and leaves the queue that `next` does. -/
theorem source_front_discard_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) :
    ∃ q', (queue.Queue.Insts.Fictionet_coreSource T N).front q = ok xs.head? ∧
      (queue.Queue.Insts.Fictionet_coreSource T N).discard q = ok q' ∧
      (queue.Queue.Insts.Fictionet_coreSource T N).next q = ok (xs.head?, q') ∧
      Holds q' xs.tail :=
  front_discard_spec q xs h

/-- `commit` counts the slot after the newest as an item, when there is
room; on a full queue it does nothing. -/
theorem commit_spec (q : queue.Queue T N) :
    (q.len.val < N.val → ∃ n : Usize, n.val = q.len.val + 1 ∧
      queue.Queue.commit q = ok { q with len := n }) ∧
    (¬ q.len.val < N.val → queue.Queue.commit q = ok q) := by
  unfold queue.Queue.commit
  constructor
  · intro room
    have hlt : q.len < N := (UScalar.lt_equiv _ _).mpr room
    obtain ⟨n, hn, hnv⟩ :=
      ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
    exact ⟨n, hnv, by simp [hlt, hn]⟩
  · intro full
    have hnl : ¬ q.len < N := fun h => full ((UScalar.lt_equiv _ _).mp h)
    simp [hnl]

/-- Writing a value through an optional write is setting it. -/
theorem set_opt_some {α : Type} (l : List α) (i : Nat) (v : α) :
    l.set_opt i (some v) = l.set i v := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ j => simp [ih]

/-- `back`, then writing `Some(item)` into the slot it gives, then `commit`,
is `push`. With room, `back` gives the empty slot after the newest, and the
queue that results is the very queue `push` leaves. On a full queue `back`
gives no slot and `push` refuses the item. -/
theorem back_commit_spec (q : queue.Queue T N) (xs : List T) (h : Holds q xs) (item : T) :
    ∃ o back, queue.Queue.back q = ok (o, back) ∧
      ((xs.length < N.val ∧ o = some none ∧ ∃ q', queue.Queue.push q item = ok (.Ok (), q') ∧
          queue.Queue.commit (back (some (some item))) = ok q') ∨
       (N.val ≤ xs.length ∧ o = none ∧ queue.Queue.push q item = ok (.Err item, q))) := by
  obtain ⟨hl, hle, ⟨hhead, vacant⟩, hslots⟩ := h
  by_cases hfull : N.val ≤ xs.length
  · have hge : q.len ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    refine ⟨none, fun _ => q, ?_, Or.inr ⟨hfull, rfl, ?_⟩⟩
    · unfold queue.Queue.back
      simp only [hge, ↓reduceIte]
    · unfold queue.Queue.push
      simp only [hge, ↓reduceIte]
  · have hlt : xs.length < N.val := by omega
    have hng : ¬ q.len ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hN : 0 < N.val := by omega
    have hh := hhead hN
    obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := q.head) (by omega))
    -- The slot after the newest, which `back` and `push` both find.
    have hat : ∃ slot : Usize, (if q.len < room then q.head + q.len else q.len - room) = ok slot ∧
        slot.val = pos N.val q.head.val xs.length := by
      by_cases hr : q.len < room
      · have hrv : q.len.val < room.val := (UScalar.lt_equiv _ _).mp hr
        obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := q.head) (y := q.len) (by scalar_tac))
        refine ⟨s, by simp [hr, hs], ?_⟩
        rw [hsv]; unfold pos; split <;> omega
      · have hrv : ¬ q.len.val < room.val := fun h' => hr ((UScalar.lt_equiv _ _).mpr h')
        obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := room) (by omega))
        refine ⟨s, by simp [hr, hs], ?_⟩
        rw [hsv.1]; unfold pos; split <;> omega
    obtain ⟨slot, hat, hatv⟩ := hat
    have hatN : slot.val < N.val := by rw [hatv, pos]; split <;> omega
    have hatN' : slot < N := (UScalar.lt_equiv _ _).mpr hatN
    have hatl : slot.val < q.slots.val.length := by rw [slots_length]; exact hatN
    have hempty : q.slots.val[slot.val]? = some none := by
      rw [hatv]
      exact vacant _ (Nat.le_refl _) (by omega)
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
    have hidx : Array.index_usize q.slots slot = ok q.slots.val[slot.val] := by
      simp [Array.index_usize, List.getElem?_eq_getElem hatl]
    have hupd0 : ∀ a : Array (Option T) N, slot.val < a.val.length →
        Array.update a slot (some item) = ok (a.set slot (some item)) := by
      intro a ha
      simp [Array.update, List.getElem?_eq_getElem ha]
      rfl
    have hupd : Array.update (q.slots.set slot q.slots.val[slot.val]) slot (some item) =
        ok (q.slots.set slot (some item)) := by
      rw [hupd0 _ (by simpa using hatl)]
      congr 1
      simp only [Array.eq_iff, Array.set_val_eq, List.set_set]
    have hpush : queue.Queue.push q item =
        ok (.Ok (), { q with slots := q.slots.set slot (some item), len := i }) := by
      unfold queue.Queue.push
      simp only [hng, ↓reduceIte, hroom, bind_ok, hat, massert, hatN', Array.index_mut_usize,
        hidx, bind_tc_ok]
      simp [hupd, hi]
    have hset : Array.from_slice q.slots ((Array.to_slice q.slots).set_opt slot (some (some item))) =
        q.slots.set slot (some item) := by
      simp only [Array.eq_iff, Array.set_val_eq]
      rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, Array.to_slice])]
      simpa [Slice.set_opt_val_eq, Array.to_slice] using
        set_opt_some q.slots.val slot.val (some item)
    refine ⟨some none,
      fun o => { q with slots := Array.from_slice q.slots ((Array.to_slice q.slots).set_opt slot o) },
      ?_, Or.inl ⟨hlt, rfl, _, hpush, ?_⟩⟩
    · unfold queue.Queue.back
      simp only [hng, ↓reduceIte, hroom, bind_ok, hat]
      simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, hempty]
    · have hroomlen : q.len.val < N.val := by omega
      obtain ⟨n, hnv, hcommit⟩ := (commit_spec { q with slots := q.slots.set slot (some item) }).1
        hroomlen
      dsimp only
      rw [hset, hcommit]
      have hn : n = i := by scalar_tac
      rw [hn]

/-- A queue holds one list. -/
theorem holds_unique (q : queue.Queue T N) (xs ys : List T) (hx : Holds q xs) (hy : Holds q ys) :
    xs = ys := by
  have hl : xs.length = ys.length := by rw [← hx.1, ← hy.1]
  apply List.ext_getElem hl
  intro k h1 h2
  have := (hx.2.2.2 k h1).symm.trans (hy.2.2.2 k h2)
  simpa using this

theorem move_to_back_loop_spec (inst : core.cmp.PartialEq T T) (target : T)
    (p : T → Bool) (pure : ∀ item, inst.eq item target = ok (p item)) :
    ∀ rest kept selected (q : queue.Queue T N) (remaining : Usize),
      Holds q (rest ++ kept) → remaining.val = rest.length →
      ∃ q' result,
        queue.Queue.move_to_back_loop inst q target selected remaining = ok (q', result) ∧
        Holds q' (consume p rest kept selected).1 ∧
        result = (consume p rest kept selected).2 := by
  intro rest
  induction rest with
  | nil =>
    intro kept selected q remaining holds value
    have zero : remaining = 0#usize := by scalar_tac
    subst remaining
    refine ⟨q, selected, ?_, ?_, rfl⟩
    · unfold queue.Queue.move_to_back_loop
      rw [loop]
      simp only [queue.Queue.move_to_back_loop.body, show ¬(0#usize > 0#usize) by decide,
        ↓reduceIte, bind_ok]
    · simpa [consume] using holds
  | cons item rest ih =>
    intro kept selected q remaining holds value
    have positive : remaining > 0#usize := by scalar_tac
    obtain ⟨q1, pop, q1holds⟩ := pop_spec q (item :: rest ++ kept) holds
    change q.pop = ok (some item, q1) at pop
    change Holds q1 (rest ++ kept) at q1holds
    obtain ⟨remaining1, sub, subValue⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
    have remainingValue : remaining1.val = rest.length := by
      have one : (1#usize).val = 1 := rfl
      rw [one] at subValue
      simp at value
      omega
    unfold queue.Queue.move_to_back_loop
    rw [loop]
    simp only [queue.Queue.move_to_back_loop.body, positive, ↓reduceIte,
      pop, bind_ok, uncurry_apply_pair, pure item]
    cases hit : p item with
    | true =>
      simp only [↓reduceIte]
      cases selected with
      | none =>
        simp only [show core.option.Option.is_none (none : Option T) = true by rfl,
          ↓reduceIte, bind_ok, sub]
        simp only [bind_ok, uncurry_apply_pair]
        obtain ⟨q', result, run, held, chosen⟩ :=
          ih kept (some item) q1 remaining1 q1holds remainingValue
        refine ⟨q', result, ?_, ?_, ?_⟩
        · change queue.Queue.move_to_back_loop inst q1 target (some item) remaining1 = ok (q', result)
          exact run
        · simpa [consume, hit] using held
        · simpa [consume, hit] using chosen
      | some previous =>
        simp only [show core.option.Option.is_none (some previous) = false by rfl,
          Bool.false_eq_true, ↓reduceIte, bind_ok, sub]
        simp only [bind_ok, uncurry_apply_pair]
        obtain ⟨q', result, run, held, chosen⟩ :=
          ih kept (some previous) q1 remaining1 q1holds remainingValue
        refine ⟨q', result, ?_, ?_, ?_⟩
        · change queue.Queue.move_to_back_loop inst q1 target (some previous) remaining1 = ok (q', result)
          exact run
        · simpa [consume, hit] using held
        · simpa [consume, hit] using chosen
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have room : (rest ++ kept).length < N.val := by
        have bound := holds.2.1
        simp only [List.length_cons, List.length_append] at bound
        simp only [List.length_append]
        omega
      obtain ⟨result, q2, push, pushed⟩ := push_spec q1 (rest ++ kept) q1holds item
      rcases pushed with success | full
      · obtain ⟨_, equals, q2holds⟩ := success
        simp only [push, bind_ok, sub]
        simp only [bind_ok, uncurry_apply_pair]
        have arranged : rest ++ (kept ++ [item]) = (rest ++ kept) ++ [item] := by simp
        rw [← arranged] at q2holds
        obtain ⟨q', result, run, held, chosen⟩ :=
          ih (kept ++ [item]) selected q2 remaining1 q2holds remainingValue
        refine ⟨q', result, ?_, ?_, ?_⟩
        · change queue.Queue.move_to_back_loop inst q2 target selected remaining1 = ok (q', result)
          exact run
        · simpa [consume, hit] using held
        · simpa [consume, hit] using chosen
      · omega

/-- Move the first matching item after every nonmatching item. No new
queue entry is allocated, including when the queue is full. -/
theorem move_to_back_spec (inst : core.cmp.PartialEq T T) (target : T)
    (p : T → Bool) (pure : ∀ item, inst.eq item target = ok (p item))
    (q : queue.Queue T N) (xs : List T) (held : Holds q xs) :
    ∃ next, queue.Queue.move_to_back inst q target = ok next ∧
      Holds next (xs.filter (fun item => !p item) ++ (xs.find? p).toList) := by
  obtain ⟨remaining, length_call, length_value⟩ := len_spec q xs held
  obtain ⟨q1, selected, loop_call, loop_held, loop_selected⟩ :=
    move_to_back_loop_spec inst target p pure xs [] none q remaining
      (by simpa only [List.append_nil] using held) length_value
  have semantics := consume_spec p xs [] none
  have q1held : Holds q1 (xs.filter (fun item => !p item)) := by
    simpa only [semantics.1, List.nil_append] using loop_held
  have chosen : selected = xs.find? p := by simpa only [semantics.2, first] using loop_selected
  unfold queue.Queue.move_to_back
  rw [length_call, bind_ok, loop_call, bind_ok]
  simp only [uncurry_apply_pair, chosen]
  cases found : xs.find? p with
  | none =>
    exact ⟨q1, rfl, by simpa only [found, Option.toList_none, List.append_nil] using q1held⟩
  | some item =>
    have member : item ∈ xs := List.mem_of_find?_eq_some found
    have hit : p item = true := List.find?_some found
    have shorter : (xs.filter (fun value => !p value)).length < xs.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨item, member, by simp only [hit, Bool.not_true, Bool.false_eq_true, not_false_eq_true]⟩
    have room : (xs.filter (fun value => !p value)).length < N.val :=
      Nat.lt_of_lt_of_le shorter held.2.1
    obtain ⟨result, next, push, outcome⟩ := push_spec q1 _ q1held item
    rcases outcome with good | full
    · obtain ⟨_, _, nextHeld⟩ := good
      exact ⟨next, by simp only [push, bind_ok, uncurry_apply_pair],
        by simpa only [found, Option.toList_some] using nextHeld⟩
    · omega

#print axioms move_to_back_spec
#print axioms push_spec
#print axioms pop_spec
#print axioms front_mut_spec
#print axioms discard_spec
#print axioms front_eq_pop
#print axioms pop_total
#print axioms front_discard_eq_pop
#print axioms source_front_discard_eq_next
#print axioms front_discard_spec
#print axioms source_front_discard_spec
#print axioms commit_spec
#print axioms back_commit_spec
#print axioms get_spec

end QueueProofs
