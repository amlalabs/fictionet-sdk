import FictionetEngines

/-! The shared loops of `engines/src/shape.rs`, proved once for every engine.

`drive` is every engine's `step`. `each`, `offer` and `earliest` are the loops
over a table's rows. `sweep` is the loop that finds the next output. Each
theorem here is about the Aeneas translation of the real function and holds
for any engine that keeps the stated law. -/

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_engines

namespace ShapeProofs

/-! ## What a machine means for one kind of input -/

section Meaning

variable {M T : Type}

/-- A machine takes items one at a time while it has room. Gives the machine
and the items it left. -/
def feed (room : M → Bool) (take : M → T → M) : M → List T → M × List T
  | s, [] => (s, [])
  | s, x :: l => if room s then feed room take (take s x) l else (s, x :: l)

theorem feed_no_room (room : M → Bool) (take : M → T → M) (s : M) (l : List T)
    (h : room s = false) : feed room take s l = (s, l) := by
  cases l <;> simp [feed, h]

theorem feed_left_le (room : M → Bool) (take : M → T → M) (s : M) (l : List T) :
    (feed room take s l).2.length ≤ l.length := by
  induction l generalizing s with
  | nil => simp [feed]
  | cons x l ih =>
    by_cases h : room s = true
    · simp only [feed, h, ↓reduceIte, List.length_cons]
      have := ih (take s x)
      omega
    · simp [feed, h]

/-- A machine that always has room takes every item. -/
theorem feed_always (take : M → T → M) (s : M) (l : List T) :
    feed (fun _ => true) take s l = (l.foldl take s, []) := by
  induction l generalizing s with
  | nil => simp [feed]
  | cons x l ih => simp [feed, ih]

/-- Items cut into two batches: the second batch goes to the machine the
first batch left, unless the machine stopped inside the first batch. -/
theorem feed_cut (room : M → Bool) (take : M → T → M) (s : M) (a b : List T) :
    feed room take s (a ++ b) =
      if (feed room take s a).2 = [] then feed room take (feed room take s a).1 b
      else ((feed room take s a).1, (feed room take s a).2 ++ b) := by
  induction a generalizing s with
  | nil => simp [feed]
  | cons x a ih =>
    by_cases hf : room s = true
    · simp only [List.cons_append, feed, hf, ↓reduceIte]
      exact ih (take s x)
    · simp [feed, hf]

/-- Feeding batches in order: each batch goes to the machine the batch
before it left, until the machine stops inside a batch. -/
def feedBatches (room : M → Bool) (take : M → T → M) : M → List (List T) → M × List T
  | s, [] => (s, [])
  | s, a :: rest =>
    if (feed room take s a).2 = [] then feedBatches room take (feed room take s a).1 rest
    else ((feed room take s a).1, (feed room take s a).2 ++ rest.flatten)

/-- However the items are cut into batches, feeding the batches in order
gives what feeding all the items at once gives. -/
theorem feed_any_batches (room : M → Bool) (take : M → T → M) (s : M)
    (batches : List (List T)) :
    feedBatches room take s batches = feed room take s batches.flatten := by
  induction batches generalizing s with
  | nil => simp [feedBatches, feed]
  | cons a rest ih =>
    simp only [feedBatches, List.flatten_cons]
    rw [feed_cut]
    split
    · exact ih _
    · rfl

end Meaning

/-! ## The laws the two sides keep -/

/-- What an engine proves about its `step`: seen through `view`, its four
functions are `tick`, `wake`, `room` and `take`. They never fail on a good
state and keep it good. `view` may be the identity, or it may map the engine
to the state of its specification; then `take` is the specification's
answer to one input. The unapplied predicate identifies input retained
without taking its state transition, rather than an output obligation. -/
structure Lawful {M V T : Type} (TI : shape.Takes M T) (good : M → Prop) (view : M → V)
    (tick : V → fictionet_core.Time → Bool × V) (wake : V → Option fictionet_core.Time)
    (room : V → Bool) (take : V → fictionet_core.Time → T → V)
    (unapplied : M → T → Prop) : Prop where
  tick_eq : ∀ s now, good s → ∃ s1,
    TI.TimedInst.tick s now = ok ((tick (view s) now).1, s1) ∧
      view s1 = (tick (view s) now).2 ∧ good s1
  wake_eq : ∀ s, good s → TI.TimedInst.wake s = ok (wake (view s))
  room_eq : ∀ s, good s → TI.room s = ok (room (view s))
  take_eq : ∀ s now x, good s → room (view s) = true → ∃ s1,
    TI.take s now x = ok s1 ∧ view s1 = take (view s) now x ∧ good s1
  take_applied : ∀ s now x s1, good s → room (view s) = true →
    TI.take s now x = ok s1 → ¬ unapplied s1 x

/-- An input holds items in order: `next` gives the first. -/
structure Fifo {I T : Type} (src : fictionet_core.Source I T) (held : I → List T)
    (valid : I → Prop) : Prop where
  next_eq : ∀ i, valid i → match held i with
    | [] => ∃ i1, src.next i = ok (none, i1) ∧ valid i1 ∧ held i1 = []
    | x :: tail => ∃ i1, src.next i = ok (some x, i1) ∧ valid i1 ∧ held i1 = tail

/-! ## The driver -/

section Driver

variable {M V T I : Type} (TI : shape.Takes M T) (src : fictionet_core.Source I T)
variable (good : M → Prop) (view : M → V) (tick : V → fictionet_core.Time → Bool × V)
variable (wake : V → Option fictionet_core.Time) (room : V → Bool)
variable (take : V → fictionet_core.Time → T → V)
variable (held : I → List T) (valid : I → Prop)

theorem drive_loop_stop (now : fictionet_core.Time) (s : M) (i : I) (did : Bool) :
    shape.drive_loop TI src s now i did false = ok (s, i, did) := by
  unfold shape.drive_loop
  rw [loop]
  simp [shape.drive_loop.body]

theorem drive_loop_turn (now : fictionet_core.Time) (s : M) (i : I) (did : Bool)
    (x : M × I × Bool × Bool)
    (h : shape.drive_loop.body TI src now s i did true = ok (cont x)) :
    shape.drive_loop TI src s now i did true =
      shape.drive_loop TI src x.1 now x.2.1 x.2.2.1 x.2.2.2 := by
  unfold shape.drive_loop
  conv_lhs => rw [loop]
  simp [h]

theorem drive_loop_refines
    (room_eq : ∀ s, good s → TI.room s = ok (room (view s)))
    (take_eq : ∀ s now x, good s → room (view s) = true → ∃ s1,
      TI.take s now x = ok s1 ∧ view s1 = take (view s) now x ∧ good s1)
    (hI : Fifo src held valid) (now : fictionet_core.Time) (l : List T)
    (s : M) (i : I) (did going : Bool) (hs : good s) (hi : valid i)
    (hg : going = room (view s)) (hl : held i = l) :
    ∃ s1 i1, valid i1 ∧
      shape.drive_loop TI src s now i did going =
        ok (s1, i1,
          did || decide ((feed room (take · now) (view s) l).2.length < l.length)) ∧
      view s1 = (feed room (take · now) (view s) l).1 ∧
      held i1 = (feed room (take · now) (view s) l).2 ∧ good s1 := by
  induction l generalizing s i did going with
  | nil =>
    cases going with
    | false =>
      exact ⟨s, i, hi, by simp [drive_loop_stop, feed], by simp [feed], by simp [feed, hl], hs⟩
    | true =>
      have hn := hI.next_eq i hi
      rw [hl] at hn
      obtain ⟨i3, hn, hv3, hh3⟩ := hn
      refine ⟨s, i3, hv3, ?_, by simp [feed], by simp [feed, hh3], hs⟩
      rw [drive_loop_turn TI src now s i did (s, i3, did, false)
        (by simp [shape.drive_loop.body, hn])]
      simp [drive_loop_stop, feed]
  | cons x rest ih =>
    cases going with
    | false =>
      have hr : room (view s) = false := hg.symm
      refine ⟨s, i, hi, ?_, ?_, ?_, hs⟩
      · rw [drive_loop_stop, feed_no_room _ _ _ _ hr]
        simp
      · rw [feed_no_room _ _ _ _ hr]
      · rw [feed_no_room _ _ _ _ hr, hl]
    | true =>
      have hr : room (view s) = true := hg.symm
      have hn := hI.next_eq i hi
      rw [hl] at hn
      obtain ⟨i3, hn, hv3, hh3⟩ := hn
      obtain ⟨s2, htake, hview, hgood⟩ := take_eq s now x hs hr
      have hroom := room_eq s2 hgood
      obtain ⟨s1, i1, hv1, hloop, hs1, hh1, hg1⟩ :=
        ih s2 i3 true (room (view s2)) hgood hv3 rfl hh3
      rw [hview] at hs1 hh1 hloop hroom
      refine ⟨s1, i1, hv1, ?_, by simpa [feed, hr] using hs1, by simpa [feed, hr] using hh1, hg1⟩
      rw [drive_loop_turn TI src now s i did (s2, i3, true, room (take (view s) now x))
        (by simp [shape.drive_loop.body, hn, htake, hroom])]
      have hle := feed_left_le room (take · now) (take (view s) now x) rest
      have hlt : (feed room (take · now) (take (view s) now x) rest).2.length <
          rest.length + 1 := by
        omega
      simp [hloop, feed, hr, hlt]

/-- What a step leaves, written with the machine's meaning: time passes,
then the machine takes items one at a time while it has room. -/
def stepped (now : fictionet_core.Time) (v : V) (items : List T) : V × List T :=
  feed room (take · now) (tick v now).2 items

/-- The time a step answers with: now if it did anything, else its timer. -/
def answered (now : fictionet_core.Time) (v : V) (items : List T) : Option fictionet_core.Time :=
  if (tick v now).1 = true ∨ (stepped tick room take now v items).2.length < items.length
  then some now else wake (stepped tick room take now v items).1

/-- Time passes once, then inputs are fed while room remains. A source
that is not queried needs no FIFO law and is unchanged. -/
theorem drive_refines
    (room_eq : ∀ s, good s → TI.room s = ok (room (view s)))
    (take_eq : ∀ s now x, good s → room (view s) = true → ∃ s1,
      TI.take s now x = ok s1 ∧ view s1 = take (view s) now x ∧ good s1)
    (wake_eq : ∀ s, good s → TI.TimedInst.wake s = ok (wake (view s)))
    (now : fictionet_core.Time) (s s0 : M) (i : I)
    (htick : TI.TimedInst.tick s now = ok ((tick (view s) now).1, s0))
    (hview : view s0 = (tick (view s) now).2) (hgood : good s0)
    (hI : room (view s0) = true → Fifo src held valid) (hi : valid i) :
    ∃ s1 i1, valid i1 ∧
      shape.drive TI src s now i =
        ok (answered tick wake room take now (view s) (held i), s1, i1) ∧
      view s1 = (stepped tick room take now (view s) (held i)).1 ∧
      held i1 = (stepped tick room take now (view s) (held i)).2 ∧ good s1 ∧
      (room (view s0) = false → i1 = i) := by
  have hroom := room_eq s0 hgood
  have hrun : ∃ s1 i1, valid i1 ∧
      shape.drive_loop TI src s0 now i (tick (view s) now).1 (room (view s0)) =
        ok (s1, i1, (tick (view s) now).1 ||
          decide ((feed room (take · now) (view s0) (held i)).2.length < (held i).length)) ∧
      view s1 = (feed room (take · now) (view s0) (held i)).1 ∧
      held i1 = (feed room (take · now) (view s0) (held i)).2 ∧ good s1 ∧
      (room (view s0) = false → i1 = i) := by
    by_cases h : room (view s0) = true
    · obtain ⟨s1, i1, hv, hloop, hs, hh, hg⟩ :=
        drive_loop_refines TI src good view room take held valid room_eq take_eq (hI h)
          now (held i) s0 i (tick (view s) now).1 (room (view s0)) hgood hi rfl rfl
      exact ⟨s1, i1, hv, hloop, hs, hh, hg, by simp [h]⟩
    · have hr : room (view s0) = false := Bool.eq_false_of_not_eq_true h
      have hf := feed_no_room room (take · now) (view s0) (held i) hr
      refine ⟨s0, i, hi, ?_, ?_, ?_, hgood, ?_⟩ <;>
        simp [hr, hf, drive_loop_stop]
  obtain ⟨s1, i1, hv1, hloop, hs1, hh1, hg1, hiEq⟩ := hrun
  rw [hview] at hloop hs1 hh1 hroom
  refine ⟨s1, i1, hv1, ?_, hs1, hh1, hg1, hiEq⟩
  have hwake := wake_eq s1 hg1
  rw [hs1] at hwake
  unfold shape.drive
  simp only [stepped, answered]
  generalize (tick (view s) now).1 = d at htick hloop ⊢
  simp only [htick, bind_ok]
  cases d
  · by_cases hl : (feed room (take · now) (tick (view s) now).2 (held i)).2.length <
        (held i).length
    · simp [hroom, hloop, hl]
    · simp [hroom, hloop, hl, hwake]
  · simp [hroom, hloop]

/-- After time has passed once, items given in any batches leave what one
step with all the items leaves. -/
theorem stepped_any_batches (now : fictionet_core.Time) (v : V) (batches : List (List T)) :
    feedBatches room (take · now) (tick v now).2 batches =
      stepped tick room take now v batches.flatten := by
  simp [stepped, feed_any_batches]

end Driver

/-! ## The loops over a table's rows -/

section Rows

variable {R S : Type}

/-- One signal given to every row: the rows after, and how many it changed. -/
def eachRows (on : R → R × Bool) (l : List R) : List R × Nat :=
  (l.map fun r => (on r).1, l.countP fun r => (on r).2)

/-- One signal offered to the rows in order until one is changed by it. -/
def offerRows (on : R → R × Bool) : List R → List R × Bool
  | [] => ([], false)
  | r :: l =>
    if (on r).2 then ((on r).1 :: l, true)
    else ((on r).1 :: (offerRows on l).1, (offerRows on l).2)

theorem offerRows_length (on : R → R × Bool) (l : List R) :
    (offerRows on l).1.length = l.length := by
  induction l with
  | nil => simp [offerRows]
  | cons r l ih =>
    by_cases h : (on r).2 = true <;> simp [offerRows, h, ih]

variable (RI : shape.Row R S) (CR : core.marker.Copy R) (sig : S) (on : R → R × Bool)

theorem sat_succ (x : Usize) (h : x.val < Usize.max) :
    (core.num.Usize.saturating_add x 1#usize).val = x.val + 1 := by
  have hmax : UScalar.max .Usize = Usize.max := UScalar.max_USize_eq
  have hmin : min (UScalar.max UScalarTy.Usize) (x.val + 1) = x.val + 1 := by
    rw [hmax]
    omega
  have hlt : x.val + 1 < 2 ^ System.Platform.numBits := by
    have : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max, Usize.numBits]
    omega
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val]
  simp [hmin, Nat.mod_eq_of_lt hlt]

theorem set_opt_some (l : List R) (i : Nat) (x : R) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons y l ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt, ih]

theorem set_parts (l : List R) (i : Nat) (hi : i < l.length) (x : R) :
    l.set i x = l.take i ++ x :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp [ih i hi]

theorem set_take (l : List R) (i : Nat) (hi : i < l.length) (x : R) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp [ih i hi]

theorem set_drop (l : List R) (i : Nat) (x : R) :
    (l.set i x).drop (i + 1) = l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp
  | cons y l ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih i]

theorem drop_cons (l : List R) (i : Nat) (hi : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  simp

theorem set_split (f : R → R) (l : List R) (i : Nat) (hi : i < l.length) :
    (l.set i (f l[i])).take (i + 1) ++ ((l.set i (f l[i])).drop (i + 1)).map f =
      l.take i ++ (l.drop i).map f := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simpa using ih i hi

theorem count_split (p : R → Bool) (l : List R) (i : Nat) (hi : i < l.length) (x : R) :
    (l.drop i).countP p = (if p l[i] then 1 else 0) + ((l.set i x).drop (i + 1)).countP p := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y l ih =>
    cases i with
    | zero => simp [List.countP_cons]; omega
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simpa using ih i hi

/-- One row takes the signal in place. -/
theorem turn_eq (hon : ∀ r, RI.on r sig = ok (on r)) (rows : Slice R) (i : Usize)
    (hi : i.val < rows.val.length) :
    ∃ rows1, shape.turn RI CR rows i sig = ok ((on (rows.val[i.val]'hi)).2, rows1) ∧
      rows1.val = rows.val.set i.val (on (rows.val[i.val]'hi)).1 := by
  refine ⟨rows.set_opt i (some (on (rows.val[i.val]'hi)).1), ?_, by simp [set_opt_some]⟩
  simp [shape.turn, core.slice.Slice.get_mut, List.getElem?_eq_getElem hi, hon]
  rfl

theorem each_loop_stop (rows : Slice R) (changed i : Usize) (h : ¬ i.val < rows.val.length) :
    shape.each_loop RI CR rows sig changed i = ok (changed, rows) := by
  unfold shape.each_loop
  rw [loop]
  have : ¬ i < Slice.len rows := by scalar_tac
  simp [shape.each_loop.body, this]

theorem each_loop_turn (rows : Slice R) (changed i : Usize)
    (x : Slice R × Usize × Usize)
    (h : shape.each_loop.body RI CR sig rows changed i = ok (cont x)) :
    shape.each_loop RI CR rows sig changed i = shape.each_loop RI CR x.1 sig x.2.1 x.2.2 := by
  unfold shape.each_loop
  conv_lhs => rw [loop]
  simp [h]

theorem each_loop_spec (hon : ∀ r, RI.on r sig = ok (on r)) (k : Nat) (rows : Slice R)
    (changed i : Usize) (hk : rows.val.length - i.val = k) (hi : i.val ≤ rows.val.length)
    (hc : changed.val ≤ i.val) :
    ∃ n rows1, shape.each_loop RI CR rows sig changed i = ok (n, rows1) ∧
      rows1.val = rows.val.take i.val ++ (eachRows on (rows.val.drop i.val)).1 ∧
      n.val = changed.val + (eachRows on (rows.val.drop i.val)).2 := by
  induction k generalizing rows changed i with
  | zero =>
    have hlen : ¬ i.val < rows.val.length := by omega
    have hdrop : rows.val.drop i.val = [] := by simp; omega
    refine ⟨changed, rows, each_loop_stop RI CR sig rows changed i hlen, ?_, ?_⟩
    · simp [hdrop, eachRows]
      omega
    · simp [hdrop, eachRows]
  | succ k ih =>
    have hlt : i.val < rows.val.length := by omega
    obtain ⟨rows1, hturn, hval⟩ := turn_eq RI CR sig on hon rows i hlt
    have hmax : rows.val.length ≤ Usize.max := by scalar_tac
    have hi2 := sat_succ i (by omega)
    have hc2 := sat_succ changed (by omega)
    have hlen1 : rows1.val.length = rows.val.length := by simp [hval]
    have hlti : i < Slice.len rows := by scalar_tac
    by_cases hb : (on (rows.val[i.val]'hlt)).2 = true
    · obtain ⟨n, rows2, hloop, hrows, hn⟩ :=
        ih rows1 (core.num.Usize.saturating_add changed 1#usize)
          (core.num.Usize.saturating_add i 1#usize) (by omega) (by omega) (by omega)
      refine ⟨n, rows2, ?_, ?_, ?_⟩
      · rw [each_loop_turn RI CR sig rows changed i
          (rows1, core.num.Usize.saturating_add changed 1#usize,
            core.num.Usize.saturating_add i 1#usize)
          (by simp [shape.each_loop.body, hlti, hturn, hb, lift])]
        exact hloop
      · rw [hrows, hi2, hval]
        simp only [eachRows]
        exact set_split (fun r => (on r).1) rows.val i.val hlt
      · rw [hn, hc2, hi2, hval]
        simp only [eachRows]
        rw [count_split (fun r => (on r).2) rows.val i.val hlt (on (rows.val[i.val]'hlt)).1]
        simp [hb]
        omega
    · obtain ⟨n, rows2, hloop, hrows, hn⟩ :=
        ih rows1 changed (core.num.Usize.saturating_add i 1#usize) (by omega) (by omega)
          (by omega)
      refine ⟨n, rows2, ?_, ?_, ?_⟩
      · rw [each_loop_turn RI CR sig rows changed i
          (rows1, changed, core.num.Usize.saturating_add i 1#usize)
          (by simp [shape.each_loop.body, hlti, hturn, hb, lift])]
        exact hloop
      · rw [hrows, hi2, hval]
        simp only [eachRows]
        exact set_split (fun r => (on r).1) rows.val i.val hlt
      · rw [hn, hi2, hval]
        simp only [eachRows]
        rw [count_split (fun r => (on r).2) rows.val i.val hlt (on (rows.val[i.val]'hlt)).1]
        simp [hb]

/-- `each` gives the signal to every row and counts the rows it changed. -/
theorem each_spec (CS : core.marker.Copy S) (hon : ∀ r, RI.on r sig = ok (on r))
    (rows : Slice R) :
    ∃ n rows1, shape.each CS RI CR rows sig = ok (n, rows1) ∧
      rows1.val = (eachRows on rows.val).1 ∧ n.val = (eachRows on rows.val).2 := by
  have := each_loop_spec RI CR sig on hon _ rows 0#usize 0#usize rfl (by simp) (by simp)
  simpa [shape.each] using this

/-! ### offer -/

theorem offer_loop_done (rows : Slice R) (i : Usize)
    (h : ¬ i.val < rows.val.length) (taken : Bool) :
    shape.offer_loop RI CR rows sig taken i = ok (taken, rows) := by
  unfold shape.offer_loop
  rw [loop]
  have : ¬ i < Slice.len rows := by scalar_tac
  simp [shape.offer_loop.body, this]

theorem offer_loop_taken (rows : Slice R) (i : Usize) :
    shape.offer_loop RI CR rows sig true i = ok (true, rows) := by
  unfold shape.offer_loop
  rw [loop]
  by_cases h : i < Slice.len rows <;> simp [shape.offer_loop.body, h]

theorem offer_loop_turn (rows : Slice R) (i : Usize)
    (x : Slice R × Bool × Usize)
    (h : shape.offer_loop.body RI CR sig rows false i = ok (cont x)) :
    shape.offer_loop RI CR rows sig false i = shape.offer_loop RI CR x.1 sig x.2.1 x.2.2 := by
  unfold shape.offer_loop
  conv_lhs => rw [loop]
  simp [h]

theorem offer_loop_spec (hon : ∀ r, RI.on r sig = ok (on r)) (k : Nat) (rows : Slice R)
    (i : Usize) (hk : rows.val.length - i.val = k) (hi : i.val ≤ rows.val.length) :
    ∃ rows1, shape.offer_loop RI CR rows sig false i =
        ok ((offerRows on (rows.val.drop i.val)).2, rows1) ∧
      rows1.val = rows.val.take i.val ++ (offerRows on (rows.val.drop i.val)).1 := by
  induction k generalizing rows i with
  | zero =>
    have hlen : ¬ i.val < rows.val.length := by omega
    have hdrop : rows.val.drop i.val = [] := by simp; omega
    refine ⟨rows, ?_, ?_⟩
    · rw [offer_loop_done RI CR sig rows i hlen, hdrop]
      simp [offerRows]
    · simp [hdrop, offerRows]
      omega
  | succ k ih =>
    have hlt : i.val < rows.val.length := by omega
    obtain ⟨rows1, hturn, hval⟩ := turn_eq RI CR sig on hon rows i hlt
    have hmax : rows.val.length ≤ Usize.max := by scalar_tac
    have hi2 := sat_succ i (by omega)
    have hlen1 : rows1.val.length = rows.val.length := by simp [hval]
    have hlti : i < Slice.len rows := by scalar_tac
    have hstep := offer_loop_turn RI CR sig rows i
      (rows1, (on (rows.val[i.val]'hlt)).2, core.num.Usize.saturating_add i 1#usize)
      (by simp [shape.offer_loop.body, hlti, hturn, lift])
    rw [hstep, drop_cons rows.val i.val hlt]
    by_cases hb : (on (rows.val[i.val]'hlt)).2 = true
    · refine ⟨rows1, ?_, ?_⟩
      · simp only [hb, offer_loop_taken, offerRows, ↓reduceIte]
      · simp only [offerRows, hb, ↓reduceIte, hval]
        exact set_parts rows.val i.val hlt _
    · have hbf : (on (rows.val[i.val]'hlt)).2 = false := by simpa using hb
      obtain ⟨rows2, hloop, hrows⟩ :=
        ih rows1 (core.num.Usize.saturating_add i 1#usize) (by omega) (by omega)
      rw [hi2, hval, set_drop] at hloop hrows
      refine ⟨rows2, ?_, ?_⟩
      · simp only [hbf, hloop, offerRows, Bool.false_eq_true, ↓reduceIte]
      · rw [hrows, set_take rows.val i.val hlt]
        simp [offerRows, hbf]

/-- `offer` gives the signal to the rows in order until one is changed. -/
theorem offer_spec (CS : core.marker.Copy S) (hon : ∀ r, RI.on r sig = ok (on r))
    (rows : Slice R) :
    ∃ rows1, shape.offer CS RI CR rows sig = ok ((offerRows on rows.val).2, rows1) ∧
      rows1.val = (offerRows on rows.val).1 := by
  have := offer_loop_spec RI CR sig on hon _ rows 0#usize rfl (by simp)
  simpa [shape.offer] using this

end Rows

/-! ### earliest -/

section Earliest

variable {R : Type} (DI : shape.Due R) (due : R → Option fictionet_core.Time)

/-- The earlier of two times that may be missing. -/
def soonerOf : Option fictionet_core.Time → Option fictionet_core.Time →
    Option fictionet_core.Time
  | none, b => b
  | some x, none => some x
  | some x, some y => if x ≤ y then some x else some y

theorem sooner_eq (a b : Option fictionet_core.Time) : shape.sooner a b = ok (soonerOf a b) := by
  cases a <;> cases b <;> simp [shape.sooner, soonerOf]
  split <;> rfl

theorem earliest_loop_stop (rows : Slice R) (first : Option fictionet_core.Time) (i : Usize)
    (h : ¬ i.val < rows.val.length) :
    shape.earliest_loop DI rows first i = ok first := by
  unfold shape.earliest_loop
  rw [loop]
  have : ¬ i < Slice.len rows := by scalar_tac
  simp [shape.earliest_loop.body, this]

theorem earliest_loop_turn (rows : Slice R) (first : Option fictionet_core.Time) (i : Usize)
    (x : Option fictionet_core.Time × Usize)
    (h : shape.earliest_loop.body DI rows first i = ok (cont x)) :
    shape.earliest_loop DI rows first i = shape.earliest_loop DI rows x.1 x.2 := by
  unfold shape.earliest_loop
  conv_lhs => rw [loop]
  simp [h]

theorem earliest_loop_spec (hdue : ∀ r, DI.due r = ok (due r)) (k : Nat) (rows : Slice R)
    (first : Option fictionet_core.Time) (i : Usize) (hk : rows.val.length - i.val = k) :
    shape.earliest_loop DI rows first i =
      ok (((rows.val.drop i.val).map due).foldl soonerOf first) := by
  induction k generalizing first i with
  | zero =>
    have hlen : ¬ i.val < rows.val.length := by omega
    have hdrop : rows.val.drop i.val = [] := by simp; omega
    rw [earliest_loop_stop DI rows first i hlen, hdrop]
    simp
  | succ k ih =>
    have hlt : i.val < rows.val.length := by omega
    have hmax : rows.val.length ≤ Usize.max := by scalar_tac
    have hi2 := sat_succ i (by omega)
    have hlti : i < Slice.len rows := by scalar_tac
    have hat : shape.due_at DI rows i = ok (due (rows.val[i.val]'hlt)) := by
      simp [shape.due_at, core.slice.Slice.get, List.getElem?_eq_getElem hlt, hdue]
    rw [earliest_loop_turn DI rows first i
      (soonerOf first (due (rows.val[i.val]'hlt)), core.num.Usize.saturating_add i 1#usize)
      (by simp [shape.earliest_loop.body, hlti, hat, sooner_eq, lift])]
    show shape.earliest_loop DI rows (soonerOf first (due (rows.val[i.val]'hlt)))
      (core.num.Usize.saturating_add i 1#usize) = _
    rw [ih (soonerOf first (due (rows.val[i.val]'hlt))) (core.num.Usize.saturating_add i 1#usize)
      (by rw [hi2]; omega), hi2]
    conv_rhs => rw [drop_cons rows.val i.val hlt]
    simp only [List.map_cons, List.foldl_cons]

/-- `earliest` is the earliest time any row waits for. -/
theorem earliest_spec (hdue : ∀ r, DI.due r = ok (due r)) (rows : Slice R) :
    shape.earliest DI rows = ok ((rows.val.map due).foldl soonerOf none) := by
  have := earliest_loop_spec DI due hdue _ rows none 0#usize rfl
  simpa [shape.earliest] using this

end Earliest

/-! ## The loop that finds the next output -/

section Sweep

variable {M O : Type}

/-- Rows asked in turn, going round, until one gives or all were asked. -/
def sweepRows (give : M → Nat → Option O × M) (n : Nat) : Nat → M → Nat → Option (Nat × O) × M
  | 0, m, _ => (none, m)
  | k + 1, m, row =>
    match (give m row).1 with
    | some o => (some (row, o), (give m row).2)
    | none => sweepRows give n k (give m row).2 (if row + 1 ≥ n then 0 else row + 1)

/-- What an engine proves about its outputs: seen through `view`, row `row`
gives `give`. It never fails on a good state and keeps it good. -/
structure Giving {V : Type} (GI : shape.Gives M O) (good : M → Prop) (view : M → V) (n : Nat)
    (give : V → Nat → Option O × V) : Prop where
  rows_eq : ∀ m, good m → ∃ r : Usize, GI.rows m = ok r ∧ r.val = n
  give_eq : ∀ m (row : Usize), good m → row.val < n → ∃ m1,
    GI.give m row = ok ((give (view m) row.val).1, m1) ∧
      view m1 = (give (view m) row.val).2 ∧ good m1

variable {V : Type} (GI : shape.Gives M O) (good : M → Prop) (view : M → V) (n : Nat)
variable (give : V → Nat → Option O × V)

theorem sweep_loop_stop (m : M) (rows asked row : Usize) (found : Option (Usize × O))
    (h : ¬ asked.val < rows.val ∨ found.isSome) :
    shape.sweep_loop GI m rows found asked row = ok (found, m) := by
  unfold shape.sweep_loop
  rw [loop]
  by_cases ha : asked < rows
  · have hs : found.isSome := by
      rcases h with h | h
      · exact absurd (by scalar_tac) h
      · exact h
    cases found with
    | none => simp at hs
    | some f => simp [shape.sweep_loop.body, ha]
  · simp [shape.sweep_loop.body, ha]

theorem sweep_loop_turn (m : M) (rows asked row : Usize)
    (x : M × Option (Usize × O) × Usize × Usize)
    (h : shape.sweep_loop.body GI rows m none asked row = ok (cont x)) :
    shape.sweep_loop GI m rows none asked row =
      shape.sweep_loop GI x.1 rows x.2.1 x.2.2.1 x.2.2.2 := by
  unfold shape.sweep_loop
  conv_lhs => rw [loop]
  simp [h]

theorem sweep_loop_spec (hG : Giving GI good view n give) (k : Nat) (m : M)
    (rows asked row : Usize)
    (hrows : rows.val = n) (hk : n - asked.val = k) (hm : good m)
    (hrow : asked.val < n → row.val < n) :
    ∃ res m1, shape.sweep_loop GI m rows none asked row = ok (res, m1) ∧
      res.map (fun p => (p.1.val, p.2)) = (sweepRows give n k (view m) row.val).1 ∧
      view m1 = (sweepRows give n k (view m) row.val).2 ∧ good m1 := by
  induction k generalizing m asked row with
  | zero =>
    refine ⟨none, m, sweep_loop_stop GI m rows asked row none (Or.inl (by omega)), ?_, ?_, hm⟩
      <;> simp [sweepRows]
  | succ k ih =>
    have hlt : asked.val < n := by omega
    have hr := hrow hlt
    obtain ⟨m2, hgive, hview, hgood⟩ := hG.give_eq m row hm hr
    have hmax : n ≤ Usize.max := by scalar_tac
    have ha2 := sat_succ asked (by omega)
    have hr2 := sat_succ row (by omega)
    have hlta : asked < rows := by scalar_tac
    rcases hp : give (view m) row.val with ⟨out, v2⟩
    rw [hp] at hgive hview
    simp only at hgive hview
    by_cases hwrap : row.val + 1 ≥ n
    · have hge : rows.val ≤ (core.num.Usize.saturating_add row 1#usize).val := by omega
      cases out with
      | some o =>
        refine ⟨some (row, o), m2, ?_, by simp [sweepRows, hp], by simp [sweepRows, hp, hview],
          hgood⟩
        rw [sweep_loop_turn GI m rows asked row
          (m2, some (row, o), core.num.Usize.saturating_add asked 1#usize, 0#usize)
          (by simp [shape.sweep_loop.body, hlta, hgive, lift, hge])]
        exact sweep_loop_stop GI _ rows _ _ _ (Or.inr rfl)
      | none =>
        obtain ⟨res, m1, hloop, hres, hm1, hg1⟩ :=
          ih m2 (core.num.Usize.saturating_add asked 1#usize) 0#usize
            (by omega) hgood (by intro; simp; omega)
        rw [hview] at hres hm1
        refine ⟨res, m1, ?_, by simpa [sweepRows, hp, hwrap] using hres,
          by simpa [sweepRows, hp, hwrap] using hm1, hg1⟩
        rw [sweep_loop_turn GI m rows asked row
          (m2, none, core.num.Usize.saturating_add asked 1#usize, 0#usize)
          (by simp [shape.sweep_loop.body, hlta, hgive, lift, hge])]
        exact hloop
    · have hnge : ¬ rows.val ≤ (core.num.Usize.saturating_add row 1#usize).val := by omega
      cases out with
      | some o =>
        refine ⟨some (row, o), m2, ?_, by simp [sweepRows, hp], by simp [sweepRows, hp, hview],
          hgood⟩
        rw [sweep_loop_turn GI m rows asked row
          (m2, some (row, o), core.num.Usize.saturating_add asked 1#usize,
            core.num.Usize.saturating_add row 1#usize)
          (by simp [shape.sweep_loop.body, hlta, hgive, lift, hnge])]
        exact sweep_loop_stop GI _ rows _ _ _ (Or.inr rfl)
      | none =>
        obtain ⟨res, m1, hloop, hres, hm1, hg1⟩ :=
          ih m2 (core.num.Usize.saturating_add asked 1#usize)
            (core.num.Usize.saturating_add row 1#usize) (by omega) hgood (by intro; omega)
        rw [hr2, hview] at hres hm1
        refine ⟨res, m1, ?_, by simpa [sweepRows, hp, hwrap] using hres,
          by simpa [sweepRows, hp, hwrap] using hm1, hg1⟩
        rw [sweep_loop_turn GI m rows asked row
          (m2, none, core.num.Usize.saturating_add asked 1#usize,
            core.num.Usize.saturating_add row 1#usize)
          (by simp [shape.sweep_loop.body, hlta, hgive, lift, hnge])]
        exact hloop

/-- `sweep` asks the rows in turn from `start`, going round once, and stops
at the first that gives. -/
theorem sweep_spec (hG : Giving GI good view n give) (m : M) (start : Usize) (hm : good m) :
    ∃ res m1, shape.sweep GI m start = ok (res, m1) ∧
      res.map (fun p => (p.1.val, p.2)) =
        (sweepRows give n n (view m) (if start.val < n then start.val else 0)).1 ∧
      view m1 = (sweepRows give n n (view m) (if start.val < n then start.val else 0)).2 ∧
      good m1 := by
  obtain ⟨rows, hrows, hval⟩ := hG.rows_eq m hm
  unfold shape.sweep
  simp only [hrows, bind_ok]
  by_cases hs : start.val < n
  · have hlt : start < rows := by scalar_tac
    have := sweep_loop_spec GI good view n give hG n m rows 0#usize start hval (by simp) hm
      (by intro; exact hs)
    simpa [hlt, hs] using this
  · have hlt : ¬ start < rows := by scalar_tac
    have := sweep_loop_spec GI good view n give hG n m rows 0#usize 0#usize hval (by simp) hm
      (by intro h; simpa using h)
    simpa [hlt, hs] using this

end Sweep

end ShapeProofs
