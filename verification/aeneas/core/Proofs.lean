import FictionetCore

open Aeneas Aeneas.Std Result fictionet_core

namespace Machines

/-- A source removes its oldest item, and an empty source stays unchanged. -/
def FIFO {S T : Type} (src : Source S T) (held : S → List T) (valid : S → Prop) : Prop :=
  ∀ s, valid s → match held s with
    | [] => src.next s = ok (none, s)
    | x :: xs => ∃ s', src.next s = ok (some x, s') ∧ valid s' ∧ held s' = xs

/-- The only changes to a source are this sequence of successful front reads. -/
inductive Pulls {S T : Type} (src : Source S T) : S → List T → S → Prop
  | nil (s) : Pulls src s [] s
  | cons {s s' s'' x xs} : src.next s = ok (some x, s') →
      Pulls src s' xs s'' → Pulls src s (x :: xs) s''

theorem Pulls.empty {S T : Type} {src : Source S T} {s s' : S}
    (h : Pulls src s [] s') : s' = s := by
  cases h
  rfl

/-- A trace of front reads removes exactly that prefix and preserves the suffix. -/
theorem Pulls.prefix {S T : Type} {src : Source S T} {held : S → List T}
    {valid : S → Prop} (law : FIFO src held valid) {s s' : S} {taken : List T}
    (h : Pulls src s taken s') (hs : valid s) :
    valid s' ∧ held s = taken ++ held s' := by
  induction h with
  | nil => exact ⟨hs, rfl⟩
  | @cons s mid last x xs hn hp ih =>
    have hl := law s hs
    cases he : held s with
    | nil => simp [he] at hl; rw [hl] at hn; simp at hn
    | cons y ys =>
      rw [he] at hl
      obtain ⟨mid', hn', hv, hm⟩ := hl
      rw [hn] at hn'
      simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at hn'
      obtain ⟨rfl, rfl⟩ := hn'
      obtain ⟨hv', hr⟩ := ih hv
      exact ⟨hv', by simp [← hm, hr]⟩

/-- The contract for one call: bounded front reads, retention in order,
and no immediate reschedule without a transfer. Output reads are FIFO. -/
structure WellBehaved {M T : Type} (sm : SM M T) (out : Source M T)
    (held : M → List T) (valid : M → Prop) (capacity : Nat) : Prop where
  bounded : ∀ m, valid m → (held m).length ≤ capacity
  next : FIFO out held valid
  step : ∀ {I : Type} (src : Source I T) (items : I → List T) (good : I → Prop),
    FIFO src items good → ∀ m now i, valid m → good i →
    ∃ wake m' i' taken,
      sm.step src m now i = ok (wake, m', i') ∧
      valid m' ∧ good i' ∧ Pulls src i taken i' ∧
      held m' = held m ++ taken ∧
      taken.length ≤ capacity - (held m).length ∧
      (wake = some now → taken ≠ [])

/-- Composition conserves the entire transferred sequence, including order
and multiplicity, and preserves every item left in the source. -/
theorem transfer {A B T : Type} {aStep : SM A T} {aOut : Source A T}
    {aItems : A → List T} {aValid : A → Prop} {aCapacity : Nat}
    {bStep : SM B T} {bOut : Source B T} {bItems : B → List T}
    {bValid : B → Prop} {bCapacity : Nat}
    (aLaw : WellBehaved aStep aOut aItems aValid aCapacity)
    (bLaw : WellBehaved bStep bOut bItems bValid bCapacity)
    (a : A) (b : B) (now : Time) (ha : aValid a) (hb : bValid b) :
    ∃ wake a' b' transferred,
      bStep.step aOut b now a = ok (wake, b', a') ∧
      aValid a' ∧ bValid b' ∧
      aItems a = transferred ++ aItems a' ∧
      bItems b' = bItems b ++ transferred ∧
      transferred.length ≤ bCapacity - (bItems b).length := by
  obtain ⟨wake, b', a', taken, hcall, hb', ha', hp, hitems, hroom, _⟩ :=
    bLaw.step aOut aItems aValid aLaw.next b now a hb ha
  exact ⟨wake, a', b', taken, hcall, ha', hb', (hp.prefix aLaw.next ha).2,
    hitems, hroom⟩

/-- A full receiver leaves the complete source state unchanged. -/
theorem backpressure {A B T : Type} {aStep : SM A T} {aOut : Source A T}
    {aItems : A → List T} {aValid : A → Prop} {aCapacity : Nat}
    {bStep : SM B T} {bOut : Source B T} {bItems : B → List T}
    {bValid : B → Prop} {bCapacity : Nat}
    (aLaw : WellBehaved aStep aOut aItems aValid aCapacity)
    (bLaw : WellBehaved bStep bOut bItems bValid bCapacity)
    (a : A) (b : B) (now : Time) (ha : aValid a) (hb : bValid b)
    (full : (bItems b).length = bCapacity) :
    ∃ wake b', bStep.step aOut b now a = ok (wake, b', a) ∧
      bItems b' = bItems b ∧ wake ≠ some now := by
  obtain ⟨wake, b', a', taken, hc, _, _, hp, hi, hr, hw⟩ :=
    bLaw.step aOut aItems aValid aLaw.next b now a hb ha
  have ht : taken = [] := by apply List.eq_nil_of_length_eq_zero; omega
  subst taken
  have he := hp.empty
  subst a'
  exact ⟨wake, b', hc, by simpa using hi, by intro h; exact hw h rfl⟩

private def slotItems {T : Type} : Option T → List T
  | none => []
  | some x => [x]

private def slotOut (T : Type) : Source (Option T) T where
  next s := ok (s, none)
  ready := Source.ready.default T
  skip := Source.skip.default T

private def slotStep (T : Type) : SM (Option T) T where
  step src s now i := do
    match s with
    | some x => ok (none, some x, i)
    | none =>
      let (item, i') ← src.next i
      match item with
      | none => ok (none, none, i')
      | some x => ok (some now, some x, i')

/-- The contract has a concrete inhabitant: an unexported one-slot buffer. -/
theorem slot_wellBehaved (T : Type) :
    WellBehaved (slotStep T) (slotOut T) slotItems (fun _ => True) 1 := by
  constructor
  · intro m _; cases m <;> simp [slotItems]
  · intro m _; cases m <;> simp [slotItems, slotOut]
  · intro I src items good law m now i _ hi
    cases m with
    | some x =>
      refine ⟨none, some x, i, [], rfl, trivial, hi, .nil i, ?_, ?_, ?_⟩
      · simp
      · simp [slotItems]
      · simp
    | none =>
      have hs := law i hi
      cases he : items i with
      | nil =>
        rw [he] at hs
        refine ⟨none, none, i, [], ?_, trivial, hi, .nil i, by simp, by simp, by simp⟩
        simp [slotStep, hs]
      | cons x xs =>
        rw [he] at hs
        obtain ⟨i', hn, hg, _⟩ := hs
        refine ⟨some now, some x, i', [x], ?_, trivial, hg,
          .cons hn (.nil i'), rfl, by simp [slotItems], by simp⟩
        simp [slotStep, hn]

/-- The iterator source forwards both the result and the iterator state,
including failures and divergence, without another read. -/
theorem fromIter_next {I T : Type} (iter : core.iter.traits.iterator.Iterator I T) (i : I) :
    FromIter.Insts.Fictionet_coreSource.next iter i = iter.next i := by
  unfold FromIter.Insts.Fictionet_coreSource.next
  calc
    _ = Std.bind (iter.next i) Result.ok := by
      congr 1
    _ = _ := Std.bind_pure _

#print axioms transfer
#print axioms backpressure
#print axioms slot_wellBehaved
#print axioms fromIter_next

end Machines

namespace TimerProofs

open timers timers.TimerList.Insts.Fictionet_coreTimersTimers

private theorem value_of_spec {A : Type} {m : Result A} {P : A → Prop}
    (h : m ⦃ P ⦄) : ∃ a, m = ok a ∧ P a := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis _ _ => simp at h
  | div => simp at h

private theorem left_shift {K : Type} (v : alloc.vec.Vec (Option (Time × K)))
    (limit position : Usize) (pre tail spare : List (Option (Time × K)))
    (hv : v.val = pre ++ none :: tail ++ spare)
    (hp : position.val = pre.length) (hl : limit.val = pre.length + tail.length) :
    ∃ v', cancel_loop0_loop0 v limit position = ok v' ∧
      v'.val = pre ++ tail ++ none :: spare := by
  induction tail generalizing v position pre with
  | nil =>
    have hh : ¬position < limit := by scalar_tac
    refine ⟨v, ?_, by simpa using hv⟩
    unfold cancel_loop0_loop0
    rw [loop]
    simp [cancel_loop0_loop0.body, hh]
  | cons x tail ih =>
    have hlt : position < limit := by scalar_tac
    have hbound : position.val + 1 < v.length := by simp [hv]; omega
    have hmax := v.property
    have hbody : cancel_loop0_loop0.body limit v position ⦃ r =>
        ∃ next v', r = .cont (v', next) ∧ next.val = position.val + 1 ∧
          v'.val = (pre ++ [x]) ++ none :: tail ++ spare ⦄ := by
      unfold cancel_loop0_loop0.body
      simp only [ite_eq_left hlt]
      step
      step
      step
      · simp_all
      · refine ⟨_, _, rfl, by scalar_tac, ?_⟩
        simp_all
    obtain ⟨r, hr, next, v', rfl, hn, hv'⟩ := value_of_spec hbody
    obtain ⟨v'', hc, hv''⟩ := ih v' next (pre ++ [x]) hv'
      (by simp; omega) (by simp at hl ⊢; omega)
    refine ⟨v'', ?_, by simpa using hv''⟩
    unfold cancel_loop0_loop0
    rw [loop]
    simp only [hr, bind_ok]
    exact hc

/-- Active entries occupy the prefix; every reusable slot is empty. -/
def Represents {K : Type} (s : TimerList K) (items : List (Time × K)) : Prop :=
  ∃ spare, s.entries.val = items.map some ++ List.replicate spare none ∧
    s.len.val = items.length

private theorem cancel_search {K : Type} [DecidableEq K] (ord : core.cmp.Ord K)
    (eqLaw : ∀ a b, ord.eqInst.partialEqInst.eq a b = ok (decide (a = b)))
    (s : TimerList K) (key : K) (position : Usize) (pre tail : List (Time × K))
    (spare : Nat) (hv : s.entries.val = (pre ++ tail).map some ++ List.replicate spare none)
    (hp : position.val = pre.length) (hl : s.len.val = pre.length + tail.length) :
    ∃ v n, cancel_loop0 ord s key position = ok (v, n) ∧
      Represents ⟨v, n⟩ (pre ++ tail.eraseP (fun p => decide (p.2 = key))) := by
  induction tail generalizing position pre with
  | nil =>
    have hh : ¬position < s.len := by scalar_tac
    refine ⟨s.entries, s.len, ?_, spare, by simpa using hv, by simpa using hl⟩
    unfold cancel_loop0
    rw [loop]
    simp [cancel_loop0.body, hh]
  | cons entry tail ih =>
    have hlt : position < s.len := by scalar_tac
    have hb : position.val < s.entries.length := by simp [hv]; omega
    have hi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) s.entries position =
        ok (some entry) := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hv, hp]
    rcases entry with ⟨deadline, other⟩
    by_cases he : other = key
    · have hbody : cancel_loop0.body ord s key position ⦃ r =>
          ∃ v n, r = .done (v, n) ∧ Represents ⟨v, n⟩ (pre ++ tail) ⦄ := by
        unfold cancel_loop0.body
        simp [hlt, hi, eqLaw, he]
        step as ⟨n, hn, hnBound⟩
        step as ⟨old, back, hold, hback⟩
        have hh : (back none).val = pre.map some ++ none :: tail.map some ++
            List.replicate spare none := by
          simp [hback, hv, hp]
        obtain ⟨v, hc, hv'⟩ := left_shift (back none) n position (pre.map some)
          (tail.map some) (List.replicate spare none) hh (by simpa using hp)
          (by simp; scalar_tac)
        simp only [hc, bind_ok, WP.spec_ok]
        refine ⟨v, n, rfl, spare + 1, ?_, ?_⟩
        · simpa [List.map_append, List.replicate_succ, List.append_assoc] using hv'
        · simp; scalar_tac
      obtain ⟨r, hc, v, n, rfl, hr⟩ := value_of_spec hbody
      refine ⟨v, n, ?_, ?_⟩
      · unfold cancel_loop0
        rw [loop]
        simp [hc]
      · simpa [List.eraseP_cons, he] using hr
    · have hbody : cancel_loop0.body ord s key position ⦃ r =>
          ∃ next, r = .cont next ∧ next.val = position.val + 1 ⦄ := by
        unfold cancel_loop0.body
        simp [hlt, hi, eqLaw, he]
        step
        simp
        scalar_tac
      obtain ⟨r, hc, next, rfl, hn⟩ := value_of_spec hbody
      obtain ⟨v, n, hloop, hr⟩ := ih next (pre ++ [(deadline, other)])
        (by simpa [List.append_assoc] using hv) (by simp; omega) (by simp at hl ⊢; omega)
      refine ⟨v, n, ?_, ?_⟩
      · unfold cancel_loop0
        rw [loop]
        simpa only [hc, bind_ok, cancel_loop0] using hloop
      · simpa [List.eraseP_cons, he, List.append_assoc] using hr

/-- Cancellation removes the key's first pending entry and keeps every other
entry in its original order. Under key uniqueness this removes the key entirely. -/
theorem cancel_spec {K : Type} [DecidableEq K] (ord : core.cmp.Ord K)
    (eqLaw : ∀ a b, ord.eqInst.partialEqInst.eq a b = ok (decide (a = b)))
    (s : TimerList K) (items : List (Time × K)) (key : K) (hs : Represents s items) :
    ∃ s', cancel ord s key = ok s' ∧
      Represents s' (items.eraseP (fun p => decide (p.2 = key))) := by
  obtain ⟨spare, hv, hl⟩ := hs
  obtain ⟨v, n, hc, hr⟩ := cancel_search ord eqLaw s key 0#usize [] items spare hv
    (by simp) (by simpa using hl)
  exact ⟨⟨v, n⟩, by simp [cancel, hc], by simpa using hr⟩

/-- Looking at the next deadline preserves the entire state and returns
the deadline of the last active entry, or none exactly when empty. -/
theorem next_deadline_spec {K : Type} (ord : core.cmp.Ord K) (s : TimerList K)
    (items : List (Time × K)) (hs : Represents s items) :
    next_deadline ord s ⦃ result s' => s' = s ∧ result = items.getLast?.map Prod.fst ⦄ := by
  obtain ⟨spare, hv, hl⟩ := hs
  induction items using List.reverseRecOn with
  | nil =>
    have hz : s.len = 0#usize := by scalar_tac
    simp [next_deadline, hz]
  | @append_singleton pre entry _ =>
    have hn : s.len ≠ 0#usize := by simp at hl; scalar_tac
    unfold next_deadline
    simp only [ite_eq_right hn]
    step as ⟨i, hi, hiBound⟩
    have hp : i.val = pre.length := by simp at hl; scalar_tac
    have hx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) s.entries i =
        ok (some entry) := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hv, hp]
    rcases entry with ⟨deadline, key⟩
    simp only [alloc.vec.Vec.index_slice_index] at hx
    simp [hx]

/-- Removing a due deadline removes its last active entry once and leaves
all earlier entries in place; a future deadline leaves the state unchanged. -/
theorem pop_due_spec {K : Type} (ord : core.cmp.Ord K) (s : TimerList K)
    (pre : List (Time × K)) (deadline now : Time) (key : K)
    (hs : Represents s (pre ++ [(deadline, key)])) :
    pop_due ord s now ⦃ result s' =>
      if deadline.val ≤ now.val then result = some key ∧ Represents s' pre
      else result = none ∧ s' = s ⦄ := by
  obtain ⟨spare, hv, hl⟩ := hs
  have hn : s.len ≠ 0#usize := by simp at hl; scalar_tac
  unfold pop_due
  simp only [ite_eq_right hn]
  step as ⟨position, hp, hpBound⟩
  have hi : position.val = pre.length := by simp at hl; scalar_tac
  have hx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) s.entries position =
      ok (some (deadline, key)) := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hv, hi]
  simp only [alloc.vec.Vec.index_slice_index] at hx
  simp [hx, core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default,
    core.cmp.PartialOrd.gt_body, Time.Insts.CoreCmpPartialOrdTime.partial_cmp,
    Time.Insts.CoreCmpOrd.cmp, Nat.compare_eq_gt]
  by_cases hd : deadline.val ≤ now.val
  · simp [show ¬now.val < deadline.val by omega, hd]
    step as ⟨old, back, hold, hback⟩
    · simp [hv, hi]
    · have ho : old = some (deadline, key) := by simp [hold, hv, hi]
      simp [ho]
      refine ⟨spare + 1, ?_, hi⟩
      simp [hback, hv, hi, List.replicate_succ, List.append_assoc]
  · simp [show now.val < deadline.val by omega, hd]

/-- An empty list cannot produce a deadline. -/
theorem pop_empty {K : Type} (ord : core.cmp.Ord K) (s : TimerList K)
    (hs : Represents s []) : pop_due ord s (now : Time) = ok (none, s) := by
  obtain ⟨_, _, hl⟩ := hs
  have hz : s.len = 0#usize := by simp at hl; scalar_tac
  simp [pop_due, hz]

private theorem right_shift {K : Type} (v : alloc.vec.Vec (Option (Time × K)))
    (position limit : Usize) (pre tail spare : List (Option (Time × K)))
    (hv : v.val = pre ++ tail ++ none :: spare)
    (hp : position.val = pre.length) (hl : limit.val = pre.length + tail.length) :
    ∃ v', set_loop1 v position limit = ok v' ∧
      v'.val = pre ++ none :: tail ++ spare := by
  induction tail using List.reverseRecOn generalizing v limit spare with
  | nil =>
    have hh : ¬position < limit := by scalar_tac
    refine ⟨v, ?_, by simpa using hv⟩
    unfold set_loop1
    rw [loop]
    simp [set_loop1.body, hh]
  | @append_singleton tail x ih =>
    have hlt : position < limit := by simp at hl; scalar_tac
    have hb : limit.val < v.length := by simp [hv]; simp at hl; omega
    have hbody : set_loop1.body position v limit ⦃ r =>
        ∃ previous v', r = .cont (v', previous) ∧
          previous.val = pre.length + tail.length ∧
          v'.val = pre ++ tail ++ none :: x :: spare ⦄ := by
      unfold set_loop1.body
      simp only [ite_eq_left hlt]
      step as ⟨previous, hprev, hprevBound⟩
      step as ⟨old, back, hold, hback⟩
      step as ⟨_, back', _, hback'⟩
      · simp_all
      · refine ⟨previous, _, rfl, ?_, ?_⟩
        · simp at hl; scalar_tac
        · have hpv : previous.val = (pre ++ tail).length := by simp at hl ⊢; scalar_tac
          have hlv : limit.val = (pre ++ tail).length + 1 := by simp at hl ⊢; omega
          simp_all [List.append_assoc]
          rw [List.set_append_right _ _ (by omega)]
          simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
          rw [List.set_append_right _ _ (by omega)]
          simp
    obtain ⟨r, hr, previous, v', rfl, hprev, hv'⟩ := value_of_spec hbody
    obtain ⟨v'', hc, hv''⟩ := ih v' previous (x :: spare) hv' hprev
    refine ⟨v'', ?_, by simpa [List.append_assoc] using hv''⟩
    unfold set_loop1
    rw [loop]
    simpa only [hr, bind_ok, set_loop1] using hc

abbrev Earlier {K : Type} [LT K] (a b : Time × K) : Prop :=
  a.1.val < b.1.val ∨ a.1 = b.1 ∧ a.2 < b.2

def insert {K : Type} [LinearOrder K] (entry : Time × K) : List (Time × K) → List (Time × K)
  | [] => [entry]
  | x :: xs => if Earlier x entry then entry :: x :: xs else x :: insert entry xs

private theorem set_search {K : Type} [LinearOrder K] (ord : core.cmp.Ord K)
    (ltLaw : ∀ a b, ord.partialOrdInst.lt a b = ok (decide (a < b)))
    (s : TimerList K) (key : K) (deadline : Time) (position : Usize)
    (pre tail : List (Time × K)) (spare : Nat)
    (hv : s.entries.val = (pre ++ tail).map some ++ List.replicate spare none)
    (hp : position.val = pre.length) (hl : s.len.val = pre.length + tail.length) :
    ∃ final before after,
      set_loop0 ord s key deadline position = ok (s.entries, s.len, final) ∧
      tail = before ++ after ∧ final.val = (pre ++ before).length ∧
      insert (deadline, key) tail = before ++ (deadline, key) :: after := by
  induction tail generalizing position pre with
  | nil =>
    have hh : ¬position < s.len := by scalar_tac
    refine ⟨position, [], [], ?_, rfl, by simpa using hp, rfl⟩
    unfold set_loop0
    rw [loop]
    simp [set_loop0.body, hh]
  | cons entry tail ih =>
    rcases entry with ⟨other_deadline, other_key⟩
    have hh : position < s.len := by scalar_tac
    have hx : s.entries.index_usize position = ok (some (other_deadline, other_key)) := by
      simp [alloc.vec.Vec.index_usize, hv, hp]
    have hbody : set_loop0.body ord s key deadline position =
        if Earlier (other_deadline, other_key) (deadline, key) then
          ok (ControlFlow.done (s.entries, s.len, position))
        else (do
          let next ← position + 1#usize
          ok (ControlFlow.cont next)) := by
      simp [set_loop0.body, hh, hx, Time.Insts.CoreCmpPartialEqTime.eq, ltLaw,
        core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
        core.cmp.PartialOrd.lt_body, Time.Insts.CoreCmpPartialOrdTime.partial_cmp,
        Time.Insts.CoreCmpOrd.cmp, Nat.compare_eq_lt]
      split_ifs <;> simp_all [Earlier]
      all_goals first
        | omega
        | exact False.elim (not_lt_of_ge ‹key ≤ other_key› ‹other_key < key›)
    by_cases he : Earlier (other_deadline, other_key) (deadline, key)
    · refine ⟨position, [], (other_deadline, other_key) :: tail, ?_, rfl, by simpa using hp, ?_⟩
      · unfold set_loop0
        rw [loop]
        simp [hbody, he]
      · simp [insert, he]
    · have hb : set_loop0.body ord s key deadline position ⦃ r =>
          ∃ next, r = .cont next ∧ next.val = position.val + 1 ⦄ := by
        rw [hbody, ite_eq_right he]
        step
        simp
        scalar_tac
      obtain ⟨r, hr, next, rfl, hn⟩ := value_of_spec hb
      obtain ⟨final, before, after, hloop, htail, hfinal, hins⟩ :=
        ih next (pre ++ [(other_deadline, other_key)])
          (by simpa [List.append_assoc] using hv) (by simp; omega) (by simp at hl ⊢; omega)
      refine ⟨final, (other_deadline, other_key) :: before, after, ?_, by simp [htail], ?_, ?_⟩
      · unfold set_loop0
        rw [loop]
        simpa only [hr, bind_ok, set_loop0] using hloop
      · simpa [List.append_assoc] using hfinal
      · simp [insert, he, hins]

/-- Setting removes the previous occurrence of the key, then inserts exactly
one new deadline at the first smaller entry. Allocation needs room to grow. -/
theorem set_spec {K : Type} [LinearOrder K] (ord : core.cmp.Ord K)
    (eqLaw : ∀ a b, ord.eqInst.partialEqInst.eq a b = ok (decide (a = b)))
    (ltLaw : ∀ a b, ord.partialOrdInst.lt a b = ok (decide (a < b)))
    (s : TimerList K) (items : List (Time × K)) (key : K) (deadline : Time)
    (hs : Represents s items) (capacity : items.length < Usize.max) :
    set ord s key deadline ⦃ s' =>
      Represents s' (insert (deadline, key) (items.eraseP (fun p => decide (p.2 = key)))) ⦄ := by
  let rest := items.eraseP (fun p => decide (p.2 = key))
  obtain ⟨s1, hc, spare, hv, hl⟩ := cancel_spec ord eqLaw s items key hs
  have hcap : s1.len.val < Usize.max := by
    have hle : rest.length ≤ items.length := List.length_eraseP_le
    change s1.len.val = rest.length at hl
    omega
  obtain ⟨position, before, after, hscan, hrest, hp, hins⟩ :=
    set_search ord ltLaw s1 key deadline 0#usize [] rest spare hv (by simp) (by simpa using hl)
  simp only [List.nil_append] at hp
  change insert (deadline, key) (items.eraseP (fun p => decide (p.2 = key))) =
    before ++ (deadline, key) :: after at hins
  have room : (if s1.len = alloc.vec.Vec.len s1.entries then
        alloc.vec.Vec.push s1.entries none else ok s1.entries) ⦃ v =>
      ∃ spare', v.val = rest.map some ++ none :: List.replicate spare' none ⦄ := by
    cases spare with
    | zero =>
      have he : s1.len = alloc.vec.Vec.len s1.entries := by
        have hh : s1.entries.length = rest.length := by simpa [rest] using congrArg List.length hv
        scalar_tac
      simp only [ite_eq_left he]
      apply WP.spec_mono (alloc.vec.Vec.push_spec s1.entries none (by scalar_tac))
      intro v hv'
      exact ⟨0, by simpa [hv, rest] using hv'⟩
    | succ spare =>
      have he : s1.len ≠ alloc.vec.Vec.len s1.entries := by
        have hh := congrArg List.length hv
        simp only [List.length_append, List.length_map, List.length_replicate] at hh
        scalar_tac
      simp only [ite_eq_right he, WP.spec_ok]
      exact ⟨spare, by simpa [List.replicate_succ, rest] using hv⟩
  unfold timers.TimerList.Insts.Fictionet_coreTimersTimers.set
  simp only [hc, hscan, bind_ok]
  apply WP.spec_bind room
  intro v ⟨spare', hv'⟩
  have hvsplit : v.val = before.map some ++ after.map some ++
      none :: List.replicate spare' none := by simpa [hrest] using hv'
  obtain ⟨v', hshift, hvshift⟩ := right_shift v position s1.len (before.map some)
    (after.map some) (List.replicate spare' none) hvsplit (by simpa using hp)
    (by simp [hrest, rest] at hl ⊢; omega)
  simp only [hshift, bind_ok]
  step as ⟨old, back, hold, hback⟩
  · simp [hvshift, hp]
  · step as ⟨n, hn⟩
    refine ⟨spare', ?_, ?_⟩
    · simp [hback, hvshift, hp, hins, List.map_append]
    · have hlen := congrArg List.length hins
      have hrlen := congrArg List.length hrest
      simp only [List.length_append, List.length_cons] at hlen hrlen
      dsimp only [rest] at hrlen
      scalar_tac

/-- Deadlines decrease along the active list, and every key occurs once. -/
def Valid {K : Type} [LinearOrder K] (items : List (Time × K)) : Prop :=
  items.Pairwise (fun a b => Earlier b a) ∧ (items.map Prod.snd).Nodup

private theorem earlier_trans {K : Type} [LinearOrder K] {a b c : Time × K}
    (hab : Earlier a b) (hbc : Earlier b c) : Earlier a c := by
  rcases hab with h | ⟨h, hk⟩ <;> rcases hbc with h' | ⟨h', hk'⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by simp [← h'] at *; omega)
  · exact Or.inl (by simp [h] at *; omega)
  · exact Or.inr ⟨h.trans h', hk.trans hk'⟩

private theorem earlier_total {K : Type} [LinearOrder K] (a b : Time × K) :
    Earlier a b ∨ a = b ∨ Earlier b a := by
  rcases lt_trichotomy a.1.val b.1.val with ht | ht | ht
  · exact Or.inl (Or.inl ht)
  · have he : a.1 = b.1 := by scalar_tac
    rcases lt_trichotomy a.2 b.2 with hk | hk | hk
    · exact Or.inl (Or.inr ⟨he, hk⟩)
    · exact Or.inr (Or.inl (Prod.ext he hk))
    · exact Or.inr (Or.inr (Or.inr ⟨he.symm, hk⟩))
  · exact Or.inr (Or.inr (Or.inl ht))

/-- Insertion moves no old entries and creates exactly one occurrence. -/
theorem insert_perm {K : Type} [LinearOrder K] (entry : Time × K) (items : List (Time × K)) :
    (insert entry items).Perm (entry :: items) := by
  induction items with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insert]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

private theorem insert_sorted {K : Type} [LinearOrder K] (entry : Time × K)
    (items : List (Time × K)) (hs : items.Pairwise (fun a b => Earlier b a))
    (absent : entry.2 ∉ items.map Prod.snd) :
    (insert entry items).Pairwise (fun a b => Earlier b a) := by
  induction items with
  | nil => simp [insert]
  | cons x xs ih =>
    obtain ⟨hall, htail⟩ := List.pairwise_cons.mp hs
    have hn : entry.2 ≠ x.2 ∧ entry.2 ∉ xs.map Prod.snd := by simpa using absent
    simp only [insert]
    split
    · rename_i hx
      apply List.pairwise_cons.mpr
      refine ⟨?_, hs⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact earlier_trans (hall y hy) hx
    · rename_i hx
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih htail hn.2⟩
      intro y hy
      have hm := (insert_perm entry xs).mem_iff.mp hy
      rcases List.mem_cons.mp hm with rfl | hy
      · rcases earlier_total y x with he | he | he
        · exact he
        · exact False.elim (hn.1 (congrArg Prod.snd he))
        · exact False.elim (hx he)
      · exact hall y hy

private theorem erase_absent {K : Type} [LinearOrder K] (items : List (Time × K))
    (key : K) (unique : (items.map Prod.snd).Nodup) :
    key ∉ (items.eraseP (fun p => decide (p.2 = key))).map Prod.snd := by
  induction items with
  | nil => simp
  | cons entry tail ih =>
    have hu : entry.2 ∉ tail.map Prod.snd ∧ (tail.map Prod.snd).Nodup := by simpa using unique
    by_cases he : entry.2 = key
    · simpa [List.eraseP_cons, he] using hu.1
    · simpa [List.eraseP_cons, he, Ne.symm he] using ih hu.2

private theorem erase_valid {K : Type} [LinearOrder K] (items : List (Time × K))
    (key : K) (valid : Valid items) :
    Valid (items.eraseP (fun p => decide (p.2 = key))) := by
  have sub := List.eraseP_sublist (p := fun p : Time × K => decide (p.2 = key)) (l := items)
  exact ⟨valid.1.sublist sub, valid.2.sublist (sub.map Prod.snd)⟩

/-- Setting preserves ordering and uniqueness and replaces every old deadline
for the key with exactly the newly supplied deadline. -/
theorem set_rules {K : Type} [LinearOrder K] (ord : core.cmp.Ord K)
    (eqLaw : ∀ a b, ord.eqInst.partialEqInst.eq a b = ok (decide (a = b)))
    (ltLaw : ∀ a b, ord.partialOrdInst.lt a b = ok (decide (a < b)))
    (s : TimerList K) (items : List (Time × K)) (key : K) (deadline : Time)
    (hs : Represents s items) (valid : Valid items) (capacity : items.length < Usize.max) :
    set ord s key deadline ⦃ s' => ∃ items', Represents s' items' ∧ Valid items' ∧
      (∀ p, p ∈ items' ↔ p = (deadline, key) ∨ p ∈ items ∧ p.2 ≠ key) ⦄ := by
  let rest := items.eraseP (fun p => decide (p.2 = key))
  have hn := erase_absent items key valid.2
  apply WP.spec_mono (set_spec ord eqLaw ltLaw s items key deadline hs capacity)
  intro s' hr
  refine ⟨insert (deadline, key) rest, hr, ?_, ?_⟩
  · refine ⟨insert_sorted (deadline, key) rest (erase_valid items key valid).1 hn, ?_⟩
    exact ((insert_perm (deadline, key) rest).map Prod.snd).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨hn, (erase_valid items key valid).2⟩)
  · intro p
    rw [(insert_perm (deadline, key) rest).mem_iff, List.mem_cons]
    have hsub := List.eraseP_sublist (p := fun p : Time × K => decide (p.2 = key)) (l := items)
    constructor
    · rintro (he | hm)
      · exact Or.inl he
      · refine Or.inr ⟨hsub.subset hm, ?_⟩
        intro he
        exact hn (List.mem_map.mpr ⟨p, hm, he⟩)
    · rintro (he | ⟨hm, he⟩)
      · exact Or.inl he
      · apply Or.inr
        exact (List.mem_eraseP_of_neg (p := fun q : Time × K => decide (q.2 = key))
          (by simpa using he)).mpr hm

/-- Cancelling a key preserves all other pending entries in order and leaves
no entry that could return that key later. -/
theorem cancel_rules {K : Type} [LinearOrder K] (ord : core.cmp.Ord K)
    (eqLaw : ∀ a b, ord.eqInst.partialEqInst.eq a b = ok (decide (a = b)))
    (s : TimerList K) (items : List (Time × K)) (key : K)
    (hs : Represents s items) (valid : Valid items) :
    ∃ s' items', cancel ord s key = ok s' ∧ Represents s' items' ∧
      Valid items' ∧ key ∉ items'.map Prod.snd := by
  obtain ⟨s', hc, hr⟩ := cancel_spec ord eqLaw s items key hs
  exact ⟨s', _, hc, hr, erase_valid items key valid, erase_absent items key valid.2⟩

/-- The default constructor establishes the empty representation and laws. -/
theorem default_spec (K : Type) [LinearOrder K] :
    TimerList.Insts.CoreDefaultDefault.default K ⦃ s => Represents s [] ∧ Valid ([] : List (Time × K)) ⦄ := by
  simp [TimerList.Insts.CoreDefaultDefault.default, Represents, Valid]

/-- In a valid list the last entry is the unique minimum, including the
ascending-key rule for equal deadlines. -/
theorem earliest {K : Type} [LinearOrder K] (pre : List (Time × K)) (last : Time × K)
    (valid : Valid (pre ++ [last])) :
    ∀ entry ∈ pre ++ [last], entry = last ∨ Earlier last entry := by
  have hcross := (List.pairwise_append.mp valid.1).2.2
  intro entry hm
  rcases List.mem_append.mp hm with hm | hm
  · exact Or.inr (hcross entry hm last (by simp))
  · exact Or.inl (by simpa using hm)

/-- A successful pop returns the minimum, removes its key entirely, and
preserves the invariant. No second pop can return it without another set. -/
theorem pop_rules {K : Type} [LinearOrder K] (ord : core.cmp.Ord K) (s : TimerList K)
    (pre : List (Time × K)) (deadline now : Time) (key : K)
    (hs : Represents s (pre ++ [(deadline, key)]))
    (valid : Valid (pre ++ [(deadline, key)])) :
    pop_due ord s now ⦃ result s' =>
      if deadline.val ≤ now.val then
        result = some key ∧ Represents s' pre ∧ Valid pre ∧ key ∉ pre.map Prod.snd ∧
          (∀ entry ∈ pre, Earlier (deadline, key) entry)
      else result = none ∧ s' = s ⦄ := by
  apply WP.spec_mono (pop_due_spec ord s pre deadline now key hs)
  rintro ⟨result, s'⟩ hr
  dsimp only [WP.uncurry'] at hr ⊢
  split_ifs with hd
  · rw [ite_eq_left hd] at hr
    have hsub : pre.Sublist (pre ++ [(deadline, key)]) := List.sublist_append_left _ _
    have hn : key ∉ pre.map Prod.snd := by
      have hh := List.nodup_append.mp (by simpa only [List.map_append] using valid.2)
      intro hm
      exact hh.2.2 key hm key (by simp) rfl
    refine ⟨hr.1, hr.2, ⟨valid.1.sublist hsub, valid.2.sublist (hsub.map Prod.snd)⟩, hn, ?_⟩
    intro entry hm
    have hmin := earliest pre (deadline, key) valid entry (List.mem_append_left _ hm)
    rcases hmin with he | he
    · have hkey : key ∈ pre.map Prod.snd := List.mem_map.mpr ⟨entry, hm, by simp [he]⟩
      exact False.elim (hn hkey)
    · exact he
  · simpa [hd] using hr

#print axioms set_rules
#print axioms cancel_rules
#print axioms pop_due_spec
#print axioms next_deadline_spec
#print axioms default_spec
#print axioms pop_rules
#print axioms earliest

end TimerProofs

namespace EntropyProofs

open entropy

/-- The dependency supplies complete blocks, and its next state describes
the suffix after that block. No cryptographic code is translated. -/
structure GeneratorLaw {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8) : Prop where
  draw : ∀ r out, out.length = 64 →
    rng.fill_bytes r out = ok (next r, Array.to_slice (block r))
  head : ∀ r i, i < 64 → (block r).val[i]! = tape r i
  tail : ∀ r i, tape (next r) i = tape r (i + 64)

def streamView {R : Type} (tape : R → Nat → U8) (s : Stream R) (i : Nat) : U8 :=
  if i < 64 - s.at.val then s.bytes.val[s.at.val + i]!
  else tape s.rng (i - (64 - s.at.val))

def sample (tape : Nat → U8) (n : Nat) : List U8 := (List.range n).map tape

private theorem advance_view {R : Type} (tape : R → Nat → U8) (s : Stream R)
    (at' : Usize) (n : Nat) (valid : s.at.val ≤ 64) (hn : s.at.val + n ≤ 64)
    (hat : at'.val = s.at.val + n) (i : Nat) :
    streamView tape { s with «at» := at' } i = streamView tape s (i + n) := by
  simp only [streamView]
  split_ifs <;> first | omega | (congr 1; omega)

private theorem refill_view {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (hs : s.at.val = 64) (i : Nat) :
    streamView tape ⟨next s.rng, block s.rng, 0#usize⟩ i = streamView tape s i := by
  simp only [streamView, hs, show (0#usize).val = 0 by simp,
    Nat.sub_self, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  split_ifs with hi
  · simpa using law.head s.rng i hi
  · rw [law.tail]
    congr 1
    omega

/-- A seeded stream has no cached bytes ready; its first read must obtain
a fresh block from exactly the supplied generator state. -/
theorem from_seed_spec {R : Type}
    (seedable : rand_core.seedable_rng.SeedableRng R (Array U8 32#usize))
    (seed : Array U8 32#usize) (r : R) (h : seedable.from_seed seed = ok r) :
    Stream.Insts.Rand_coreSeedable_rngSeedableRngArrayU832.from_seed seedable seed ⦃ s =>
      s.rng = r ∧ s.at.val = 64 ⦄ := by
  simp [Stream.Insts.Rand_coreSeedable_rngSeedableRngArrayU832.from_seed, h]

/-- Filling an empty output consumes no entropy and preserves all state. -/
theorem fill_empty {R : Type} (rng : rand_core.Rng R) (s : Stream R) (out : Slice U8)
    (h : out.length = 0) : Stream.fill rng s out = ok (s, out) := by
  unfold Stream.fill Stream.fill_loop
  rw [loop]
  simp [Stream.fill_loop.body, show ¬0#usize < Slice.len out by scalar_tac]

/-- Debug formatting is independent of the secret generator and cached bytes. -/
theorem debug_hides_state {R S : Type} (a : Stream R) (b : Stream S) (f : core.fmt.Formatter) :
    Stream.Insts.CoreFmtDebug.fmt a f = Stream.Insts.CoreFmtDebug.fmt b f := by
  rfl

private def ready {R : Type} (block : R → Array U8 64#usize) (next : R → R) (s : Stream R) : Stream R :=
  if s.at = 64#usize then ⟨next s.rng, block s.rng, 0#usize⟩ else s

private theorem prepared {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) :
    (if s.at = 64#usize then do
        let (out, back) ← lift (Array.to_slice_mut s.bytes)
        let (r, out') ← rng.fill_bytes s.rng out
        ok (r, back out', 0#usize)
      else ok (s.rng, s.bytes, s.at)) =
      ok ((ready block next s).rng, (ready block next s).bytes, (ready block next s).at) := by
  have hd := law.draw s.rng (Array.to_slice s.bytes) (by simp [Array.to_slice])
  have ha : Array.from_slice s.bytes (Array.to_slice (block s.rng)) = block s.rng := by
    apply Aeneas.Std.Array.ext
    simp [Array.from_slice, Array.to_slice]
  by_cases he : s.at = 64#usize <;>
    simp [ready, he, Array.to_slice_mut, lift, hd, ha]

private theorem ready_valid {R : Type} (block : R → Array U8 64#usize) (next : R → R)
    (s : Stream R) (hs : s.at.val ≤ 64) : (ready block next s).at.val < 64 := by
  unfold ready
  split_ifs with he
  · simp
  · have : s.at.val ≠ 64 := by intro h; apply he; scalar_tac
    omega

private theorem ready_view {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (i : Nat) :
    streamView tape (ready block next s) i = streamView tape s i := by
  unfold ready
  split_ifs with he
  · exact refill_view rng block next tape law s (by scalar_tac) i
  · rfl

private theorem sample_slice {R : Type} (tape : R → Nat → U8) (s : Stream R)
    (n : Nat) (hn : s.at.val + n ≤ 64) :
    sample (streamView tape s) n = s.bytes.val.slice s.at.val (s.at.val + n) := by
  have hlen : s.bytes.val.length = 64 := by simp
  apply List.ext_getElem
  · simp [sample, List.slice_length, hlen]
    omega
  · intro i hi hj
    have hi' : i < n := by simpa [sample] using hi
    have hin : i < 64 - s.at.val := by omega
    have hb : s.at.val + i < s.bytes.val.length := by omega
    simp [sample, streamView, hin, List.slice, List.getElem?_eq_getElem hb]

private theorem fill_body {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (out : Slice U8)
    (written : Usize) (valid : s.at.val ≤ 64) (active : written < Slice.len out) :
    Stream.fill_loop.body rng s out written ⦃ result =>
      ∃ s' out' end', result = .cont (s', out', end') ∧
        written.val < end'.val ∧ end'.val ≤ out.length ∧
        out'.length = out.length ∧ s'.at.val ≤ 64 ∧
        out'.val = out.val.setSlice! written.val
          (sample (streamView tape s) (end'.val - written.val)) ∧
        (∀ i, streamView tape s' i = streamView tape s (i + (end'.val - written.val))) ⦄ := by
  have hpre := prepared rng block next tape law s
  have harraylen : Slice.len (Array.to_slice s.bytes) = 64#usize := by scalar_tac
  have hready := ready_valid block next s valid
  let fresh := ready block next s
  change fresh.at.val < 64 at hready
  simp only [lift, bind_ok] at hpre
  unfold Stream.fill_loop.body
  simp only [ite_eq_left active, lift, bind_ok, harraylen, hpre]
  have hflen : Slice.len (Array.to_slice fresh.bytes) = 64#usize := by scalar_tac
  change (do
    let left ← Slice.len out - written
    let right ← Slice.len (Array.to_slice fresh.bytes) - fresh.at
    let n := core.cmp.impls.OrdUsize.min left right
    let end' ← written + n
    let (part, back) ← core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) out {start := written, «end» := end'}
    let at' ← fresh.at + n
    let chunk ← core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) fresh.bytes {start := fresh.at, «end» := at'}
    let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 part chunk
    ok (ControlFlow.cont (Stream.mk fresh.rng fresh.bytes at', back copied, end'))) ⦃ _ ⦄
  simp only [hflen]
  step as ⟨left, hleft, hleftBound⟩
  step as ⟨right, hright, hrightBound⟩
  step as ⟨end', hend⟩
  step as ⟨part, back, hpart, hpartLen, hback⟩
  step as ⟨at', hat⟩
  step as ⟨chunk, hchunk, hchunkLen⟩
  step as ⟨copied, hcopied⟩
  · omega
  · subst copied
    have hatBound : at'.val ≤ 64 := by scalar_tac
    have hcount : fresh.at.val + (end'.val - written.val) = at'.val := by scalar_tac
    have hview : streamView tape fresh = streamView tape s :=
      funext (ready_view rng block next tape law s)
    have hsamp := sample_slice tape fresh (end'.val - written.val) (by omega)
    rw [hview, hcount] at hsamp
    simp only [Array.to_slice, Slice.from_val] at hchunk
    refine ⟨⟨fresh.rng, fresh.bytes, at'⟩, back chunk, end', rfl,
      by scalar_tac, by scalar_tac, ?_, hatBound, ?_, ?_⟩
    · simp [hback, Slice.setSlice!]
    · rw [hback]
      simp [Slice.setSlice!, hchunk, ← hsamp]
    · intro i
      rw [advance_view tape fresh at' (end'.val - written.val) (by omega) (by omega)
        hcount.symm i, hview]

private theorem sample_add (tape : Nat → U8) (n m : Nat) :
    sample tape (n + m) = sample tape n ++ sample (fun i => tape (i + n)) m := by
  simp [sample, List.range_add, List.map_map, Function.comp_def, Nat.add_comm]

private theorem take_update (out chunk : List U8) (written end' : Nat)
    (hw : written ≤ end') (he : end' ≤ out.length) (hc : chunk.length = end' - written) :
    (out.setSlice! written chunk).take end' = out.take written ++ chunk := by
  have hmin : min chunk.length (out.length - written) = chunk.length := by omega
  simp only [List.setSlice!, hmin, List.take_length]
  have hlen : (out.take written ++ chunk).length = end' := by simp; omega
  rw [List.take_append]
  simp [hlen]

/-- Every output byte comes from the dependency's stream, exactly once and
in order. The remaining stream is precisely the suffix after that output. -/
theorem fill_spec {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (out : Slice U8)
    (valid : s.at.val ≤ 64) :
    Stream.fill rng s out ⦃ s' out' =>
      s'.at.val ≤ 64 ∧ out'.length = out.length ∧
      out'.val = sample (streamView tape s) out.length ∧
      (∀ i, streamView tape s' i = streamView tape s (i + out.length)) ⦄ := by
  let original := streamView tape s
  let total := out.length
  let inv : Stream R × Slice U8 × Usize → Prop := fun p =>
    p.2.1.length = total ∧ p.2.2.val ≤ total ∧ p.1.at.val ≤ 64 ∧
    p.2.1.val.take p.2.2.val = sample original p.2.2.val ∧
    (∀ i, streamView tape p.1 i = original (i + p.2.2.val))
  unfold Stream.fill Stream.fill_loop
  apply loop.spec_decr_nat (fun p => total - p.2.2.val) inv
  · rintro ⟨current, bytes, written⟩ ⟨hlen, hbound, hvalid, hprefix, hview⟩
    dsimp only at hlen hbound hvalid hprefix hview
    by_cases ha : written < Slice.len bytes
    · apply WP.spec_mono (fill_body rng block next tape law current bytes written hvalid ha)
      rintro result ⟨current', bytes', end', rfl, hprogress, hend, hlen', hvalid', hcopy, hview'⟩
      change inv (current', bytes', end') ∧ total - end'.val < total - written.val
      dsimp only [inv]
      refine ⟨⟨by omega, by omega, hvalid', ?_, ?_⟩, by omega⟩
      · rw [hcopy, take_update bytes.val _ written.val end'.val (by omega) (by omega)
          (by simp [sample])]
        rw [hprefix, funext hview, ← sample_add]
        congr 1
        omega
      · intro i
        rw [hview', hview]
        congr 1
        omega
    · unfold Stream.fill_loop.body
      simp only [ite_eq_right ha, lift, bind_ok, WP.spec_ok, WP.uncurry']
      have hw : written.val = total := by scalar_tac
      refine ⟨hvalid, hlen, ?_, ?_⟩
      · change bytes.val = sample original total
        simpa [hw, ← hlen] using hprefix
      · simpa [hw] using hview
  · exact ⟨rfl, by simp, valid, by simp [sample], by simp [original]⟩

/-- Reading two pieces gives the same concatenated bytes and the same
remaining byte stream as a single read of their combined length. -/
theorem fill_split {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R)
    (left right whole : Slice U8) (valid : s.at.val ≤ 64)
    (lengths : whole.length = left.length + right.length) :
    ∃ a first b second c all,
      Stream.fill rng s left = ok (a, first) ∧
      Stream.fill rng a right = ok (b, second) ∧
      Stream.fill rng s whole = ok (c, all) ∧ all.val = first.val ++ second.val ∧
      (∀ i, streamView tape b i = streamView tape c i) := by
  obtain ⟨⟨a, first⟩, hfirst, ha, _, hf, hview⟩ :=
    TimerProofs.value_of_spec (fill_spec rng block next tape law s left valid)
  obtain ⟨⟨b, second⟩, hsecond, _, _, hs, hv⟩ :=
    TimerProofs.value_of_spec (fill_spec rng block next tape law a right ha)
  obtain ⟨⟨c, all⟩, hall, _, _, hw, hvall⟩ :=
    TimerProofs.value_of_spec (fill_spec rng block next tape law s whole valid)
  refine ⟨a, first, b, second, c, all, hfirst, hsecond, hall, ?_, ?_⟩
  · rw [hw, hf, hs, funext hview, lengths, sample_add]
  · intro i
    rw [hv, hview, hvall, lengths]
    congr 1
    omega

def blockTape {R : Type} (block : R → Array U8 64#usize) (next : R → R)
    (r : R) (i : Nat) : U8 := (block ((next^[i / 64]) r)).val[i % 64]!

/-- Any total deterministic block generator has a byte-stream meaning;
the read theorem does not require a special crypto implementation. -/
theorem fill_blocks {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R)
    (draw : ∀ r out, out.length = 64 →
      rng.fill_bytes r out = ok (next r, Array.to_slice (block r)))
    (s : Stream R) (out : Slice U8) (valid : s.at.val ≤ 64) :
    Stream.fill rng s out ⦃ s' out' =>
      s'.at.val ≤ 64 ∧ out'.length = out.length ∧
      out'.val = sample (streamView (blockTape block next) s) out.length ∧
      (∀ i, streamView (blockTape block next) s' i =
        streamView (blockTape block next) s (i + out.length)) ⦄ := by
  apply fill_spec rng block next (blockTape block next) ?_ s out valid
  refine ⟨draw, ?_, ?_⟩
  · intro r i hi
    simp [blockTape, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  · intro r i
    simp [blockTape, Function.iterate_succ_apply]

/-- Forking consumes the next seed-sized prefix and leaves its exact suffix.
The child is exactly the stream initialized from that prefix. -/
theorem fork_spec {R : Type} (rng : rand_core.Rng R)
    (seedable : rand_core.seedable_rng.SeedableRng R (Array U8 32#usize))
    (init : Array U8 32#usize → R)
    (seedLaw : ∀ seed, seedable.from_seed seed = ok (init seed))
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (valid : s.at.val ≤ 64) :
    Stream.fork rng seedable s ⦃ child parent =>
      parent.at.val ≤ 64 ∧
      (∀ i, streamView tape parent i = streamView tape s (i + 32)) ∧
      ∃ seed : Array U8 32#usize, seed.val = sample (streamView tape s) 32 ∧
        Stream.Insts.Rand_coreSeedable_rngSeedableRngArrayU832.from_seed seedable seed =
          ok child ∧ child.rng = init seed ∧ child.at.val = 64 ⦄ := by
  unfold Stream.fork
  simp only [lift, bind_ok, Array.to_slice_mut]
  apply WP.spec_bind (fill_spec rng block next tape law s _ valid)
  rintro ⟨parent, bytes⟩ ⟨hv, hlen, hbytes, hview⟩
  let seed := Array.from_slice (Array.repeat 32#usize 0#u8) bytes
  have hlen32 : bytes.val.length = 32 := by simpa [Array.to_slice] using hlen
  have hseed : seed.val = sample (streamView tape s) 32 := by
    dsimp only [seed]
    rw [Array.from_slice_val _ _ (by simpa using hlen32)]
    simpa [Array.to_slice] using hbytes
  obtain ⟨child, hchild, hrng, hat⟩ := TimerProofs.value_of_spec
    (from_seed_spec seedable seed (init seed) (seedLaw seed))
  change (do
    let child ← Stream.Insts.Rand_coreSeedable_rngSeedableRngArrayU832.from_seed seedable seed
    ok (child, parent)) ⦃ _ ⦄
  simp only [hchild, bind_ok, WP.spec_ok, WP.uncurry']
  exact ⟨hv, by simpa [Array.to_slice] using hview, seed, hseed, hchild, hrng, hat⟩

/-- Equal remaining byte streams fork into equal children and equal remaining
parent streams. The same property applies again to every subsequent fork. -/
theorem fork_equal {R : Type} (rng : rand_core.Rng R)
    (seedable : rand_core.seedable_rng.SeedableRng R (Array U8 32#usize))
    (init : Array U8 32#usize → R)
    (seedLaw : ∀ seed, seedable.from_seed seed = ok (init seed))
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (a b : Stream R)
    (ha : a.at.val ≤ 64) (hb : b.at.val ≤ 64)
    (same : ∀ i, streamView tape a i = streamView tape b i) :
    ∃ child a' b', Stream.fork rng seedable a = ok (child, a') ∧
      Stream.fork rng seedable b = ok (child, b') ∧
      a'.at.val ≤ 64 ∧ b'.at.val ≤ 64 ∧
      (∀ i, streamView tape a' i = streamView tape b' i) := by
  obtain ⟨⟨left, a'⟩, hleft, ha', hviewa, seeda, hseeda, hchilda, _, _⟩ :=
    TimerProofs.value_of_spec (fork_spec rng seedable init seedLaw block next tape law a ha)
  obtain ⟨⟨right, b'⟩, hright, hb', hviewb, seedb, hseedb, hchildb, _, _⟩ :=
    TimerProofs.value_of_spec (fork_spec rng seedable init seedLaw block next tape law b hb)
  have hseeds : seeda = seedb := by
    apply Aeneas.Std.Array.ext
    rw [hseeda, hseedb, funext same]
  rw [hseeds, hchildb] at hchilda
  have hchildren : right = left := by simpa only [ok.injEq] using hchilda
  subst right
  exact ⟨left, a', b', hleft, hright, ha', hb', by intro i; rw [hviewa, hviewb, same]⟩

/-- A word read consumes exactly eight bytes in little-endian order. -/
theorem random_u64_spec {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (valid : s.at.val ≤ 64) :
    Stream.random_u64 rng s ⦃ value s' => s'.at.val ≤ 64 ∧
      value.val = (BitVec.fromLEBytes ((sample (streamView tape s) 8).map U8.bv)).toNat ∧
      (∀ i, streamView tape s' i = streamView tape s (i + 8)) ⦄ := by
  unfold Stream.random_u64
  simp only [lift, bind_ok, Array.to_slice_mut]
  apply WP.spec_bind (fill_spec rng block next tape law s _ valid)
  rintro ⟨s', bytes⟩ ⟨hv, hlen, hbytes, hview⟩
  simp
  refine ⟨hv, ?_, ?_⟩
  · have hlen8 : bytes.val.length = 8 := by simpa [Array.to_slice] using hlen
    have hb : bytes.val = sample (streamView tape s) 8 := by simpa [Array.to_slice] using hbytes
    simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast]
    rw [Array.from_slice_val _ _ (by simpa using hlen8), hb]
  · simpa [Array.to_slice] using hview

/-- The fallible word interface has the same byte consumption and result,
and never returns an entropy error. -/
theorem try_next_u64_spec {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (valid : s.at.val ≤ 64) :
    Stream.Insts.Rand_coreTryRngNever.try_next_u64 rng s ⦃ result s' =>
      s'.at.val ≤ 64 ∧ (∃ value, result = core.result.Result.Ok value ∧
        value.val = (BitVec.fromLEBytes ((sample (streamView tape s) 8).map U8.bv)).toNat) ∧
      (∀ i, streamView tape s' i = streamView tape s (i + 8)) ⦄ := by
  unfold Stream.Insts.Rand_coreTryRngNever.try_next_u64
  apply WP.spec_bind (random_u64_spec rng block next tape law s valid)
  rintro ⟨value, s'⟩ ⟨hv, he, hs⟩
  simp
  exact ⟨hv, he, hs⟩

/-- The four-byte interface preserves partial cached bytes and decodes them
in little-endian order, without an entropy error. -/
theorem try_next_u32_spec {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (valid : s.at.val ≤ 64) :
    Stream.Insts.Rand_coreTryRngNever.try_next_u32 rng s ⦃ result s' =>
      s'.at.val ≤ 64 ∧ (∃ value, result = core.result.Result.Ok value ∧
        value.val = (BitVec.fromLEBytes ((sample (streamView tape s) 4).map U8.bv)).toNat) ∧
      (∀ i, streamView tape s' i = streamView tape s (i + 4)) ⦄ := by
  unfold Stream.Insts.Rand_coreTryRngNever.try_next_u32
  simp only [lift, bind_ok, Array.to_slice_mut]
  apply WP.spec_bind (fill_spec rng block next tape law s _ valid)
  rintro ⟨s', bytes⟩ ⟨hv, hlen, hbytes, hview⟩
  simp
  refine ⟨hv, ?_, ?_⟩
  · have hlen4 : bytes.val.length = 4 := by simpa [Array.to_slice] using hlen
    have hb : bytes.val = sample (streamView tape s) 4 := by simpa [Array.to_slice] using hbytes
    simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast]
    rw [Array.from_slice_val _ _ (by simpa using hlen4), hb]
  · simpa [Array.to_slice] using hview

/-- The fallible fill interface fills the entire output and advances by its
length, with no entropy error. -/
theorem try_fill_bytes_spec {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (out : Slice U8)
    (valid : s.at.val ≤ 64) :
    Stream.Insts.Rand_coreTryRngNever.try_fill_bytes rng s out ⦃ result s' out' =>
      result = core.result.Result.Ok () ∧ s'.at.val ≤ 64 ∧ out'.length = out.length ∧
      out'.val = sample (streamView tape s) out.length ∧
      (∀ i, streamView tape s' i = streamView tape s (i + out.length)) ⦄ := by
  unfold Stream.Insts.Rand_coreTryRngNever.try_fill_bytes
  apply WP.spec_bind (fill_spec rng block next tape law s out valid)
  rintro ⟨s', out'⟩ hr
  simpa using hr

/-- Equality compares generator state and exactly the unread cached suffix. -/
theorem eq_spec {R : Type} [DecidableEq R] (eq : core.cmp.PartialEq R R)
    (law : ∀ a b, eq.eq a b = ok (decide (a = b))) (a b : Stream R)
    (ha : a.at.val ≤ 64) (hb : b.at.val ≤ 64) :
    Stream.Insts.CoreCmpPartialEqStream.eq eq a b ⦃ same =>
      same ↔ a.rng = b.rng ∧ a.bytes.val.drop a.at.val = b.bytes.val.drop b.at.val ⦄ := by
  unfold Stream.Insts.CoreCmpPartialEqStream.eq
  simp only [law, bind_ok]
  by_cases he : a.rng = b.rng
  · simp [he]
    step as ⟨left, hleft, hleftLen⟩
    step as ⟨right, hright, hrightLen⟩
    apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
      (by intro x y; simp [liftFun2]))
    intro same hs
    simpa [Slice.eq_iff, hleft, hright, he, Array.to_slice] using hs
  · simp [he]

private theorem rejection_spec {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (threshold : U64)
    (s : Stream R) (valid : s.at.val ≤ 64) :
    Stream.random_below_loop rng s threshold ⦃ s' value =>
      s'.at.val ≤ 64 ∧ threshold.val ≤ value.val ∧
      ∃ n, ∀ i, streamView tape s' i = streamView tape s (i + 8 * (n + 1)) ⦄div := by
  let origin := streamView tape s
  have main : ∀ current n, current.at.val ≤ 64 →
      (∀ i, streamView tape current i = origin (i + 8 * n)) →
      loop (Stream.random_below_loop.body rng threshold) current ⦃ current' value =>
        current'.at.val ≤ 64 ∧ threshold.val ≤ value.val ∧
        ∃ n, ∀ i, streamView tape current' i = origin (i + 8 * (n + 1)) ⦄div := by
    apply loop.fixpoint_induct (Stream.random_below_loop.body rng threshold) (motive := fun f =>
      ∀ current n, current.at.val ≤ 64 →
        (∀ i, streamView tape current i = origin (i + 8 * n)) →
        f current ⦃ current' value => current'.at.val ≤ 64 ∧ threshold.val ≤ value.val ∧
          ∃ n, ∀ i, streamView tape current' i = origin (i + 8 * (n + 1)) ⦄div)
    · repeat' (apply Lean.Order.admissible_pi; intro)
      exact WP.dspec_func_admissible _ _
    intro loop' ih current n hv hcurrent
    simp only
    unfold Stream.random_below_loop.body
    rw [Std.bind_assoc]
    apply WP.dspec_bind (WP.spec_dspec _ _ _ (random_u64_spec rng block next tape law current hv))
    rintro ⟨value, current'⟩ ⟨hv', _, hview⟩
    by_cases he : threshold.val ≤ value.val
    · simp [he]
      refine ⟨hv', n, ?_⟩
      intro i
      rw [hview, hcurrent]
      congr 1
      omega
    · simp [he]
      apply ih current' (n + 1) hv'
      intro i
      rw [hview, hcurrent]
      congr 1
      omega
  exact main s 0 valid (by simp [origin])

/-- A zero bound consumes nothing, without even requiring a valid cache. -/
theorem random_below_zero {R : Type} (rng : rand_core.Rng R) (s : Stream R) :
    Stream.random_below rng s 0#u64 = ok (0#u64, s) := by
  simp [Stream.random_below]

/-- Rejection sampling never returns an out-of-range result or corrupts
the cache. Termination is not asserted for an arbitrary generator. -/
theorem random_below_range {R : Type} (rng : rand_core.Rng R)
    (block : R → Array U8 64#usize) (next : R → R) (tape : R → Nat → U8)
    (law : GeneratorLaw rng block next tape) (s : Stream R) (bound : U64)
    (valid : s.at.val ≤ 64) :
    Stream.random_below rng s bound ⦃ value s' => s'.at.val ≤ 64 ∧
      (if bound = 0#u64 then value = 0#u64 ∧ s' = s else value.val < bound.val) ⦄div := by
  unfold Stream.random_below
  split_ifs with hz
  · simp [valid]
  · simp only [core.num.U64.wrapping_neg, bind_ok]
    step as ⟨threshold, hthreshold⟩
    apply WP.dspec_bind (rejection_spec rng block next tape law threshold s valid)
    rintro ⟨s', value⟩ ⟨hv, _, _⟩
    step as ⟨result, hresult⟩
    simp
    exact ⟨hv, by scalar_tac⟩

/-- The public constructor uses the supplied seed conversion and generator
initializer and starts with an exhausted cache. -/
theorem new_spec {S : Type} (into : core.convert.Into S (Array U8 32#usize))
    (seed : S) (bytes : Array U8 32#usize) (r : rand_chacha.chacha.ChaCha20Rng)
    (hi : into.into seed = ok bytes)
    (hr : rand_chacha.chacha.ChaCha20Rng.Insts.Rand_coreSeedable_rngSeedableRngArrayU832.from_seed bytes = ok r) :
    StreamChaCha20Rng.new into seed ⦃ s => s.rng = r ∧ s.at.val = 64 ⦄ := by
  unfold StreamChaCha20Rng.new
  simp only [hi, bind_ok]
  exact from_seed_spec _ bytes r hr

/-- Hashing ignores consumed cache bytes. Equal generator states and unread
suffixes produce identical hasher states, for any hasher implementation. -/
theorem hash_unread {H : Type} (hasher : core.hash.Hasher H)
    (a b : Stream rand_chacha.chacha.ChaCha20Rng) (state : H)
    (ha : a.at.val ≤ 64) (hb : b.at.val ≤ 64) (hrng : a.rng = b.rng)
    (hbytes : a.bytes.val.drop a.at.val = b.bytes.val.drop b.at.val) :
    StreamChaCha20Rng.Insts.CoreHashHash.hash hasher a state =
      StreamChaCha20Rng.Insts.CoreHashHash.hash hasher b state := by
  have readA : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a.bytes {start := a.at}
      ⦃ bytes => bytes.val = a.bytes.val.drop a.at.val ⦄ := by
    step
    simp_all [Array.to_slice]
  have readB : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) b.bytes {start := b.at}
      ⦃ bytes => bytes.val = b.bytes.val.drop b.at.val ⦄ := by
    step
    simp_all [Array.to_slice]
  obtain ⟨left, hl, hleft⟩ := TimerProofs.value_of_spec readA
  obtain ⟨right, hr, hright⟩ := TimerProofs.value_of_spec readB
  have hs : left = right := Slice.ext left right (hleft.trans (hbytes.trans hright.symm))
  unfold StreamChaCha20Rng.Insts.CoreHashHash.hash
  simp only [hl, hr, bind_ok, hrng, hs]

#print axioms fill_spec
#print axioms from_seed_spec
#print axioms fill_empty
#print axioms debug_hides_state
#print axioms fill_blocks
#print axioms fill_split
#print axioms fork_spec
#print axioms fork_equal
#print axioms random_u64_spec
#print axioms try_next_u64_spec
#print axioms try_next_u32_spec
#print axioms try_fill_bytes_spec
#print axioms eq_spec
#print axioms random_below_zero
#print axioms random_below_range
#print axioms new_spec
#print axioms hash_unread

end EntropyProofs
