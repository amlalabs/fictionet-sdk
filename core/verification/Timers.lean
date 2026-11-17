import FictionetCore
import Table
import TimersSpec
import TimersFacts

/-! # The timer table

Theorems about the Aeneas translation of `core/src/timers.rs`, one per
translated function, each for every input, and `timers_refines`: the
translated table meets `TimersSpec.RequiredRefinementAtEveryCapacity`.

A table `s` holds the list `l` of `(key, deadline)` pairs when `Holds s l`:
its count is `l.length`, at most `N`, slot `j` holds `l[j]` below the count
and is vacant above it. `l` is kept last to fire first, so the spec's list of
timers (first to fire first) is `l.reverse`.

Keys are compared through the translated `Ord::cmp`. Its law is that it is a
function of its arguments: `PureOrd inst cmp` says it returns `cmp a b` for
every pair. That `cmp` is a total order (`Std.TransCmp`, `Std.LawfulEqCmp`)
is Rust's documented `Ord` contract, which the spec takes from the caller.
-/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open TimersSpec

namespace TimersProofs

variable {K : Type} {N : Usize}

/-- A `(key, deadline)` pair as a spec timer. -/
def toTimer (e : K × Time) : Timer K := ⟨e.1, e.2.val⟩

/-- The table `s` holds `l`, last to fire first. -/
def Holds (s : timers.TimerTable K N) (l : List (K × Time)) : Prop :=
  s.len.val = l.length ∧ l.length ≤ N.val ∧ ∀ j, j < N.val → s.slots.val[j]? = some l[j]?

/-- The translated `Ord::cmp` of `inst` computes `cmp`. -/
def PureOrd (inst : core.cmp.Ord K) (cmp : K → K → Ordering) : Prop :=
  ∀ a b, inst.cmp a b = ok (cmp a b)

/-! ## Arrays -/

theorem slots_length (s : timers.TimerTable K N) : s.slots.val.length = N.val := s.slots.property

private theorem index_ok {α : Type} (a : Array α N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact h)) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.index_usize, List.getElem?_eq_getElem hl]

private theorem index_mut_ok {α : Type} (a : Array α N) (i : Usize) (h : i.val < N.val) :
    Array.index_mut_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact h), a.set i) := by
  simp [Array.index_mut_usize, index_ok a i h]

private theorem update_ok {α : Type} (a : Array α N) (i : Usize) (x : α) (h : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.update, List.getElem?_eq_getElem hl]; rfl

private theorem set_get? {α : Type} (a : Array α N) (i : Usize) (x : α) (h : i.val < N.val)
    (j : Nat) :
    (a.set i x).val[j]? = if j = i.val then some x else a.val[j]? := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  rw [Array.set_val_eq, List.getElem?_set]
  by_cases hj : j = i.val
  · subst hj; simp [h]
  · simp [hj, Ne.symm hj]

private theorem get_of_get? {α : Type} (a : Array α N) (j : Nat) (hj : j < N.val) (x : α)
    (h : a.val[j]? = some x) : a.val[j]'(by rw [a.property]; exact hj) = x := by
  have hl : j < a.val.length := by rw [a.property]; exact hj
  rw [List.getElem?_eq_getElem hl] at h
  exact Option.some.inj h

private theorem one_val : (1#usize).val = 1 := rfl

private theorem zero_val : (0#usize).val = 0 := rfl

/-! ## Holds -/

theorem slot_held {s : timers.TimerTable K N} {l : List (K × Time)} (hs : Holds s l) (j : Nat)
    (hj : j < l.length) :
    s.slots.val[j]'(by rw [slots_length]; exact Nat.lt_of_lt_of_le hj hs.2.1) = some l[j] :=
  get_of_get? s.slots j (Nat.lt_of_lt_of_le hj hs.2.1) _ (by
    rw [hs.2.2 j (Nat.lt_of_lt_of_le hj hs.2.1), List.getElem?_eq_getElem hj])

/-- A table holds one list. -/
theorem holds_unique {s : timers.TimerTable K N} {l m : List (K × Time)} (hl : Holds s l)
    (hm : Holds s m) : l = m := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < N.val
  · exact Option.some.inj ((hl.2.2 j hj).symm.trans (hm.2.2 j hj))
  · have h1 := hl.2.1
    have h2 := hm.2.1
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## One theorem per translated function -/

theorem new_spec (K : Type) (N : Usize) :
    ∃ s, timers.TimerTable.new K N = ok s ∧ Holds s [] := by
  unfold timers.TimerTable.new
  have hs := core.array.from_fn.spec N
    (timers.TimerTable.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPairKTime K N) ()
    (fun _ _ => True) (fun _ (o : Option (K × Time)) => o = none) trivial
    (fun i g _ _ => by
      simp [timers.TimerTable.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPairKTime.call_mut])
  obtain ⟨a, ha, hav⟩ := ok_of_spec hs
  refine ⟨{ slots := a, len := 0#usize }, by simp [ha], rfl, by simp, fun j hj => ?_⟩
  have hl : j < a.val.length := by rw [a.property]; exact hj
  simp [List.getElem?_eq_getElem hl, hav j hl]

theorem default_spec (K : Type) (N : Usize) :
    ∃ s, timers.TimerTable.Insts.CoreDefaultDefault.default K N = ok s ∧ Holds s [] :=
  new_spec K N

theorem len_spec (s : timers.TimerTable K N) (l : List (K × Time)) (hs : Holds s l) :
    ∃ n, timers.TimerTable.impl.len s = ok n ∧ n.val = l.length :=
  ⟨s.len, rfl, hs.1⟩

theorem is_empty_spec (s : timers.TimerTable K N) (l : List (K × Time)) (hs : Holds s l) :
    timers.TimerTable.is_empty s = ok (decide (l = [])) := by
  unfold timers.TimerTable.is_empty
  have hl := hs.1
  cases l with
  | nil =>
    have hz : s.len = 0#usize := by simp at hl; scalar_tac
    simp [hz]
  | cons x rest =>
    have hz : s.len ≠ 0#usize := by
      intro he
      have : s.len.val = 0 := by rw [he]; rfl
      simp at hl
      omega
    simp [hz]

/-- `same` is key equality. -/
theorem same_spec [DecidableEq K] {cmp : K → K → Ordering} [Std.LawfulEqCmp cmp]
    (inst : core.cmp.Ord K)
    (hc : PureOrd inst cmp) (a b : K) : timers.same inst a b = ok (decide (a = b)) := by
  unfold timers.same
  rw [hc a b]
  by_cases hab : a = b
  · subst hab
    simp [Std.ReflCmp.compare_self (cmp := cmp)]
  · have hne : cmp a b ≠ .eq := fun h => hab (Std.LawfulEqCmp.eq_of_compare h)
    cases h : cmp a b with
    | lt => simp [hab]
    | eq => exact absurd h hne
    | gt => simp [hab]

/-- `fires_before` is the spec's firing order. -/
theorem fires_before_spec {cmp : K → K → Ordering} (inst : core.cmp.Ord K)
    (hc : PureOrd inst cmp) (a : K) (ad : Time) (b : K) (bd : Time) :
    timers.fires_before inst a ad b bd =
      ok (decide (Timer.Before cmp (toTimer (a, ad)) (toTimer (b, bd)))) := by
  unfold timers.fires_before
  simp only [Timer.Before, toTimer]
  by_cases hlt : ad.val < bd.val
  · have h1 : ad < bd := (UScalar.lt_equiv _ _).mpr hlt
    simp [h1, hlt]
  · have h1 : ¬ ad < bd := fun h => hlt ((UScalar.lt_equiv _ _).mp h)
    by_cases hgt : bd.val < ad.val
    · have h2 : ad > bd := (UScalar.lt_equiv _ _).mpr hgt
      have hne : ad.val ≠ bd.val := by omega
      simp [h1, h2, hlt, hne]
    · have h2 : ¬ ad > bd := fun h => hgt ((UScalar.lt_equiv _ _).mp h)
      have heq : ad.val = bd.val := by omega
      simp only [h1, h2, ↓reduceIte, hc a b, bind_ok, heq, true_and]
      cases cmp a b <;> simp


private theorem usize_ne_zero {n : Usize} {m : Nat} (h : n.val = m + 1) : ¬ n = 0#usize := by
  intro hz
  have : n.val = 0 := by rw [hz]; rfl
  omega

private theorem usize_eq_zero {n : Usize} (h : n.val = 0) : n = 0#usize := by
  scalar_tac

/-- `next_deadline` reads the deadline of the last pair, the next to fire. -/
theorem next_deadline_spec (s : timers.TimerTable K N) (l : List (K × Time)) (hs : Holds s l) :
    timers.TimerTable.next_deadline s = ok (l.getLast?.map (·.2)) := by
  unfold timers.TimerTable.next_deadline
  have hl := hs.1
  have hle := hs.2.1
  match hm : l.length with
  | 0 =>
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hm
    subst hnil
    simp [usize_eq_zero (by rw [hl]; rfl)]
  | n + 1 =>
    rw [hm] at hl hle
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := s.len) (y := 1#usize) (by
      rw [one_val]; omega))
    rw [one_val] at hiv
    have hiN : i.val < N.val := by omega
    have hil : i.val < l.length := by omega
    have hslot := slot_held hs i.val hil
    have hlast : l.getLast? = some l[i.val] := by
      rw [List.getLast?_eq_getElem?]
      simp only [hm]
      rw [List.getElem?_eq_getElem (by omega)]
      congr 2; omega
    simp only [usize_ne_zero hl, ↓reduceIte, hi, bind_ok, index_ok s.slots i hiN, hslot, hlast,
      Option.map_some]
    rfl


/-- `pop_due` takes out the last pair, the next to fire, when its deadline is
at or before `now`; otherwise it changes nothing. -/
theorem pop_due_spec (s : timers.TimerTable K N) (l : List (K × Time)) (hs : Holds s l)
    (now : Time) :
    ∃ r s', timers.TimerTable.pop_due s now = ok (r, s') ∧
      ((∃ e, l.getLast? = some e ∧ e.2.val ≤ now.val ∧ r = some e ∧ Holds s' l.dropLast) ∨
       ((∀ e, l.getLast? = some e → now.val < e.2.val) ∧ r = none ∧ s' = s)) := by
  unfold timers.TimerTable.pop_due
  have hl := hs.1
  have hle := hs.2.1
  match hm : l.length with
  | 0 =>
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hm
    subst hnil
    simp only [usize_eq_zero (by rw [hl]; rfl), ↓reduceIte]
    exact ⟨_, _, rfl, Or.inr ⟨by simp, rfl, rfl⟩⟩
  | n + 1 =>
    rw [hm] at hl hle
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := s.len) (y := 1#usize) (by
      rw [one_val]; omega))
    rw [one_val] at hiv
    have hiN : i.val < N.val := by omega
    have hil : i.val < l.length := by omega
    have hslot := slot_held hs i.val hil
    have hlast : l.getLast? = some l[i.val] := by
      rw [List.getLast?_eq_getElem?]
      simp only [hm]
      rw [List.getElem?_eq_getElem (by omega)]
      congr 2; omega
    obtain ⟨⟨ek, ed⟩, he⟩ : ∃ e, l[i.val] = e := ⟨_, rfl⟩
    rw [he] at hslot hlast
    simp only [usize_ne_zero hl, ↓reduceIte, hi, bind_ok, index_ok s.slots i hiN, hslot]
    by_cases hdue : ed.val ≤ now.val
    · have hdue' : ed ≤ now := (UScalar.le_equiv _ _).mpr hdue
      refine ⟨some (ek, ed), { slots := s.slots.set i none, len := i }, ?_,
        Or.inl ⟨(ek, ed), hlast, hdue, rfl, ?_, ?_, fun j hj => ?_⟩⟩
      · simp [hdue, index_mut_ok s.slots i hiN, hslot, core.option.Option.take]
      · show i.val = l.dropLast.length
        simp; omega
      · simp; omega
      · rw [set_get? s.slots i none hiN, List.getElem?_dropLast]
        by_cases hji : j = i.val
        · simp [hji, hiv.1, hl, hm]
        · simp only [hji, ↓reduceIte, hs.2.2 j hj]
          by_cases hjl : j < l.length - 1
          · simp [hjl]
          · have hjn : l.length ≤ j := by omega
            simp [hjl, List.getElem?_eq_none hjn]
    · have hdue' : ¬ ed ≤ now := fun h => hdue ((UScalar.le_equiv _ _).mp h)
      refine ⟨none, s, by simp [hdue], Or.inr ⟨fun e he => ?_, rfl, rfl⟩⟩
      rw [hlast] at he
      cases he
      show now.val < ed.val
      omega

/-! ## Finding a key -/

theorem position_loop_spec [DecidableEq K] {cmp : K → K → Ordering} [Std.LawfulEqCmp cmp]
    (inst : core.cmp.Ord K) (hc : PureOrd inst cmp) (s : timers.TimerTable K N)
    (l : List (K × Time)) (hs : Holds s l) (k : K) :
    ∀ (n : Nat) (i : Usize), l.length - i.val = n → i.val ≤ l.length →
      (∀ j (hj : j < l.length), j < i.val → ¬ k = l[j].1) →
      ∃ r, timers.TimerTable.position_loop inst s k i = ok r ∧
        r.map (·.val) = l.findIdx? (fun e => decide (k = e.1)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle hbefore
    unfold timers.TimerTable.position_loop
    rw [loop]
    have hng : ¬ i < s.len := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; rw [hs.1] at this; omega
    simp only [timers.TimerTable.position_loop.body, hng, ↓reduceIte, bind_ok]
    refine ⟨none, rfl, ?_⟩
    rw [Option.map_none, eq_comm, List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simpa using hbefore j hj (by omega)
  | succ n ih =>
    intro i hn hle hbefore
    have hil : i.val < l.length := by omega
    have hlt : i < s.len := (UScalar.lt_equiv _ _).mpr (by rw [hs.1]; exact hil)
    have hiN : i.val < N.val := Nat.lt_of_lt_of_le hil hs.2.1
    unfold timers.TimerTable.position_loop
    rw [loop]
    obtain ⟨⟨ek, ed⟩, he⟩ : ∃ e, l[i.val] = e := ⟨_, rfl⟩
    have hslot := slot_held hs i.val hil
    rw [he] at hslot
    by_cases hk : k = ek
    · have hbody : timers.TimerTable.position_loop.body inst s k i = ok (.done (some i)) := by
        simp [timers.TimerTable.position_loop.body, hlt, index_ok s.slots i hiN, hslot,
          same_spec inst hc, hk]
      simp only [hbody, bind_ok]
      refine ⟨some i, rfl, ?_⟩
      rw [Option.map_some, eq_comm, List.findIdx?_eq_some_iff_getElem]
      exact ⟨hil, by simp [he, hk], fun j hj => by simpa using hbefore j (by omega) hj⟩
    · obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hi1v
      have hbody : timers.TimerTable.position_loop.body inst s k i = ok (.cont i1) := by
        simp [timers.TimerTable.position_loop.body, hlt, index_ok s.slots i hiN, hslot,
          same_spec inst hc, hk, hi1]
      simp only [hbody, bind_ok]
      have hrest := ih i1 (by omega) (by omega) (fun j hj hji => by
        by_cases hja : j = i.val
        · subst hja; rw [he]; exact hk
        · exact hbefore j hj (by omega))
      unfold timers.TimerTable.position_loop at hrest
      exact hrest

theorem position_spec [DecidableEq K] {cmp : K → K → Ordering} [Std.LawfulEqCmp cmp]
    (inst : core.cmp.Ord K) (hc : PureOrd inst cmp) (s : timers.TimerTable K N)
    (l : List (K × Time)) (hs : Holds s l) (k : K) :
    ∃ r, timers.TimerTable.position inst s k = ok r ∧
      r.map (·.val) = l.findIdx? (fun e => decide (k = e.1)) :=
  position_loop_spec inst hc s l hs k _ 0#usize rfl (by simp)
    (fun _ _ h => by simp at h)


/-! ## Removing a timer -/

/-- One step of the shifting loop: the hole takes the next slot's pair, and
the next slot becomes the hole. -/
theorem remove_loop_body_spec (a : Array (Option (K × Time)) N) (last hole : Usize)
    (hlt : hole.val < last.val) (hlast : last.val < N.val) :
    ∃ next a', timers.TimerTable.remove_loop.body last a hole = ok (.cont (a', next)) ∧
      next.val = hole.val + 1 ∧
      ∀ j, j < N.val → a'.val[j]? =
        if j = hole.val then some (a.val[hole.val + 1]'(by rw [a.property]; omega))
        else if j = hole.val + 1 then some none else a.val[j]? := by
  obtain ⟨next, hn, hnv⟩ := ok_of_spec (Usize.add_spec (x := hole) (y := 1#usize) (by scalar_tac))
  rw [one_val] at hnv
  have hnN : next.val < N.val := by omega
  have hhN : hole.val < N.val := by omega
  have hlt' : hole < last := (UScalar.lt_equiv _ _).mpr hlt
  have hhN' : hole < N := (UScalar.lt_equiv _ _).mpr hhN
  refine ⟨next, ((a.set next none).set hole ((a.set next none).val[hole.val]'(by
    rw [(a.set next none).property]; exact hhN))).set hole (a.val[next.val]'(by
    rw [a.property]; exact hnN)), ?_, hnv, fun j hj => ?_⟩
  · simp [timers.TimerTable.remove_loop.body, hlt', hn, index_mut_ok a next hnN,
      core.option.Option.take, massert, hhN', index_mut_ok (a.set next none) hole hhN,
      update_ok _ hole _ hhN]
  · have hidx : a.val[next.val]'(by rw [a.property]; exact hnN) =
        a.val[hole.val + 1]'(by rw [a.property]; omega) := by simp only [hnv]
    rw [set_get? _ hole _ hhN, set_get? _ hole _ hhN, set_get? a next none hnN, hidx]
    by_cases hjh : j = hole.val
    · simp [hjh]
    · by_cases hjn : j = hole.val + 1
      · simp [hjn, hnv]
      · simp [hjh, hjn, hnv]

theorem remove_loop_spec (l : List (K × Time)) («at» last : Usize) (hat : «at».val ≤ last.val)
    (hlast : last.val + 1 = l.length) (hlN : l.length ≤ N.val) :
    ∀ (n : Nat) (a : Array (Option (K × Time)) N) (hole : Usize), last.val - hole.val = n →
      «at».val ≤ hole.val → hole.val ≤ last.val →
      (∀ j, j < N.val → j ≠ hole.val →
        a.val[j]? = some (if j < hole.val then (l.eraseIdx «at».val)[j]? else l[j]?)) →
      ∃ a', timers.TimerTable.remove_loop a last hole = ok a' ∧
        ∀ j, j < N.val → j ≠ last.val → a'.val[j]? = some (l.eraseIdx «at».val)[j]? := by
  have hlen : (l.eraseIdx «at».val).length = last.val := by
    rw [List.length_eraseIdx]; split <;> omega
  intro n
  induction n with
  | zero =>
    intro a hole hn hah hhl hinv
    have hhole : hole.val = last.val := by omega
    unfold timers.TimerTable.remove_loop
    rw [loop]
    have hng : ¬ hole < last := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [timers.TimerTable.remove_loop.body, hng, ↓reduceIte, bind_ok]
    refine ⟨a, rfl, fun j hj hjl => ?_⟩
    rw [hinv j hj (by omega)]
    by_cases hjh : j < hole.val
    · simp [hjh]
    · simp only [hjh, ↓reduceIte]
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  | succ n ih =>
    intro a hole hn hah hhl hinv
    have hlt : hole.val < last.val := by omega
    obtain ⟨next, a', hbody, hnv, ha'⟩ := remove_loop_body_spec a last hole hlt (by omega)
    unfold timers.TimerTable.remove_loop
    rw [loop]
    simp only [hbody, bind_ok]
    have hrest := ih a' next (by omega) (by omega) (by omega) (fun j hj hjn => by
      rw [ha' j hj]
      by_cases hjh : j = hole.val
      · simp only [hjh, ↓reduceIte]
        have hnext := hinv (hole.val + 1) (by omega) (by omega)
        simp only [show ¬ hole.val + 1 < hole.val from by omega, ↓reduceIte] at hnext
        rw [get_of_get? a (hole.val + 1) (by omega) _ hnext, List.getElem?_eraseIdx]
        simp only [show ¬ hole.val < «at».val from by omega, ↓reduceIte,
          show hole.val < next.val from by omega]
      · have hjn' : j ≠ hole.val + 1 := by omega
        simp only [hjh, hjn', ↓reduceIte]
        rw [hinv j hj hjh]
        by_cases hjl : j < hole.val
        · simp [hjl, show j < next.val from by omega]
        · simp [hjl, show ¬ j < next.val from by omega])
    unfold timers.TimerTable.remove_loop at hrest
    exact hrest

/-- `remove` takes out the pair at `at` and moves the later pairs down. -/
theorem remove_spec (inst : core.cmp.Ord K) (s : timers.TimerTable K N) (l : List (K × Time))
    (hs : Holds s l) («at» : Usize) (hat : «at».val < l.length) :
    ∃ s', timers.TimerTable.remove inst s «at» = ok s' ∧ Holds s' (l.eraseIdx «at».val) := by
  unfold timers.TimerTable.remove
  have hl := hs.1
  have hle := hs.2.1
  obtain ⟨last, hla, hlav⟩ := ok_of_spec (Usize.sub_spec (x := s.len) (y := 1#usize) (by
    rw [one_val]; omega))
  rw [one_val] at hlav
  have hlastN : last.val < N.val := by omega
  have hlast' : last < N := (UScalar.lt_equiv _ _).mpr hlastN
  obtain ⟨a, hloop, ha⟩ := remove_loop_spec l «at» last (by omega) (by omega) hle _ s.slots «at»
    rfl (Nat.le_refl _) (by omega) (fun j hj _ => by
      rw [hs.2.2 j hj]
      by_cases hja : j < «at».val
      · simp [hja, List.getElem?_eraseIdx]
      · simp [hja])
  have hlen : (l.eraseIdx «at».val).length = last.val := by
    rw [List.length_eraseIdx]; split <;> omega
  let b := a.set last (a.val[last.val]'(by rw [a.property]; exact hlastN))
  refine ⟨{ slots := b.set last none, len := last }, ?_, ?_, by omega, fun j hj => ?_⟩
  · simp only [hla, bind_ok, hloop, massert, hlast', ↓reduceIte, index_mut_ok a last hlastN,
      update_ok _ last _ hlastN]
    rfl
  · show last.val = (l.eraseIdx «at».val).length
    omega
  · show (b.set last none).val[j]? = _
    rw [set_get? _ last _ hlastN, set_get? _ last _ hlastN]
    by_cases hjl : j = last.val
    · simp only [hjl, ↓reduceIte]
      rw [List.getElem?_eq_none (by omega)]
    · simp only [hjl, ↓reduceIte]
      exact ha j hj hjl


/-! ## Moving a hole and putting in a timer -/

/-- The slots `a` hold `l` with a hole at `at`: slots below it hold `l`,
slots above it hold `l` one slot up. -/
def HoleAt (l : List (K × Time)) (a : Array (Option (K × Time)) N) («at» : Nat) : Prop :=
  ∀ j, j < N.val → j ≠ «at» → a.val[j]? = some (if j < «at» then l[j]? else l[j - 1]?)

/-- Before `place`'s loop at `at`: the slots hold `l` with a hole at `at`,
and every pair from `at` on fires before the timer `e`. -/
def PlaceInv {cmp : K → K → Ordering} (l : List (K × Time)) (e : K × Time)
    (a : Array (Option (K × Time)) N) («at» : Nat) : Prop :=
  HoleAt l a «at» ∧
  ∀ m (hm : m < l.length), «at» ≤ m → Timer.Before cmp (toTimer l[m]) (toTimer e)

/-- One move of a pair from slot `src` into the hole at `dst`: the hole is
now at `src`. -/
private theorem shift_get? (a : Array (Option (K × Time)) N) (src dst : Usize)
    (hs : src.val < N.val) (hd : dst.val < N.val) (j : Nat) :
    (((a.set src none).set dst ((a.set src none).val[dst.val]'(by
      rw [(a.set src none).property]; exact hd))).set dst
      (a.val[src.val]'(by rw [a.property]; exact hs))).val[j]? =
      if j = dst.val then some (a.val[src.val]'(by rw [a.property]; exact hs))
      else if j = src.val then some none else a.val[j]? := by
  rw [set_get? _ dst _ hd, set_get? _ dst _ hd, set_get? a src none hs]
  by_cases hjd : j = dst.val
  · simp [hjd]
  · simp [hjd]

theorem place_loop_spec {cmp : K → K → Ordering} (inst : core.cmp.Ord K) (hc : PureOrd inst cmp)
    (k : K) (d : Time) (l : List (K × Time)) (hlN : l.length < N.val) :
    ∀ (n : Nat) (s : timers.TimerTable K N) («at» : Usize), «at».val = n →
      «at».val ≤ l.length → PlaceInv (cmp := cmp) l (k, d) s.slots «at».val →
      ∃ (s' : timers.TimerTable K N) (at' : Usize),
        timers.TimerTable.place_loop inst s k d «at» = ok (s', at') ∧ s'.len = s.len ∧
        at'.val ≤ l.length ∧ PlaceInv (cmp := cmp) l (k, d) s'.slots at'.val ∧
        ∀ (_h : 0 < at'.val) (h' : at'.val - 1 < l.length),
          ¬ Timer.Before cmp (toTimer l[at'.val - 1]) (toTimer (k, d)) := by
  intro n
  induction n with
  | zero =>
    intro s «at» hn hle hst
    unfold timers.TimerTable.place_loop
    rw [loop]
    have hng : ¬ «at» > 0#usize := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; rw [zero_val] at this; omega
    simp only [timers.TimerTable.place_loop.body, hng, ↓reduceIte, bind_ok]
    exact ⟨s, «at», rfl, rfl, hle, hst, fun h => by omega⟩
  | succ n ih =>
    intro s «at» hn hle hst
    have hpos : «at» > 0#usize := (UScalar.lt_equiv _ _).mpr (by rw [zero_val]; omega)
    obtain ⟨prev, hp, hpv⟩ := ok_of_spec (Usize.sub_spec (x := «at») (y := 1#usize) (by
      rw [one_val]; omega))
    rw [one_val] at hpv
    have hpl : prev.val < l.length := by omega
    have hpN : prev.val < N.val := by omega
    have hatN : «at».val < N.val := by omega
    have hatN' : «at» < N := (UScalar.lt_equiv _ _).mpr hatN
    have hslot : s.slots.val[prev.val]'(by rw [s.slots.property]; exact hpN) =
        some l[prev.val] := by
      apply get_of_get? s.slots prev.val hpN
      rw [hst.1 prev.val hpN (by omega)]
      simp [show prev.val < «at».val from by omega, List.getElem?_eq_getElem hpl]
    obtain ⟨⟨ek, ed⟩, he⟩ : ∃ e, l[prev.val] = e := ⟨_, rfl⟩
    rw [he] at hslot
    unfold timers.TimerTable.place_loop
    rw [loop]
    by_cases hb : Timer.Before cmp (toTimer (ek, ed)) (toTimer (k, d))
    · let a' := ((s.slots.set prev none).set «at» ((s.slots.set prev none).val[«at».val]'(by
        rw [(s.slots.set prev none).property]; exact hatN))).set «at»
          (s.slots.val[prev.val]'(by rw [s.slots.property]; exact hpN))
      have hbody : timers.TimerTable.place_loop.body inst k d s «at» =
          ok (.cont ({ s with slots := a' }, prev)) := by
        simp [timers.TimerTable.place_loop.body, hpos, hp, index_ok s.slots prev hpN, hslot,
          fires_before_spec inst hc, hb, index_mut_ok s.slots prev hpN, core.option.Option.take,
          massert, hatN', index_mut_ok (s.slots.set prev none) «at» hatN,
          update_ok _ «at» _ hatN, a']
      simp only [hbody, bind_ok]
      have hrest := ih { s with slots := a' } prev (by omega) (by omega) ⟨fun j hj hjp => by
          show a'.val[j]? = _
          rw [shift_get? s.slots prev «at» hpN hatN j, hslot]
          by_cases hja : j = «at».val
          · simp only [hja, ↓reduceIte, show ¬ «at».val < prev.val from by omega]
            rw [show «at».val - 1 = prev.val from by omega, List.getElem?_eq_getElem hpl, he]
          · simp only [hja, hjp, ↓reduceIte]
            rw [hst.1 j hj hja]
            by_cases hjl : j < prev.val
            · simp [hjl, show j < «at».val from by omega]
            · simp [hjl, show ¬ j < «at».val from by omega],
        fun m hm hpm => by
          by_cases hmp : m = prev.val
          · subst hmp; rw [he]; exact hb
          · exact hst.2 m hm (by omega)⟩
      obtain ⟨s', at', hrun, hlen, hrest⟩ := hrest
      unfold timers.TimerTable.place_loop at hrun
      exact ⟨s', at', hrun, hlen, hrest⟩
    · have hbody : timers.TimerTable.place_loop.body inst k d s «at» = ok (.done (s, «at»)) := by
        simp [timers.TimerTable.place_loop.body, hpos, hp, index_ok s.slots prev hpN, hslot,
          fires_before_spec inst hc, hb]
      simp only [hbody, bind_ok]
      refine ⟨s, «at», rfl, rfl, hle, hst, fun _ _ => ?_⟩
      have : «at».val - 1 = prev.val := by omega
      simp only [this, he]
      exact hb

/-- `place` puts the new timer in front of the pairs that fire before it,
moving them up one slot. -/
theorem place_spec {cmp : K → K → Ordering} (inst : core.cmp.Ord K) (hc : PureOrd inst cmp)
    (s : timers.TimerTable K N) (l : List (K × Time)) (hlN : l.length < N.val) (hole : Usize)
    (hhole : hole.val ≤ l.length) (k : K) (d : Time)
    (hst : PlaceInv (cmp := cmp) l (k, d) s.slots hole.val) :
    ∃ (s' : timers.TimerTable K N) (i : Nat),
      timers.TimerTable.place inst s hole k d = ok s' ∧ s'.len = s.len ∧ i ≤ l.length ∧
      (∀ j, j < N.val → s'.slots.val[j]? = some (l.insertIdx i (k, d))[j]?) ∧
      (∀ m (hm : m < l.length), i ≤ m → Timer.Before cmp (toTimer l[m]) (toTimer (k, d))) ∧
      ∀ (_h : 0 < i) (h' : i - 1 < l.length),
        ¬ Timer.Before cmp (toTimer l[i - 1]) (toTimer (k, d)) := by
  unfold timers.TimerTable.place
  obtain ⟨s1, «at», hloop, hlen, hatl, hst1, hstop⟩ :=
    place_loop_spec inst hc k d l hlN _ s hole rfl hhole hst
  have hatN : «at».val < N.val := by omega
  have hatN' : «at» < N := (UScalar.lt_equiv _ _).mpr hatN
  let b := s1.slots.set «at» (s1.slots.val[«at».val]'(by rw [s1.slots.property]; exact hatN))
  refine ⟨{ s1 with slots := b.set «at» (some (k, d)) }, «at».val, ?_, hlen, hatl,
    fun j hj => ?_, hst1.2, hstop⟩
  · simp [hloop, massert, hatN, index_mut_ok s1.slots «at» hatN, update_ok _ «at» _ hatN, b]
  · show (b.set «at» (some (k, d))).val[j]? = _
    rw [set_get? _ «at» _ hatN, set_get? _ «at» _ hatN, List.getElem?_insertIdx]
    by_cases hja : j = «at».val
    · simp [hja, hatl]
    · simp only [hja, ↓reduceIte, hst1.1 j hj hja]

/-- Pairs kept last to fire first: a later position fires earlier. -/
def Descending {cmp : K → K → Ordering} (l : List (K × Time)) : Prop :=
  (l.map toTimer).Pairwise (fun a b => Timer.Before cmp b a)

private theorem descending_get {cmp : K → K → Ordering} {l : List (K × Time)}
    (h : Descending (cmp := cmp) l) {i j : Nat} (hij : i < j) (hj : j < l.length) :
    Timer.Before cmp (toTimer l[j]) (toTimer (l[i]'(by omega))) := by
  have hp := List.pairwise_iff_getElem.mp h i j (by simp; omega) (by simpa using hj) hij
  simpa using hp

theorem advance_hole_loop_spec [DecidableEq K] {cmp : K → K → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] (inst : core.cmp.Ord K) (hc : PureOrd inst cmp)
    (k : K) (d : Time) (l : List (K × Time)) (hsort : Descending (cmp := cmp) l)
    (habs : ∀ e ∈ l, ¬ k = e.1) (hlN : l.length < N.val) :
    ∀ (n : Nat) (s : timers.TimerTable K N) («at» : Usize), l.length - «at».val = n →
      s.len.val = l.length + 1 → «at».val ≤ l.length → HoleAt l s.slots «at».val →
      ∃ (a : Array (Option (K × Time)) N) (len at' : Usize),
        timers.TimerTable.advance_hole_loop inst s k d «at» = ok (a, len, at') ∧ len = s.len ∧
        at'.val ≤ l.length ∧ PlaceInv (cmp := cmp) l (k, d) a at'.val := by
  intro n
  induction n with
  | zero =>
    intro s «at» hn hlen hle hsh
    have hat : «at».val = l.length := by omega
    obtain ⟨next, hnx, hnv⟩ := ok_of_spec (Usize.add_spec (x := «at») (y := 1#usize) (by
      rw [one_val]; scalar_tac))
    rw [one_val] at hnv
    have hng : ¬ next < s.len := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    unfold timers.TimerTable.advance_hole_loop
    rw [loop]
    simp only [timers.TimerTable.advance_hole_loop.body, hnx, bind_ok, hng, ↓reduceIte]
    exact ⟨s.slots, s.len, «at», rfl, rfl, hle, hsh, fun m hm h => by omega⟩
  | succ n ih =>
    intro s «at» hn hlen hle hsh
    have hal : «at».val < l.length := by omega
    obtain ⟨next, hnx, hnv⟩ := ok_of_spec (Usize.add_spec (x := «at») (y := 1#usize) (by
      rw [one_val]; scalar_tac))
    rw [one_val] at hnv
    have hltv : next.val < s.len.val := by omega
    have hnN : next.val < N.val := by omega
    have hatN : «at».val < N.val := by omega
    have hatN' : «at» < N := (UScalar.lt_equiv _ _).mpr hatN
    have hslot : s.slots.val[next.val]'(by rw [s.slots.property]; exact hnN) =
        some l[«at».val] := by
      apply get_of_get? s.slots next.val hnN
      rw [hsh next.val hnN (by omega)]
      simp [show ¬ next.val < «at».val from by omega, show next.val - 1 = «at».val from by omega,
        List.getElem?_eq_getElem hal]
    obtain ⟨⟨ek, ed⟩, he⟩ : ∃ e, l[«at».val] = e := ⟨_, rfl⟩
    rw [he] at hslot
    unfold timers.TimerTable.advance_hole_loop
    rw [loop]
    by_cases hb : Timer.Before cmp (toTimer (k, d)) (toTimer (ek, ed))
    · let a' := ((s.slots.set next none).set «at» ((s.slots.set next none).val[«at».val]'(by
        rw [(s.slots.set next none).property]; exact hatN))).set «at»
          (s.slots.val[next.val]'(by rw [s.slots.property]; exact hnN))
      have hbody : timers.TimerTable.advance_hole_loop.body inst k d s «at» =
          ok (.cont ({ s with slots := a' }, next)) := by
        simp [timers.TimerTable.advance_hole_loop.body, hnx, hltv, index_ok s.slots next hnN, hslot,
          fires_before_spec inst hc, hb, index_mut_ok s.slots next hnN, core.option.Option.take,
          massert, hatN', index_mut_ok (s.slots.set next none) «at» hatN,
          update_ok _ «at» _ hatN, a']
      simp only [hbody, bind_ok]
      have hrest := ih { s with slots := a' } next (by omega) hlen (by omega) (fun j hj hjn => by
          show a'.val[j]? = _
          rw [shift_get? s.slots next «at» hnN hatN j, hslot]
          by_cases hja : j = «at».val
          · simp only [hja, ↓reduceIte, show «at».val < next.val from by omega]
            rw [List.getElem?_eq_getElem hal, he]
          · simp only [hja, hjn, ↓reduceIte]
            rw [hsh j hj hja]
            by_cases hjl : j < «at».val
            · simp [hjl, show j < next.val from by omega]
            · simp [hjl, show ¬ j < next.val from by omega])
      obtain ⟨a, len, at', hrun, hlen', hrest⟩ := hrest
      unfold timers.TimerTable.advance_hole_loop at hrun
      exact ⟨a, len, at', hrun, hlen', hrest⟩
    · have hbody : timers.TimerTable.advance_hole_loop.body inst k d s «at» =
          ok (.done (s.slots, s.len, «at»)) := by
        simp [timers.TimerTable.advance_hole_loop.body, hnx, hltv, index_ok s.slots next hnN, hslot,
          fires_before_spec inst hc, hb]
      simp only [hbody, bind_ok]
      refine ⟨s.slots, s.len, «at», rfl, rfl, hle, hsh, fun m hm ham => ?_⟩
      have hne : k ≠ ek := fun h => habs (ek, ed) (he ▸ List.getElem_mem hal) h
      have hfirst : Timer.Before cmp (toTimer l[«at».val]) (toTimer (k, d)) := by
        rw [he]; exact Timer.before_total (by simpa [toTimer] using hne) hb
      by_cases hma : m = «at».val
      · subst hma; exact hfirst
      · exact Timer.before_trans (descending_get hsort (by omega) hm) hfirst

/-- `advance_hole` moves the hole of a rearmed key toward the next to fire, past
every pair the new timer fires before. -/
theorem advance_hole_spec [DecidableEq K] {cmp : K → K → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] (inst : core.cmp.Ord K) (hc : PureOrd inst cmp)
    (k : K) (d : Time) (l : List (K × Time)) (hsort : Descending (cmp := cmp) l)
    (habs : ∀ e ∈ l, ¬ k = e.1) (hlN : l.length < N.val) (s : timers.TimerTable K N)
    (hole : Usize) (hlen : s.len.val = l.length + 1) (hle : hole.val ≤ l.length)
    (hsh : HoleAt l s.slots hole.val) :
    ∃ (h : Usize) (s' : timers.TimerTable K N),
      timers.TimerTable.advance_hole inst s hole k d = ok (h, s') ∧ s'.len = s.len ∧
      h.val ≤ l.length ∧ PlaceInv (cmp := cmp) l (k, d) s'.slots h.val := by
  unfold timers.TimerTable.advance_hole
  obtain ⟨a, len, at', hrun, hl, hat, hst⟩ :=
    advance_hole_loop_spec inst hc k d l hsort habs hlN _ s hole rfl hlen hle hsh
  exact ⟨at', { slots := a, len := len }, by simp [hrun], hl, hat, hst⟩

/-! ## Arming, cancelling and reading a key -/

/-- The spec table a list held last to fire first stands for. -/
def tableOf (N : Usize) (l : List (K × Time)) : TimerTable K := ⟨N.val, (l.map toTimer).reverse⟩

/-- What `arm`'s result says, in the spec's terms. -/
def toArmOutcome : core.result.Result Unit K → ArmOutcome
  | .Ok _ => .armed
  | .Err _ => .full

private theorem map_insertIdx' {α β : Type} (f : α → β) (e : α) :
    ∀ (l : List α) (i : Nat), (l.insertIdx i e).map f = (l.map f).insertIdx i (f e)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | x :: rest, i + 1 => by
    rw [List.insertIdx_succ_cons, List.map_cons, List.map_cons, List.insertIdx_succ_cons,
      map_insertIdx' f e rest i]

private theorem map_eraseIdx' {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat), (l.eraseIdx i).map f = (l.map f).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: rest, i + 1 => by
    rw [List.eraseIdx_cons_succ, List.map_cons, List.map_cons, List.eraseIdx_cons_succ,
      map_eraseIdx' f rest i]

private theorem keys_nodup {cmp : K → K → Ordering} {l : List (K × Time)}
    (hv : (tableOf N l).Valid cmp) : (l.map (·.1)).Nodup := by
  have h : (((l.map toTimer).reverse).map (·.key)).Nodup := hv.2.1
  simpa [List.map_reverse, List.nodup_reverse, List.map_map, Function.comp_def, toTimer] using h

private theorem tableOf_deadline_none [DecidableEq K] {l : List (K × Time)} {k : K}
    (h : ∀ e ∈ l, ¬ k = e.1) : TimerTable.deadline (tableOf N l) k = none := by
  simp only [TimerTable.deadline, tableOf, Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx
  simp only [List.mem_reverse, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  simpa [toTimer, eq_comm] using h e he

private theorem absent_of_findIdx?_none [DecidableEq K] {l : List (K × Time)} {k : K}
    (h : l.findIdx? (fun e => decide (k = e.1)) = none) : ∀ e ∈ l, ¬ k = e.1 := by
  rw [List.findIdx?_eq_none_iff] at h
  intro e he
  simpa using h e he

/-- Inserting into a list that lacks the key is the spec's `orderedInsert`. -/
private theorem insert_ordered {cmp : K → K → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    {l : List (K × Time)} {k : K} {d : Time} {i : Nat} (hi : i ≤ l.length)
    (habs : ∀ e ∈ l, ¬ k = e.1)
    (hafter : ∀ m (hm : m < l.length), i ≤ m → Timer.Before cmp (toTimer l[m]) (toTimer (k, d)))
    (hstop : ∀ (_h : 0 < i) (h' : i - 1 < l.length),
      ¬ Timer.Before cmp (toTimer l[i - 1]) (toTimer (k, d))) :
    ((l.insertIdx i (k, d)).map toTimer).reverse =
      TimerTable.orderedInsert cmp ⟨k, d.val⟩ (l.map toTimer).reverse := by
  rw [map_insertIdx']
  apply TimerTable.reverse_insertIdx_eq_orderedInsert_reverse (by simpa using hi)
  · intro hm
    obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact habs e he (by simpa [toTimer] using hxk.symm)
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
    simp only [List.getElem_drop, List.getElem_map]
    exact hafter (i + m) (by simp at hm; omega) (by omega)
  · intro hpos
    simp only [List.getElem_map]
    exact hstop hpos (by omega)

/-- With one timer per key, the spec's `withoutKey` of the key at `at`
is erasing position `at`. -/
private theorem without_erase [DecidableEq K] {l : List (K × Time)} {«at» : Nat}
    (hat : «at» < l.length) (hn : (l.map (·.1)).Nodup) :
    TimerTable.withoutKey l[«at»].1 (l.map toTimer).reverse =
      ((l.eraseIdx «at»).map toTimer).reverse := by
  have hn' : ((l.map toTimer).map (·.key)).Nodup := by
    simpa [List.map_map, Function.comp_def, toTimer] using hn
  have hk := TimerTable.withoutKey_eq_eraseIdx (i := «at») (by simpa using hat) hn'
  simp only [List.getElem_map, toTimer] at hk
  simp only [TimerTable.withoutKey, List.filter_reverse] at hk ⊢
  rw [hk, map_eraseIdx']

/-- `arm` is the spec's `arm`; a refusal hands back the key it was given. -/
theorem arm_spec [DecidableEq K] {cmp : K → K → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (inst : core.cmp.Ord K) (hc : PureOrd inst cmp) (s : timers.TimerTable K N)
    (l : List (K × Time)) (hs : Holds s l) (hv : (tableOf N l).Valid cmp) (k : K) (d : Time) :
    ∃ r s' l', timers.TimerTable.arm inst s k d = ok (r, s') ∧ Holds s' l' ∧
      (tableOf N l', toArmOutcome r) = TimerTable.arm cmp (tableOf N l) k d.val ∧
      ∀ k', r = .Err k' → k' = k := by
  unfold timers.TimerTable.arm
  obtain ⟨p, hp, hpv⟩ := position_spec inst hc s l hs k
  have hn := keys_nodup hv
  cases p with
  | none =>
    have habs := absent_of_findIdx?_none (by simpa using hpv.symm)
    have hdl : TimerTable.deadline (tableOf N l) k = none := tableOf_deadline_none habs
    by_cases hfull : N.val ≤ l.length
    · have hge : s.len ≥ N := (UScalar.le_equiv _ _).mpr (by rw [hs.1]; exact hfull)
      refine ⟨.Err k, s, l, by simp [hp, hge], hs, ?_, fun k' h => by cases h; rfl⟩
      have harm : (TimerTable.arm cmp (tableOf N l) k d.val).2 = .full :=
        (TimerTable.arm_full_iff k d.val).mpr ⟨hdl, by simpa [tableOf] using hfull⟩
      have hu := TimerTable.arm_full_unchanged harm
      calc (tableOf N l, toArmOutcome (.Err k))
          = ((TimerTable.arm cmp (tableOf N l) k d.val).1,
              (TimerTable.arm cmp (tableOf N l) k d.val).2) := by rw [hu, harm]; rfl
        _ = _ := rfl
    · have hng : ¬ s.len ≥ N := fun h => hfull (by
        have := (UScalar.le_equiv _ _).mp h; rw [hs.1] at this; exact this)
      have hl := hs.1
      obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (Usize.add_spec (x := s.len) (y := 1#usize) (by
        rw [one_val]; scalar_tac))
      rw [one_val] at hn1v
      have hst : PlaceInv (cmp := cmp) l (k, d) s.slots s.len.val :=
        ⟨fun j hj hjn => by
          rw [hs.2.2 j hj, hl]
          by_cases hjl : j < l.length
          · simp [hjl]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
            simp [hjl],
          fun m hm hlm => by omega⟩
      obtain ⟨s', i, hins, hlen', hil, hslots, hafter, hstop⟩ :=
        place_spec inst hc { s with len := n1 } l (by omega) s.len (by omega) k d hst
      have hs' : Holds s' (l.insertIdx i (k, d)) := by
        refine ⟨?_, ?_, hslots⟩
        · rw [hlen', List.length_insertIdx_of_le_length hil]; exact hn1v.trans (by rw [hl])
        · rw [List.length_insertIdx_of_le_length hil]; omega
      refine ⟨.Ok (), s', _, by simp [hp, hng, hn1, hins], hs', ?_, fun k' h => by cases h⟩
      have hcond : ((TimerTable.deadline (tableOf N l) k).isSome ||
          decide ((tableOf N l).timers.length < (tableOf N l).capacity)) = true := by
        simp [tableOf]; omega
      simp only [TimerTable.arm, hcond, ↓reduceIte, toArmOutcome, Prod.mk.injEq, and_true]
      simp only [tableOf, TimerTable.mk.injEq, true_and]
      rw [TimerTable.withoutKey_of_absent (fun e he hek => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
        exact habs x hx (by simpa [toTimer] using hek.symm))]
      exact insert_ordered hil habs hafter hstop
  | some «at» =>
    have hfound := hpv
    rw [Option.map_some, eq_comm, List.findIdx?_eq_some_iff_getElem] at hfound
    obtain ⟨hat, hkat, _⟩ := hfound
    have hk : l[«at».val].1 = k := by simpa [eq_comm] using hkat
    have hlen1 : (l.eraseIdx «at».val).length + 1 = l.length := by
      rw [List.length_eraseIdx]; split <;> omega
    have habs1 : ∀ e ∈ l.eraseIdx «at».val, ¬ k = e.1 := by
      intro e he hke
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      rw [List.getElem_eraseIdx] at hke
      split at hke
      · have := (List.Nodup.getElem_inj_iff hn (i := j) (j := «at».val)
          (hi := by simp; omega) (hj := by simp; omega)).mp (by simp [hk, ← hke])
        omega
      · have := (List.Nodup.getElem_inj_iff hn (i := j + 1) (j := «at».val)
          (hi := by simp; omega) (hj := by simp; omega)).mp (by simp [hk, ← hke])
        omega
    have hle := hs.2.1
    have hsort : Descending (cmp := cmp) (l.eraseIdx «at».val) := by
      have h := hv.1
      simp only [tableOf, List.pairwise_reverse] at h
      unfold Descending
      rw [map_eraseIdx']
      exact h.sublist (List.eraseIdx_sublist _ _)
    have hl := hs.1
    have hsh : HoleAt (l.eraseIdx «at».val) s.slots «at».val := fun j hj hja => by
      rw [hs.2.2 j hj]
      simp only [List.getElem?_eraseIdx]
      by_cases hjl : j < «at».val
      · simp [hjl]
      · simp [hjl, show ¬ j - 1 < «at».val from by omega, show j - 1 + 1 = j from by omega]
    obtain ⟨h, s1, hadvance, hlen1', hhl, hst⟩ :=
      advance_hole_spec inst hc k d _ hsort habs1 (by omega) s
      «at» (by omega) (by omega) hsh
    obtain ⟨s', i, hins, hlen', hil, hslots, hafter, hstop⟩ :=
      place_spec inst hc s1 _ (by omega) h hhl k d hst
    have hs' : Holds s' ((l.eraseIdx «at».val).insertIdx i (k, d)) := by
      refine ⟨?_, ?_, hslots⟩
      · rw [hlen', hlen1', List.length_insertIdx_of_le_length hil, hs.1]; omega
      · rw [List.length_insertIdx_of_le_length hil]; omega
    refine ⟨.Ok (), s', _, by simp [hp, hadvance, hins], hs', ?_, fun k' h => by cases h⟩
    have hsome : (TimerTable.deadline (tableOf N l) k).isSome = true := by
      rw [Option.isSome_iff_exists]
      refine ⟨l[«at».val].2.val, (TimerTable.deadline_eq_some_iff hv k _).mpr ?_⟩
      simp only [tableOf, List.mem_reverse, List.mem_map]
      exact ⟨l[«at».val], List.getElem_mem hat, by simp [toTimer, hk]⟩
    simp only [TimerTable.arm, hsome, Bool.true_or, ↓reduceIte, toArmOutcome, Prod.mk.injEq,
      and_true]
    simp only [tableOf, TimerTable.mk.injEq, true_and]
    rw [← hk, without_erase hat hn, hk]
    exact insert_ordered hil habs1 hafter hstop

/-- `cancel` is the spec's `cancel`. -/
theorem cancel_spec [DecidableEq K] {cmp : K → K → Ordering} [Std.LawfulEqCmp cmp]
    (inst : core.cmp.Ord K) (hc : PureOrd inst cmp) (s : timers.TimerTable K N)
    (l : List (K × Time)) (hs : Holds s l) (hv : (tableOf N l).Valid cmp) (k : K) :
    ∃ s' l', timers.TimerTable.cancel inst s k = ok s' ∧ Holds s' l' ∧
      tableOf N l' = TimerTable.cancel (tableOf N l) k := by
  unfold timers.TimerTable.cancel
  obtain ⟨p, hp, hpv⟩ := position_spec inst hc s l hs k
  cases p with
  | none =>
    have habs := absent_of_findIdx?_none (by simpa using hpv.symm)
    refine ⟨s, l, by simp [hp], hs, ?_⟩
    simp only [TimerTable.cancel, tableOf, TimerTable.mk.injEq, true_and]
    rw [TimerTable.withoutKey_of_absent (fun e he hek => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
      exact habs x hx (by simpa [toTimer] using hek.symm))]
  | some «at» =>
    have hfound := hpv
    rw [Option.map_some, eq_comm, List.findIdx?_eq_some_iff_getElem] at hfound
    obtain ⟨hat, hkat, _⟩ := hfound
    have hk : l[«at».val].1 = k := by simpa [eq_comm] using hkat
    obtain ⟨s', hrem, hs'⟩ := remove_spec inst s l hs «at» hat
    refine ⟨s', _, by simp [hp, hrem], hs', ?_⟩
    simp only [TimerTable.cancel, tableOf, TimerTable.mk.injEq, true_and]
    rw [← hk, without_erase hat (keys_nodup hv)]

/-- `deadline` is the spec's `deadline`. -/
theorem deadline_spec [DecidableEq K] {cmp : K → K → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] (inst : core.cmp.Ord K) (hc : PureOrd inst cmp)
    (s : timers.TimerTable K N) (l : List (K × Time)) (hs : Holds s l)
    (hv : (tableOf N l).Valid cmp) (k : K) :
    ∃ r, timers.TimerTable.deadline inst s k = ok r ∧
      r.map (·.val) = TimerTable.deadline (tableOf N l) k := by
  unfold timers.TimerTable.deadline
  obtain ⟨p, hp, hpv⟩ := position_spec inst hc s l hs k
  cases p with
  | none =>
    have habs := absent_of_findIdx?_none (by simpa using hpv.symm)
    exact ⟨none, by simp [hp], by rw [tableOf_deadline_none habs]; rfl⟩
  | some «at» =>
    have hfound := hpv
    rw [Option.map_some, eq_comm, List.findIdx?_eq_some_iff_getElem] at hfound
    obtain ⟨hat, hkat, _⟩ := hfound
    have hk : l[«at».val].1 = k := by simpa [eq_comm] using hkat
    have hatN : «at».val < N.val := Nat.lt_of_lt_of_le hat hs.2.1
    have hslot := slot_held hs «at».val hat
    obtain ⟨⟨ek, ed⟩, he⟩ : ∃ e, l[«at».val] = e := ⟨_, rfl⟩
    rw [he] at hslot hk
    refine ⟨some ed, by simp [hp, index_ok s.slots «at» hatN, hslot], ?_⟩
    rw [Option.map_some, eq_comm, TimerTable.deadline_eq_some_iff hv]
    simp only [tableOf, List.mem_reverse, List.mem_map]
    exact ⟨(ek, ed), he ▸ List.getElem_mem hat, by simp [toTimer, ← hk]⟩


/-! ## The table as the spec's `Implementation` -/

/-- The spec table a state holds: the pairs in its slots, first to fire first. -/
def view (s : timers.TimerTable K N) : TimerTable K :=
  ⟨N.val, ((s.slots.val.filterMap id).map toTimer).reverse⟩

/-- What every state the operations produce satisfies: it holds a list that
stands for a valid spec table. -/
def Inv (cmp : K → K → Ordering) (s : timers.TimerTable K N) : Prop :=
  ∃ l, Holds s l ∧ (tableOf N l).Valid cmp

private theorem slots_eq {s : timers.TimerTable K N} {l : List (K × Time)} (hs : Holds s l) :
    s.slots.val = l.map some ++ List.replicate (N.val - l.length) none := by
  have hle := hs.2.1
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_append]
  by_cases hj : j < N.val
  · rw [hs.2.2 j hj]
    by_cases hjl : j < l.length
    · simp [hjl]
    · simp only [List.length_map, hjl, ↓reduceIte, List.getElem?_replicate]
      rw [List.getElem?_eq_none (by omega)]
      simp; omega
  · rw [List.getElem?_eq_none (by rw [slots_length]; omega)]
    simp only [List.length_map, show ¬ j < l.length from by omega, ↓reduceIte,
      List.getElem?_replicate]
    simp; omega

theorem view_eq_tableOf {s : timers.TimerTable K N} {l : List (K × Time)} (hs : Holds s l) :
    view s = tableOf N l := by
  simp [view, tableOf, slots_eq hs, List.filterMap_map]

/-- A list whose last pair is `e`, reversed, starts with `e`. -/
private theorem reverse_of_getLast? {l : List (K × Time)} {e : K × Time} (h : l.getLast? = some e) :
    (l.map toTimer).reverse = toTimer e :: (l.dropLast.map toTimer).reverse := by
  have hne : l ≠ [] := by intro hn; simp [hn] at h
  have hl : l.getLast hne = e := by
    rw [List.getLast?_eq_some_getLast hne] at h; exact Option.some.inj h
  conv => lhs; rw [← List.dropLast_concat_getLast hne]
  simp [hl]

/-- A `Result` as the spec's `Option`: `none` for any failure. -/
def toOption {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok a => some a
  | _ => none

@[simp] theorem toOption_ok {α : Type} (a : α) : toOption (ok a) = some a := by
  simp [toOption]

/-- The translated table of `N` slots as the spec's `Implementation`. -/
def implementation (inst : core.cmp.Ord K) (cmp : K → K → Ordering) (N : Usize) :
    Implementation K where
  State := timers.TimerTable K N
  Time := fictionet_core.Time
  ticks := fun (t : fictionet_core.Time) => t.val
  new := toOption (timers.TimerTable.new K N)
  arm := fun s k d =>
    (toOption (timers.TimerTable.arm inst s k d)).map fun p => (p.2, toArmOutcome p.1)
  cancel := fun s k => toOption (timers.TimerTable.cancel inst s k)
  len := fun s => (toOption (timers.TimerTable.impl.len s)).map (·.val)
  deadline := fun s k => toOption (timers.TimerTable.deadline inst s k)
  nextDeadline := fun s => toOption (timers.TimerTable.next_deadline s)
  popDue := fun s now => (toOption (timers.TimerTable.pop_due s now)).map fun p => (p.2, p.1)
  view := view
  Inv := Inv cmp

private theorem capacity_fits {n : Nat} (h : n < capacityLimit) :
    n < 2 ^ UScalarTy.Usize.numBits := by
  have h32 : 32 ≤ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> simp [*]
  rw [UScalarTy.Usize_numBits_eq]
  unfold capacityLimit at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) h32)

/-- The `usize` of a capacity a 32-bit `usize` holds. -/
def usizeOfCapacity (n : Nat) : Usize :=
  if h : n < capacityLimit then UScalar.ofNatCore n (capacity_fits h) else 0#usize

theorem usizeOfCapacity_val {n : Nat} (h : n < capacityLimit) :
    (usizeOfCapacity n).val = n := by
  simp [usizeOfCapacity, h, UScalar.ofNatCore_val_eq]

/-- The translated table, by capacity. -/
def implementationAt (inst : core.cmp.Ord K) (cmp : K → K → Ordering) (n : Nat) :
    Implementation K :=
  implementation inst cmp (usizeOfCapacity n)

private theorem refines_at [DecidableEq K] {cmp : K → K → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] (inst : core.cmp.Ord K) (hc : PureOrd inst cmp) (N : Usize) :
    RequiredRefinement cmp N.val (implementation inst cmp N) where
  ticks_injective := fun a b h => (UScalar.eq_equiv a b).mpr h
  ticks_range := fun n => by
    constructor
    · intro h
      have hb : n < 2 ^ UScalarTy.U64.numBits := by simpa [tickLimit] using h
      exact ⟨UScalar.ofNatCore n hb, UScalar.ofNatCore_val_eq hb⟩
    · rintro ⟨t, rfl⟩
      have ht : (implementation inst cmp N).ticks t = UScalar.val (ty := .U64) t := rfl
      rw [ht]
      simpa [tickLimit] using UScalar.hBounds (ty := .U64) t
  new_refines := by
    obtain ⟨s, hs1, hs2⟩ := new_spec K N
    exact ⟨s, by simp [implementation, hs1], ⟨[], hs2, TimerTable.empty_valid _⟩,
      by show view s = _; rw [view_eq_tableOf hs2]; rfl⟩
  view_valid := fun s ⟨l, hs, hv⟩ => by
    show (view s).Valid cmp ∧ (view s).capacity = N.val
    rw [view_eq_tableOf hs]
    exact ⟨hv, rfl⟩
  arm_refines := fun s k d ⟨l, hs, hv⟩ => by
    obtain ⟨r, s', l', h, hs', heq, _⟩ := arm_spec inst hc s l hs hv k d
    refine ⟨s', toArmOutcome r, by simp [implementation, h], ⟨l', hs', ?_⟩, ?_⟩
    · have hval := TimerTable.arm_valid hv k d.val
      rw [← congrArg Prod.fst heq] at hval
      exact hval
    · show (view s', toArmOutcome r) = _
      rw [view_eq_tableOf hs', heq]
      show _ = TimerTable.arm cmp (view s) k d.val
      rw [view_eq_tableOf hs]
  cancel_refines := fun s k ⟨l, hs, hv⟩ => by
    obtain ⟨s', l', h, hs', heq⟩ := cancel_spec inst hc s l hs hv k
    refine ⟨s', by simp [implementation, h], ⟨l', hs', ?_⟩, ?_⟩
    · rw [heq]; exact TimerTable.cancel_valid hv k
    · show view s' = TimerTable.cancel (view s) k
      rw [view_eq_tableOf hs', view_eq_tableOf hs, heq]
  len_refines := fun s ⟨l, hs, _⟩ => by
    obtain ⟨n, h, hn⟩ := len_spec s l hs
    show (toOption (timers.TimerTable.impl.len s)).map (·.val) = some (TimerTable.len (view s))
    rw [h, view_eq_tableOf hs]
    simp [toOption, hn, TimerTable.len, tableOf]
  deadline_refines := fun s k ⟨l, hs, hv⟩ => by
    obtain ⟨r, h, hr⟩ := deadline_spec inst hc s l hs hv k
    refine ⟨r, by simp [implementation, h], ?_⟩
    show r.map (·.val) = TimerTable.deadline (view s) k
    rw [view_eq_tableOf hs]; exact hr
  nextDeadline_refines := fun s ⟨l, hs, _⟩ => by
    refine ⟨l.getLast?.map (·.2), by simp [implementation, next_deadline_spec s l hs], ?_⟩
    show (l.getLast?.map (·.2)).map (·.val) = TimerTable.nextDeadline (view s)
    rw [view_eq_tableOf hs]
    simp [TimerTable.nextDeadline, tableOf, toTimer, Function.comp_def]
  popDue_refines := fun s now ⟨l, hs, hv⟩ => by
    obtain ⟨r, s', h, hcase⟩ := pop_due_spec s l hs now
    have hrun : (implementation inst cmp N).popDue s now = some (s', r) := by
      simp [implementation, h]
    rcases hcase with ⟨e, hlast, hdue, rfl, hs'⟩ | ⟨hnot, rfl, hss⟩
    · have hpop : TimerTable.popDue (tableOf N l) now.val =
          (tableOf N l.dropLast, some (toTimer e)) := by
        simp only [TimerTable.popDue, tableOf, reverse_of_getLast? hlast]
        simp [toTimer, hdue]
      refine ⟨s', some e, hrun, ⟨l.dropLast, hs', ?_⟩, ?_, ?_⟩
      · have hval := TimerTable.popDue_valid hv now.val
        rw [hpop] at hval
        exact hval
      · show view s' = (TimerTable.popDue (view s) now.val).1
        rw [view_eq_tableOf hs', view_eq_tableOf hs, hpop]
      · show _ = (TimerTable.popDue (view s) now.val).2
        rw [view_eq_tableOf hs, hpop]
        rfl
    · have hpop : TimerTable.popDue (tableOf N l) now.val = (tableOf N l, none) := by
        cases hl : l.getLast? with
        | none =>
          have hnil : l = [] := List.getLast?_eq_none_iff.mp hl
          subst hnil
          rfl
        | some e =>
          have hlt := hnot e hl
          simp only [TimerTable.popDue, tableOf, reverse_of_getLast? hl]
          simp [toTimer, show ¬ e.2.val ≤ now.val from by omega]
      rw [hss] at hrun
      refine ⟨s, none, hrun, ⟨l, hs, hv⟩, ?_, ?_⟩
      · show view s = (TimerTable.popDue (view s) now.val).1
        rw [view_eq_tableOf hs, hpop]
      · show _ = (TimerTable.popDue (view s) now.val).2
        rw [view_eq_tableOf hs, hpop]
        rfl

/-- The translated timer table meets the spec's obligations at every
capacity a 32-bit `usize` holds, for any key type whose `Ord` is a total
order. -/
theorem timers_refines [DecidableEq K] {cmp : K → K → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] (inst : core.cmp.Ord K) (hc : PureOrd inst cmp) :
    RequiredRefinementAtEveryCapacity cmp (implementationAt inst cmp) := by
  intro n hn
  have h := refines_at inst hc (usizeOfCapacity n)
  rw [usizeOfCapacity_val hn] at h
  exact h

#print axioms timers_refines

end TimersProofs
