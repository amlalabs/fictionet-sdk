module

@[expose] public section

/-!
# The timer table

No RFC defines the table itself. It is a Fictionet engine rule: engine state
holds fixed tables, and a full table has a defined result instead of growing
(workstream review, rule 12). The RFCs below need what it gives them.

* RFC 9293 section 3.8.1 and RFC 6298 section 5: one retransmission timer per
  connection, started, restarted and turned off (`arm`, `cancel`).
* RFC 6298 section 5, rule (5.1): "if the timer is not running" (`deadline`).
* QUIC's eligible PTO selection, loss-timer priority and anti-amplification
  restrictions belong to the RTT and QUIC specifications; eligible-space
  selection is `RttSpec.Quic.arm`. `nextDeadline` only
  selects among the deadlines its caller has already armed.
* RFC 9002 section 6.2.2.1 and Appendix A.8: a timer "set to a time in the
  past" fires at once (`popDue` at any `now` at or after the deadline).
* RFC 4861 section 7.2.2 and RFC 2131 section 4.1: retransmission timers per
  neighbor and per transaction, keyed by the caller.

Deadlines are ticks of the world clock (`Nat`); the caller picks the key type
and its order. Due timers come out in deadline order, and timers with the same
deadline in ascending key order, so a run never depends on arming order.
-/

namespace TimersSpec

/-- A pending timer: whose it is and when it is due. -/
structure Timer (K : Type) where
  key : K
  deadline : Nat
  deriving DecidableEq, Repr

section Order

variable {K : Type} (cmp : K → K → Ordering)

/-- Firing order: the earlier deadline first; on equal deadlines, the
smaller key under `cmp` first. -/
def Timer.Before (a b : Timer K) : Prop :=
  a.deadline < b.deadline ∨ (a.deadline = b.deadline ∧ cmp a.key b.key = .lt)

instance (a b : Timer K) : Decidable (Timer.Before cmp a b) := by
  unfold Timer.Before; exact inferInstance

end Order

/-- A timer table with a fixed capacity. `timers` lists the pending timers
in firing order. -/
structure TimerTable (K : Type) where
  capacity : Nat
  timers : List (Timer K)
  deriving DecidableEq, Repr

/-- The result of arming a timer. -/
inductive ArmOutcome where
  /-- The key now has the new deadline. -/
  | armed
  /-- The key had no deadline and the table holds `capacity` timers. The
  table is unchanged. -/
  | full
  deriving DecidableEq, Repr

namespace TimerTable

section Operations

variable {K : Type} (cmp : K → K → Ordering)

/-- What a table may hold: timers in strict firing order, at most one per
key, no more than the capacity. -/
def Valid (t : TimerTable K) : Prop :=
  t.timers.Pairwise (Timer.Before cmp) ∧ (t.timers.map (·.key)).Nodup ∧
    t.timers.length ≤ t.capacity

/-- A table with no timers. -/
def empty (capacity : Nat) : TimerTable K := ⟨capacity, []⟩

variable [DecidableEq K]

/-- The deadline of `k`, or `none` when `k` has no timer. -/
def deadline (t : TimerTable K) (k : K) : Option Nat :=
  (t.timers.find? (fun e => decide (e.key = k))).map (·.deadline)

/-- The timers other than `k`'s. -/
def withoutKey (k : K) (l : List (Timer K)) : List (Timer K) :=
  l.filter (fun e => decide (e.key ≠ k))

/-- Put `e` before the first timer it fires before. -/
def orderedInsert (e : Timer K) : List (Timer K) → List (Timer K)
  | [] => [e]
  | x :: xs => if Timer.Before cmp e x then e :: x :: xs else x :: orderedInsert e xs

/-- Set `k`'s deadline to `d`, replacing any deadline it had. A key with a
timer can always be rearmed. A new key in a full table gives `full` and
leaves the table as it was. -/
def arm (t : TimerTable K) (k : K) (d : Nat) : TimerTable K × ArmOutcome :=
  if (deadline t k).isSome || decide (t.timers.length < t.capacity) then
    ({ t with timers := orderedInsert cmp ⟨k, d⟩ (withoutKey k t.timers) }, .armed)
  else (t, .full)

/-- Remove `k`'s timer, if it has one. -/
def cancel (t : TimerTable K) (k : K) : TimerTable K :=
  { t with timers := withoutKey k t.timers }

/-- The earliest deadline, or `none` when no timer is pending. -/
def nextDeadline (t : TimerTable K) : Option Nat := t.timers.head?.map (·.deadline)

/-- Remove and return the first timer in firing order when its deadline is
at or before `now`. Otherwise return `none` and leave the table as it was.
The clock may go either way between calls; only `now` matters. -/
def popDue (t : TimerTable K) (now : Nat) : TimerTable K × Option (Timer K) :=
  match t.timers with
  | e :: rest => if e.deadline ≤ now then ({ t with timers := rest }, some e) else (t, none)
  | [] => (t, none)

/-- How many timers are pending. -/
def len (t : TimerTable K) : Nat := t.timers.length

end Operations

end TimerTable

/-! ## Facts about the table

Keys are ordered by a lawful total order: `Std.TransCmp` and
`Std.LawfulEqCmp`, the laws of Rust's `Ord`. -/

section Facts

variable {K : Type} {cmp : K → K → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

namespace Timer

omit [Std.TransCmp cmp] in
theorem before_irrefl (a : Timer K) : ¬ Timer.Before cmp a a := by
  intro h
  rcases h with h | ⟨_, h⟩
  · exact Nat.lt_irrefl _ h
  · rw [Std.ReflCmp.compare_self (cmp := cmp)] at h; cases h

omit [Std.LawfulEqCmp cmp] in
theorem before_trans {a b c : Timer K} (hab : Timer.Before cmp a b)
    (hbc : Timer.Before cmp b c) : Timer.Before cmp a c := by
  rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
  · exact .inl (Nat.lt_trans h1 h2)
  · exact .inl (e2 ▸ h1)
  · exact .inl (e1 ▸ h2)
  · exact .inr ⟨e1.trans e2, Std.TransCmp.lt_trans h1 h2⟩

theorem before_asymm {a b : Timer K} (hab : Timer.Before cmp a b) :
    ¬ Timer.Before cmp b a := fun hba => before_irrefl a (before_trans hab hba)

theorem before_total {a b : Timer K} (keys : a.key ≠ b.key)
    (h : ¬ Timer.Before cmp a b) : Timer.Before cmp b a := by
  unfold Timer.Before at h ⊢
  have hd : b.deadline ≤ a.deadline := Nat.le_of_not_lt (fun x => h (.inl x))
  rcases Nat.lt_or_eq_of_le hd with hlt | heq
  · exact .inl hlt
  · refine .inr ⟨heq, ?_⟩
    have hne : cmp a.key b.key ≠ .lt := fun x => h (.inr ⟨heq.symm, x⟩)
    have hneq : cmp a.key b.key ≠ .eq := fun x => keys (Std.LawfulEqCmp.eq_of_compare x)
    have hgt : cmp a.key b.key = .gt := by
      cases hc : cmp a.key b.key
      · exact absurd hc hne
      · exact absurd hc hneq
      · rfl
    exact Std.OrientedCmp.gt_iff_lt.mp hgt

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem deadline_le_of_before {a b : Timer K} (h : Timer.Before cmp a b) :
    a.deadline ≤ b.deadline := by
  rcases h with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h

end Timer

namespace TimerTable

variable [DecidableEq K]

theorem mem_withoutKey {k : K} {l : List (Timer K)} {e : Timer K} :
    e ∈ withoutKey k l ↔ e ∈ l ∧ e.key ≠ k := by
  simp [withoutKey]

theorem withoutKey_sublist (k : K) (l : List (Timer K)) : (withoutKey k l).Sublist l :=
  List.filter_sublist

theorem withoutKey_of_absent {k : K} {l : List (Timer K)} (h : ∀ e ∈ l, e.key ≠ k) :
    withoutKey k l = l := by
  unfold withoutKey
  rw [List.filter_eq_self]
  intro e he
  simpa using h e he

theorem length_withoutKey {k : K} {l : List (Timer K)} {d : Nat} (hm : ⟨k, d⟩ ∈ l)
    (hn : (l.map (·.key)).Nodup) : (withoutKey k l).length + 1 = l.length := by
  induction l with
  | nil => cases hm
  | cons y ys ih =>
    have hn' : (ys.map (·.key)).Nodup := (List.nodup_cons.mp (by simpa using hn)).2
    have hy : y.key ∉ ys.map (·.key) := (List.nodup_cons.mp (by simpa using hn)).1
    by_cases hk : y.key = k
    · have habs : ∀ e ∈ ys, e.key ≠ k := by
        intro e he hek
        exact hy (List.mem_map.mpr ⟨e, he, hek.trans hk.symm⟩)
      have : withoutKey k (y :: ys) = withoutKey k ys := by
        simp [withoutKey, hk]
      rw [this, withoutKey_of_absent habs]
      simp
    · have hm' : (⟨k, d⟩ : Timer K) ∈ ys := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd (by rw [← h]) hk
        · exact h
      have : withoutKey k (y :: ys) = y :: withoutKey k ys := by
        simp [withoutKey, hk]
      rw [this, List.length_cons, ih hm' hn', List.length_cons]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [DecidableEq K] in
theorem orderedInsert_perm (e : Timer K) (l : List (Timer K)) : (orderedInsert cmp e l).Perm (e :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold orderedInsert
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap e x xs)

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [DecidableEq K] in
theorem mem_orderedInsert {e x : Timer K} {l : List (Timer K)} :
    x ∈ orderedInsert cmp e l ↔ x = e ∨ x ∈ l := by
  rw [(orderedInsert_perm e l).mem_iff]; simp

omit [DecidableEq K] in
theorem pairwise_orderedInsert {e : Timer K} {l : List (Timer K)}
    (hp : l.Pairwise (Timer.Before cmp)) (hk : e.key ∉ l.map (·.key)) :
    (orderedInsert cmp e l).Pairwise (Timer.Before cmp) := by
  induction l with
  | nil => simp [orderedInsert]
  | cons x xs ih =>
    have hx : ∀ y ∈ xs, Timer.Before cmp x y := (List.pairwise_cons.mp hp).1
    have hxs : xs.Pairwise (Timer.Before cmp) := (List.pairwise_cons.mp hp).2
    have hne : e.key ≠ x.key := fun h => hk (List.mem_map.mpr ⟨x, List.mem_cons_self, h.symm⟩)
    have hk' : e.key ∉ xs.map (·.key) := fun h => hk (List.mem_cons_of_mem _ h)
    unfold orderedInsert
    split
    · rename_i hb
      refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact h ▸ hb
      · exact Timer.before_trans hb (hx y h)
    · rename_i hb
      refine List.pairwise_cons.mpr ⟨?_, ih hxs hk'⟩
      intro y hy
      rcases mem_orderedInsert.mp hy with h | h
      · exact h ▸ Timer.before_total hne hb
      · exact hx y h

theorem find?_deadline_eq_some_iff {l : List (Timer K)} (hn : (l.map (·.key)).Nodup) (k : K) (d : Nat) :
    (l.find? (fun e => decide (e.key = k))).map (·.deadline) = some d ↔ ⟨k, d⟩ ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hn' : (xs.map (·.key)).Nodup := (List.nodup_cons.mp (by simpa using hn)).2
    have hx : x.key ∉ xs.map (·.key) := (List.nodup_cons.mp (by simpa using hn)).1
    by_cases hk : x.key = k
    · simp only [List.find?_cons, hk, decide_true, Option.map_some, Option.some.injEq,
        List.mem_cons]
      constructor
      · intro h
        exact .inl (by cases x; simp_all)
      · intro h
        rcases h with h | h
        · rw [← h]
        · exact absurd (List.mem_map.mpr ⟨_, h, hk.symm⟩) hx
    · simp only [List.find?_cons, hk, decide_false, List.mem_cons]
      rw [ih hn']
      constructor
      · exact .inr
      · intro h
        rcases h with h | h
        · exact absurd (by rw [← h]) hk
        · exact h

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem deadline_eq_some_iff {t : TimerTable K} (hv : t.Valid cmp) (k : K) (d : Nat) :
    deadline t k = some d ↔ ⟨k, d⟩ ∈ t.timers :=
  find?_deadline_eq_some_iff hv.2.1 k d

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem mem_iff_deadline {t : TimerTable K} (hv : t.Valid cmp) (e : Timer K) :
    e ∈ t.timers ↔ deadline t e.key = some e.deadline := by
  rw [deadline_eq_some_iff hv]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [DecidableEq K] in
theorem empty_valid (capacity : Nat) : (empty capacity : TimerTable K).Valid cmp := by
  simp [empty, TimerTable.Valid]

theorem deadline_empty (capacity : Nat) (k : K) : deadline (empty capacity) k = none := by
  simp [deadline, empty]

omit [DecidableEq K] in
/-- Sorted lists with the same members are equal. -/
theorem eq_of_sorted {l₁ l₂ : List (Timer K)} (h₁ : l₁.Pairwise (Timer.Before cmp))
    (h₂ : l₂.Pairwise (Timer.Before cmp)) (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((h b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((h a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      have ha : ∀ y ∈ as, Timer.Before cmp a y := (List.pairwise_cons.mp h₁).1
      have hb : ∀ y ∈ bs, Timer.Before cmp b y := (List.pairwise_cons.mp h₂).1
      have hab : a = b := by
        rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with e | e
        · exact e
        · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with e' | e'
          · exact e'.symm
          · exact absurd (ha b e') (Timer.before_asymm (hb a e))
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 (fun x => ?_)
      constructor
      · intro hx
        rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx)) with e | e
        · exact absurd (e ▸ ha x hx) (Timer.before_irrefl a)
        · exact e
      · intro hx
        rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx)) with e | e
        · exact absurd (e ▸ hb x hx) (Timer.before_irrefl a)
        · exact e

/-- A valid table is determined by its capacity and its deadlines: the
order of `timers` carries no information of its own. -/
theorem ext_of_valid {t u : TimerTable K} (ht : t.Valid cmp) (hu : u.Valid cmp)
    (hc : t.capacity = u.capacity) (hd : ∀ k, deadline t k = deadline u k) : t = u := by
  have he : t.timers = u.timers := by
    refine eq_of_sorted ht.1 hu.1 (fun x => ?_)
    rw [mem_iff_deadline ht, mem_iff_deadline hu, hd]
  cases t; cases u; simp_all

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem withoutKey_sorted_nodup {k : K} {l : List (Timer K)} (hp : l.Pairwise (Timer.Before cmp))
    (hn : (l.map (·.key)).Nodup) :
    (withoutKey k l).Pairwise (Timer.Before cmp) ∧ ((withoutKey k l).map (·.key)).Nodup :=
  ⟨hp.sublist (withoutKey_sublist k l), hn.sublist ((withoutKey_sublist k l).map _)⟩

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem cancel_valid {t : TimerTable K} (hv : t.Valid cmp) (k : K) : (cancel t k).Valid cmp :=
  ⟨(withoutKey_sorted_nodup hv.1 hv.2.1).1, (withoutKey_sorted_nodup hv.1 hv.2.1).2,
    Nat.le_trans (withoutKey_sublist k t.timers).length_le hv.2.2⟩

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem arm_full_iff {t : TimerTable K} (k : K) (d : Nat) :
    (arm cmp t k d).2 = .full ↔ deadline t k = none ∧ t.capacity ≤ t.timers.length := by
  unfold arm
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and, Nat.not_le]
    intro hn
    simpa [hn] using h
  · rename_i h
    simp only [true_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Option.not_isSome_iff_eq_none,
      Nat.not_lt] at h
    exact h

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem arm_full_unchanged {t : TimerTable K} {k : K} {d : Nat} (h : (arm cmp t k d).2 = .full) :
    (arm cmp t k d).1 = t := by
  unfold arm at h ⊢
  split
  · rename_i hc; simp [hc] at h
  · rfl

theorem arm_valid {t : TimerTable K} (hv : t.Valid cmp) (k : K) (d : Nat) :
    (arm cmp t k d).1.Valid cmp := by
  unfold arm
  split
  · rename_i h
    have hw := withoutKey_sorted_nodup (k := k) hv.1 hv.2.1
    have habs : (⟨k, d⟩ : Timer K).key ∉ (withoutKey k t.timers).map (·.key) := by
      intro hm
      obtain ⟨e, he, hek⟩ := List.mem_map.mp hm
      exact (mem_withoutKey.mp he).2 hek
    refine ⟨pairwise_orderedInsert hw.1 habs, ?_, ?_⟩
    · rw [((orderedInsert_perm _ _).map (·.key)).nodup_iff]
      exact List.nodup_cons.mpr ⟨habs, hw.2⟩
    · show (orderedInsert cmp ⟨k, d⟩ (withoutKey k t.timers)).length ≤ t.capacity
      rw [(orderedInsert_perm _ _).length_eq, List.length_cons]
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
        rw [length_withoutKey ((deadline_eq_some_iff hv k x).mp hx) hv.2.1]
        exact hv.2.2
      · have hl := (withoutKey_sublist k t.timers).length_le
        exact Nat.le_trans (Nat.succ_le_succ hl) (of_decide_eq_true h)
  · exact hv

theorem deadline_arm {t : TimerTable K} (hv : t.Valid cmp) {k : K} {d : Nat}
    (h : (arm cmp t k d).2 = .armed) (j : K) :
    deadline (arm cmp t k d).1 j = if j = k then some d else deadline t j := by
  have hv' := arm_valid hv k d
  apply Option.ext
  intro x
  rw [deadline_eq_some_iff hv']
  have he : (arm cmp t k d).1.timers = orderedInsert cmp ⟨k, d⟩ (withoutKey k t.timers) := by
    unfold arm at h ⊢
    split
    · rfl
    · rename_i hc; simp [hc] at h
  rw [he, mem_orderedInsert, mem_withoutKey]
  by_cases hj : j = k
  · subst hj
    simp only [↓reduceIte, Option.some.injEq, Timer.mk.injEq, true_and, ne_eq, not_true_eq_false,
      and_false, or_false]
    exact eq_comm
  · simp only [hj, ↓reduceIte]; rw [deadline_eq_some_iff hv]
    simp [hj]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem deadline_cancel {t : TimerTable K} (hv : t.Valid cmp) (k j : K) :
    deadline (cancel t k) j = if j = k then none else deadline t j := by
  apply Option.ext
  intro x
  rw [deadline_eq_some_iff (cancel_valid hv k)]
  show (⟨j, x⟩ : Timer K) ∈ withoutKey k t.timers ↔ _
  rw [mem_withoutKey]
  by_cases hj : j = k
  · simp [hj]
  · simp only [hj, ↓reduceIte]; rw [deadline_eq_some_iff hv]; simp [hj]

omit [DecidableEq K] in
theorem nextDeadline_eq_none_iff (t : TimerTable K) : nextDeadline t = none ↔ t.timers = [] := by
  unfold nextDeadline; cases t.timers <;> simp

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [DecidableEq K] in
/-- `nextDeadline` is the least pending deadline. -/
theorem nextDeadline_eq_some_iff {t : TimerTable K} (hv : t.Valid cmp) (m : Nat) :
    nextDeadline t = some m ↔ (∃ e ∈ t.timers, e.deadline = m) ∧ ∀ e ∈ t.timers, m ≤ e.deadline := by
  unfold nextDeadline
  have hp := hv.1
  revert hp
  cases t.timers with
  | nil => simp
  | cons a as =>
    intro hp
    have ha : ∀ y ∈ as, Timer.Before cmp a y := (List.pairwise_cons.mp hp).1
    simp only [List.head?_cons, Option.map_some, Option.some.injEq, List.mem_cons,
      exists_eq_or_imp, forall_eq_or_imp]
    constructor
    · intro h
      subst h
      exact ⟨.inl rfl, Nat.le_refl _, fun y hy => Timer.deadline_le_of_before (ha y hy)⟩
    · intro ⟨hex, hle, hall⟩
      rcases hex with h | ⟨y, hy, h⟩
      · exact h
      · exact Nat.le_antisymm (h ▸ Timer.deadline_le_of_before (ha y hy)) hle

omit [DecidableEq K] in
theorem popDue_some {t t' : TimerTable K} {now : Nat} {e : Timer K}
    (h : popDue t now = (t', some e)) :
    t.timers = e :: t'.timers ∧ e.deadline ≤ now ∧ t'.capacity = t.capacity := by
  unfold popDue at h
  split at h
  · rename_i a rest hl
    split at h
    · rename_i hle
      cases h
      exact ⟨hl, hle, rfl⟩
    · cases h
  · cases h

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [DecidableEq K] in
/-- The timer `popDue` returns fires before every timer left. -/
theorem popDue_first {t t' : TimerTable K} (hv : t.Valid cmp) {now : Nat} {e : Timer K}
    (h : popDue t now = (t', some e)) : ∀ e' ∈ t'.timers, Timer.Before cmp e e' := by
  have ⟨hl, _, _⟩ := popDue_some h
  have hp := hv.1
  rw [hl] at hp
  exact (List.pairwise_cons.mp hp).1

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [DecidableEq K] in
theorem popDue_none {t t' : TimerTable K} (hv : t.Valid cmp) {now : Nat}
    (h : popDue t now = (t', none)) : t' = t ∧ ∀ e ∈ t.timers, now < e.deadline := by
  have hp := hv.1
  unfold popDue at h
  split at h
  · rename_i a rest hl
    split at h
    · cases h
    · rename_i hgt
      cases h
      refine ⟨rfl, fun e he => ?_⟩
      rw [hl] at hp he
      have ha := (List.pairwise_cons.mp hp).1
      rcases List.mem_cons.mp he with he | he
      · exact he ▸ Nat.lt_of_not_le hgt
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le hgt) (Timer.deadline_le_of_before (ha e he))
  · rename_i hl
    cases h
    exact ⟨rfl, by simp [hl]⟩

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [DecidableEq K] in
theorem popDue_valid {t : TimerTable K} (hv : t.Valid cmp) (now : Nat) :
    (popDue t now).1.Valid cmp := by
  unfold popDue
  split
  · rename_i a rest hl
    split
    · have hp := hv.1
      have hn := hv.2.1
      have hc := hv.2.2
      rw [hl] at hp hn hc
      exact ⟨(List.pairwise_cons.mp hp).2, (List.nodup_cons.mp (by simpa using hn)).2,
        Nat.le_trans (Nat.le_succ _) hc⟩
    · exact hv
  · exact hv

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- The popped timer is gone, and every other deadline is unchanged. -/
theorem deadline_popDue {t t' : TimerTable K} (hv : t.Valid cmp) {now : Nat} {e : Timer K}
    (h : popDue t now = (t', some e)) (j : K) :
    deadline t' j = if j = e.key then none else deadline t j := by
  have ⟨hl, _, hc⟩ := popDue_some h
  have hv' : t'.Valid cmp := by
    have := popDue_valid hv now; rw [h] at this; exact this
  apply Option.ext
  intro x
  rw [deadline_eq_some_iff hv']
  have hn := hv.2.1
  rw [hl] at hn
  have hx : e.key ∉ t'.timers.map (·.key) := (List.nodup_cons.mp (by simpa using hn)).1
  by_cases hj : j = e.key
  · subst hj
    simp only [↓reduceIte, reduceCtorEq, iff_false]
    intro hm
    exact hx (List.mem_map.mpr ⟨_, hm, rfl⟩)
  · simp only [hj, ↓reduceIte]; rw [deadline_eq_some_iff hv, hl, List.mem_cons]
    constructor
    · exact .inr
    · intro hm
      rcases hm with hm | hm
      · exact absurd (by rw [← hm]) hj
      · exact hm

end TimerTable

end Facts

end TimersSpec
