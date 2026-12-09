module
public import FictionetCore
public import LayerOnTime
@[expose] public section

/-! # The per-deadline deferral form: the runs it must refuse

Test lemmas over the real `Rfc`, `Rfc.Recoverable`, `OnTimeAt` and
`Rfc.Worth`. A deferral is an event of the deferring layer's own RFC log:
the layer below answered "later" for a request `q` at time `c`. The
protocol's RFC spec reads it as moving the deadline of the outputs that ask
`q` from `c` to `c + 1`, and nothing else. A deferral takes the layer
below's answer, so it is not this side's own event and `Rfc.Recoverable`
does not let a log be finished by deferrals: every on-time statement keeps
its strength: zero
missed deadlines, the deadlines being the ones the deferrals the run made
moved.

`toy` is an RFC spec with three duties, each an output asking request `q`
by a deadline; the lemmas below are the runs the form must refuse, and the
one it must accept. -/

open Aeneas Aeneas.Std Result

namespace Machines
namespace Calls
namespace DeferralRuns

/-! ## A toy spec: three duties -/

/-- An output asking request `q`, made at `t`; or the layer below's "later"
for `q` at `c`. -/
inductive Toy where
  | send (q t : Nat)
  | later (q c : Nat)
  deriving DecidableEq

/-- Each request's output is due by: request 0 and 1 at 0, request 2 at 10
(a retransmission due later, say). -/
def due0 : Nat → Nat
  | 2 => 10
  | _ => 0

/-- The deadline of request `q`'s output after the log: a deferral of `q`
at its current deadline moves it one tick; any other deferral moves
nothing. -/
def deadline (moves : Bool) (l : List Toy) (q : Nat) : Nat :=
  l.foldl (fun d e => match e with
    | .later q' c => if (q' = q ∨ moves) ∧ c = d then c + 1 else d
    | .send _ _ => d) (due0 q)

/-- The spec: `moves := false` is the design's (a deferral moves only the
deadline of the request it was for); `moves := true` is a wrong spec whose
deferral moves every request's deadline. -/
def toy (moves : Bool) : Rfc Toy Unit Unit Unit Unit where
  Allowed _ := True
  Finished l := ∀ q, q ≤ 2 → ∃ t, Toy.send q t ∈ l ∧ t ≤ deadline moves l q
  below
    | .send _ _ => []
    | .later _ _ => [()]
  above _ := []
  up _ := []
  down _ := []
  time
    | .send _ t => some t
    | .later _ c => some c
  Defers e := ∃ q c, e = .later q c
  Waits d e := ∃ q c t, d = .later q c ∧ e = .send q t

theorem deadline_append (m : Bool) (l l' : List Toy) (q : Nat) (h : ∀ q' c, Toy.later q' c ∉ l') :
    deadline m (l ++ l') q = deadline m l q := by
  unfold deadline
  rw [List.foldl_append]
  generalize List.foldl _ (due0 q) l = d
  induction l' generalizing d with
  | nil => rfl
  | cons e l' ih =>
    cases e with
    | send q' t => exact ih (fun q'' c hm => h q'' c (List.mem_cons_of_mem _ hm)) d
    | later q' c => exact absurd List.mem_cons_self (h q' c)

/-- A send by an extension from `T` is at `T` or later. -/
theorem ext_late {m : Bool} {ext : List Toy} {T : Nat} (fr : (toy m).From T ext) {q t : Nat}
    (hm : Toy.send q t ∈ ext) : T ≤ t :=
  fr _ hm t rfl

/-- A deferral takes the layer below's answer: it is not this side's own
event. -/
theorem later_not_own {m : Bool} (q c : Nat) : ¬ (toy m).Own (.later q c) :=
  fun own => by simp [Rfc.Own, toy] at own

theorem own_no_later {m : Bool} {ext : List Toy}
    (own : ∀ e ∈ ext, (toy m).Own e) : ∀ q c, Toy.later q c ∉ ext :=
  fun q c hm => later_not_own q c (own _ hm)

/-- A duty whose deadline after `l` is before `T`, and which `l` did not
meet, cannot be met from `T`. -/
theorem missed {m : Bool} {l : List Toy} {q T : Nat} (hq : q ≤ 2)
    (before : deadline m l q < T) (unmet : ∀ t, Toy.send q t ∈ l → deadline m l q < t) :
    ¬ (toy m).Recoverable l T := by
  rintro ⟨ext, own, fr, fin⟩
  obtain ⟨t, hm, le⟩ := fin q hq
  rw [deadline_append m l ext q (own_no_later own)] at le
  rcases List.mem_append.mp hm with hm | hm
  · exact absurd le (Nat.not_le.mpr (unmet t hm))
  · have := ext_late fr hm
    omega

/-! ## The runs -/

/-- The design's own case, positive: request 0's output, due at 0, is
deferred at 0 and made at 1; the others on time. On time at 1, and at 10
once the last duty is met. -/
theorem deferred_then_made :
    (toy false).Recoverable [.send 1 0, .later 0 0] 1 ∧
      OnTimeAt (toy false) [.send 1 0, .later 0 0, .send 0 1, .send 2 10] 10 := by
  refine ⟨⟨[.send 0 1, .send 2 10], ?_, ?_, ?_⟩, ⟨?_, [], ?_, ?_, ?_⟩⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro e he t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [toy] at ht <;> omega
  · intro q hq
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
      simp [deadline, due0]
  · simp [toy, Rfc.latest]
  · intro e he; simp at he
  · intro e he; simp at he
  · intro q hq
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
      simp [deadline, due0]

/-- The adversarial check's break: one deferral at
0, then the part misses the unrelated duty at 10. Refused at every
`T > 10`: the deferral moved only request 0's deadline. -/
theorem break_refused (T : Nat) (hT : 10 < T) :
    ¬ OnTimeAt (toy false) [.send 1 0, .later 0 0, .send 0 1] T := by
  rintro ⟨-, hrec⟩
  refine missed (q := 2) (by decide) ?_ ?_ hrec
  · simp [deadline, due0]; omega
  · intro t ht; simp at ht

/-- An output asking another request, due at the deferral's time and not
made, is late right after it: one deferral excuses only the outputs that
wait on it. -/
theorem other_request_refused : ¬ (toy false).Recoverable [.later 0 0] 1 := by
  refine missed (q := 1) (by decide) ?_ ?_
  · simp [deadline, due0]
  · intro t ht; simp at ht

/-- The excuse ends: deferred at 0, request 0's output must be made at 1;
not made at 1, the log is late from 2. -/
theorem excuse_ends : ¬ (toy false).Recoverable [.send 1 0, .later 0 0] 2 := by
  refine missed (q := 0) (by decide) ?_ ?_
  · simp [deadline, due0]
  · intro t ht; simp at ht

/-- A deferral at a time past the deadline moves nothing: a deferral at 5
does not excuse request 0's output, due at 0. -/
theorem stale_refused : ¬ (toy false).Recoverable [.send 1 0, .later 0 5] 1 := by
  refine missed (q := 0) (by decide) ?_ ?_
  · simp [deadline, due0]
  · intro t ht; simp at ht

/-- Backpressure every tick: request 0 deferred at 0, 1, …, 9. Each
deferral moves its deadline one tick (to 10), and the duty due at 10 is
still checked: missed, the log is refused at 11. -/
theorem every_tick_refused :
    ¬ (toy false).Recoverable
      ([.send 1 0] ++ (List.range 10).map (fun c => Toy.later 0 c) ++ [.send 0 10]) 11 := by
  refine missed (q := 2) (by decide) ?_ ?_
  · simp [deadline, due0, List.range, List.range.loop]
  · intro t ht; simp at ht

/-- The same run with request 0 moved every tick is on time at 10 when the
other duties are met: backpressure on one request is excused tick by tick. -/
theorem every_tick_on_time :
    (toy false).Recoverable
      ([.send 1 0] ++ (List.range 10).map (fun c => Toy.later 0 c) ++ [.send 0 10]) 10 := by
  refine ⟨[.send 2 10], ?_, ?_, ?_⟩
  · intro e he; simp at he; subst he; exact ⟨rfl, rfl⟩
  · intro e he t ht; simp at he; subst he; simp [toy] at ht; omega
  · intro q hq
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
      simp [deadline, due0, List.range, List.range.loop]

/-- Across layers: a deferral is an event of the deferring layer's log
only. Another layer's log holds none, and its late output is refused
whatever the first layer deferred. -/
theorem other_layer_refused : ¬ (toy false).Recoverable [.send 1 0, .send 2 10] 1 := by
  refine missed (q := 0) (by decide) ?_ ?_
  · simp [deadline, due0]
  · intro t ht; simp at ht

/-- A wrong spec, whose deferral moves every request's deadline, fails the
law `Worth`: after a deferral of request 0 at 0 it can be finished from 1,
but no outputs waiting on that deferral, made at 0, let it be (request 1's
output is still owed by 0). -/
theorem moves_all_not_worth : ¬ (toy true).Worth := by
  intro w
  have hrec : (toy true).Recoverable ([] ++ [.later 0 0]) 1 := by
    refine ⟨[.send 0 1, .send 1 1, .send 2 10], ?_, ?_, ?_⟩
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · intro e he t ht; simp at he; rcases he with rfl | rfl | rfl <;> simp [toy] at ht <;> omega
    · intro q hq
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
        simp [deadline, due0]
  obtain ⟨es, wait, hrec'⟩ := w.2 [] (.later 0 0) 0 1 ⟨0, 0, rfl⟩ rfl le_rfl hrec
  have only0 : ∀ q t, Toy.send q t ∈ es → q = 0 := by
    intro q t hm
    obtain ⟨-, ⟨-, q', c, t', hd, he⟩ | ⟨ht, -⟩⟩ := wait _ hm
    · cases hd; cases he; rfl
    · simp [toy] at ht
  have nolater : ∀ q c, Toy.later q c ∉ es := fun q c hm => later_not_own q c (wait _ hm).1
  refine missed (m := true) (q := 1) (by decide) ?_ ?_ hrec'
  · have e := deadline_append true [] es 1 nolater
    rw [List.nil_append] at e
    change deadline true es 1 < 1
    rw [e]; simp [deadline, due0]
  · intro t ht
    simp only [List.nil_append] at ht
    exact absurd (only0 1 t ht) (by decide)


end DeferralRuns
end Calls
end Machines
