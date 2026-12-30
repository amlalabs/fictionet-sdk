import LayerRfc.Form

/-! # What a reading takes from below, the layer took -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Machines.Calls

variable {B U W D Bl Ab Rq Rd Rf Ur Q A N : Type}

/-- A reading takes no more inputs of a kind that only a record gives than the layer took records. -/
theorem took_le_belows {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {P : B → Prop} [DecidablePred P] {R : Bl → Bool} (record : ∀ d x, P (rd.below d (.record x)) → R x = true)
    (never : ∀ d f, ¬ P (rd.below d (.never f)))
    (other : ∀ t, (∀ b ∈ rd.deferred t, ¬ P b) ∧ (∀ b ∈ rd.failed t, ¬ P b) ∧ ∀ b ∈ rd.waiting t, ¬ P b) :
    ∀ done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N), (tookBelow rd done h).countP P ≤ (belows h).countP R
  | _, [] => Nat.zero_le _
  | done, e :: es => by
    have later := took_le_belows record never other (done ++ [e]) es
    have none_ {o : Option B} (no : ∀ b ∈ o, ¬ P b) : o.toList.countP P = 0 :=
      List.countP_eq_zero.mpr fun b inside => by simpa using no b (Option.mem_toList.mp inside)
    have head : tookBelow rd done (e :: es) = tookBelow rd done [e] ++ tookBelow rd (done ++ [e]) es := by
      cases e <;> simp [tookBelow]
    rw [head, List.countP_append, show belows (e :: es) = belows [e] ++ belows es from List.filterMap_append (l := [e]),
      List.countP_append]
    refine Nat.add_le_add ?_ later
    cases e with
    | below x =>
      by_cases kind : P (rd.below (downs done) (.record x))
      · simp [tookBelow, kind, record _ x kind, belows, Ev.asBelow]
      · simp [tookBelow, kind]
    | unsent f => simp [tookBelow, never]
    | deferred t => simp [tookBelow, none_ (other t).1]
    | failed t => simp [tookBelow, none_ (other t).2.1]
    | waiting t => simp [tookBelow, none_ (other t).2.2]
    | _ => exact Nat.zero_le _

theorem belows_le_arrivals {R : Bl → Bool} (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : (belows h).countP R ≤ (arrivals h).countP R := by
  refine List.Sublist.countP_le ?_
  induction h with
  | nil => exact .slnil
  | cons e _ ih =>
    cases e with
    | below => exact ih.cons_cons _
    | offered => exact ih.cons _
    | _ => exact ih

end Machines.Calls
