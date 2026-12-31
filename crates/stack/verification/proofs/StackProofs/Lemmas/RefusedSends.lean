import LayerJoin.Pair.Merge
import StackProofs.Lemmas.Answered

/-! # The SENDs that came back to a layer

`refusedSends` pairs each SEND that a layer asked for with the reason why it came back. Where each request has its answer
(`Answered`) these are its requests and the reasons, in order, so what the layer below has on record of both says which reason
is whose. -/

open Aeneas Aeneas.Std Result fictionet_core Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

variable {Bl Ab Rq Ur Rd Rf Q A N Ab' Rq' Ur' Rf' Q' A' : Type}

/-- The SENDs that came back, each with the reason. -/
def refusedSends : List (Ev Bl Ab Rq Ur Rd Rf Q A N) → List (Rd × N)
  | .down (.request rq) :: .unsent why :: later => (rq, why) :: refusedSends later
  | _ :: later => refusedSends later
  | [] => []

/-- The SENDs that a layer asked for without the octets. -/
def requests (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Rd := h.filterMap fun
  | .down (.request rq) => some rq
  | _ => none

/-- The reasons that came back. -/
def refusals (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List N := h.filterMap fun
  | .unsent why => some why
  | _ => none

theorem requests_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : requests (h ++ h') = requests h ++ requests h' :=
  List.filterMap_append

theorem refusals_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : refusals (h ++ h') = refusals h ++ refusals h' :=
  List.filterMap_append

theorem refusedSends_quiet {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (quiet : ∀ why, .unsent why ∉ h) : refusedSends h = [] := by
  fun_induction refusedSends h with
  | case1 _ why => exact absurd (by simp) (quiet why)
  | case2 _ _ _ ih => exact ih fun why here => quiet why (List.mem_cons_of_mem _ here)
  | case3 => rfl

/-- What came back before an item is told apart from what came after, unless the item is the answer itself. -/
theorem refusedSends_append (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) {item : Ev Bl Ab Rq Ur Rd Rf Q A N}
    (rest : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (first : ∀ why, item ≠ .unsent why) :
    refusedSends (h ++ item :: rest) = refusedSends h ++ refusedSends (item :: rest) := by
  fun_induction refusedSends h with
  | case1 _ _ _ ih => simp [refusedSends, ih]
  | case2 head tail other ih =>
    rw [List.cons_append, ← ih]
    refine refusedSends.eq_2 _ _ ?_
    rintro rq why rest' is_ same_
    cases tail with
    | nil => exact first _ (List.cons.inj same_).1
    | cons _ _ => obtain ⟨rfl, _⟩ := List.cons.inj same_; exact other _ _ _ is_ rfl
  | case3 => rfl

theorem refusedSends_more (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) {items : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (quiet : ∀ why, .unsent why ∉ items) : refusedSends (h ++ items) = refusedSends h := by
  cases items with
  | nil => rw [List.append_nil]
  | cons item rest =>
    rw [refusedSends_append _ _ fun why is_ => quiet why (is_ ▸ List.mem_cons_self), refusedSends_quiet quiet, List.append_nil]

section Answered

variable {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}

theorem Answered.lengths (each : Answered h) : (requests h).length = (refusals h).length := by
  fun_induction Answered h <;> simp_all [requests, refusals]

/-- Where each request has its answer, the first reason is that of the first request, and so on. -/
theorem Answered.refusedSends_eq (each : Answered h) : refusedSends h = (requests h).zip (refusals h) := by
  fun_induction Answered h <;> simp_all [requests, refusals, refusedSends]

theorem Answered.refusedSends_append (each : Answered h) {more : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (next : Answered more) :
    refusedSends (h ++ more) = refusedSends h ++ refusedSends more := by
  rw [(each.append next).refusedSends_eq, each.refusedSends_eq, next.refusedSends_eq, requests_append, refusals_append]
  exact List.zip_append each.lengths

end Answered

section Lift

variable {fa : Ab → Ab'} {fr : Rq → Rq'} {fu : Ur → Ur'} {ff : Rf → Rf'} {fq : Q → Q'} {fx : A → A'}
  (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N))

theorem requests_lift : requests (h.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = requests h := by
  rw [requests, List.filterMap_map]
  exact List.filterMap_congr fun e _ => by rcases e with _ | _ | _ | _ | _ | (_ | _ | _) <;> rfl

theorem refusals_lift : refusals (h.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = refusals h := by
  rw [refusals, List.filterMap_map]
  exact List.filterMap_congr fun e _ => by cases e <;> rfl

end Lift

/-! ## A pair of layers -/

variable {Ab₁ Rq₁ Ur₁ Q₁ A₁ Ab₂ Rq₂ Ur₂ Q₂ A₂ : Type} {num : layer.Routed Bl} {n₁ n₂ : U8}
  {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Bl Rf)
    (layer.Either Q₁ Q₂) (layer.Either A₁ A₂) N)}
  {h₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ A₁ N)} {h₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ A₂ N)}

private theorem interleaved (merged : Merge num n₁ n₂ H h₁ h₂) :
    Interleave (requests H) (requests h₁) (requests h₂) ∧ Interleave (refusals H) (refusals h₁) (refusals h₂) := by
  induction merged with
  | nil => exact ⟨.nil, .nil⟩
  | first es _ _ _ ih =>
    exact ⟨by simpa [requests_append, requests_lift] using ih.1.append (.all_left (requests es)),
      by simpa [refusals_append, refusals_lift] using ih.2.append (.all_left (refusals es))⟩
  | second es _ _ _ ih =>
    exact ⟨by simpa [requests_append, requests_lift] using ih.1.append (.all_right (requests es)),
      by simpa [refusals_append, refusals_lift] using ih.2.append (.all_right (refusals es))⟩
  | neither _ _ _ _ _ _ ih => simpa [requests, refusals] using ih
  | failed _ _ ih => simpa [requests, refusals] using ih

/-- Where the pair asked at most once, what came back came back to the layer that asked. -/
theorem refusedSends_interleave (merged : Merge num n₁ n₂ H h₁ h₂) (pair : Answered H) (first : Answered h₁) (second : Answered h₂)
    (one : (requests H).length ≤ 1) : Interleave (refusedSends H) (refusedSends h₁) (refusedSends h₂) := by
  have ⟨asked, told⟩ := interleaved merged
  have same := pair.lengths
  have same₁ := first.lengths
  have same₂ := second.lengths
  rw [pair.refusedSends_eq, first.refusedSends_eq, second.refusedSends_eq]
  generalize requests H = a, requests h₁ = a₁, requests h₂ = a₂, refusals H = b, refusals h₁ = b₁, refusals h₂ = b₂ at *
  cases asked with
  | nil => simp only [List.zip_nil_left]; exact .nil
  | left _ asked =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_succ_le_succ one))
    cases asked
    cases told with
    | nil => exact absurd same (by simp)
    | left _ told =>
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj same).symm
      cases told
      exact .left _ .nil
    | right => exact absurd same₂ (by simp)
  | right _ asked =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_succ_le_succ one))
    cases asked
    cases told with
    | nil => exact absurd same (by simp)
    | right _ told =>
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj same).symm
      cases told
      exact .right _ .nil
    | left => exact absurd same₁ (by simp)

end StackAccept
