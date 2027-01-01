import StackProofs.Top.Glue.PollPublicPollJoinRxUntaught

/-! # A record that a lower layer hands up without an arrival from below

A packet that the host sends to itself never reaches the link. IP hands up what it holds, and the layers above take it as they
take one from the link, but nothing passes below. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section Sides

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- An item that crosses the upper side of a layer: handed up, or taken from above. -/
def crossed : Told Ab A N ⊕ Asked Rq Ur Q → Ev Bl Ab Rq Ur Rd Rf Q A N
  | .inl told => .up told
  | .inr asked => .above asked

/-- What crosses the upper side is all that such items show. -/
private theorem crossed_sides (more : List (Told Ab A N ⊕ Asked Rq Ur Q)) :
    let h : List (Ev Bl Ab Rq Ur Rd Rf Q A N) := more.map crossed
    (belows h = [] ∧ came h = [] ∧ downs h = [] ∧ losts h = []) ∧
      (ups h = more.filterMap Sum.getLeft? ∧ outs h = more.filterMap Sum.getLeft? ∧ aboves h = more.filterMap Sum.getRight?) ∧
      deferreds h = [] ∧ waitings h = [] ∧ faileds h = [] ∧ resolvings h = [] ∧ failedUps h = [] := by
  induction more with
  | nil => exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  | cons e _ ih => cases e <;> simpa [crossed, List.filterMap_cons] using ih

end Sides

variable {L U Bl Ab Ab' Rf Ur Ur' Rq Rq' Rd N KL KU Q A Q' A' : Type}
variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
variable {I₁ J₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {I₂ J₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
variable {s : layer.Chain L U Rq' Rq N} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}

/-- **What crosses the upper side of a chain's upper layer crosses the chain's.** -/
theorem _root_.Machines.Calls.ChainInv.crossed_above (inv : ChainInv lo up I₁ J₂ s H) {upper : U}
    {more : List (Told Ab' A' N ⊕ Asked Rq' Ur' Q')}
    (went : ∀ {h}, J₂ s.upper h → I₂ upper (h ++ more.map crossed)) :
    ChainInv lo up I₁ I₂ { s with upper } (H ++ more.map crossed) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨a₅, a₆, a₇⟩, a₈, a₉, b₁, b₂, b₃⟩ := crossed_sides (Bl := Bl) (Rd := Rd) (Rf := Rf) more
  obtain ⟨⟨c₁, c₂, c₃, c₄⟩, ⟨c₅, c₆, c₇⟩, c₈, c₉, d₁, d₂, d₃⟩ := crossed_sides (Bl := Ab) (Rd := Rq) (Rf := Ur) more
  refine ⟨h₁, _, i₁, went i₂, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [*, lk.up, lk.down, lk.failed, lk.waiting, dk.lower, dk.upper, dk.resolving, dk.failed]

variable {api : Api U Q' A'} {bound : Nat} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop} {szU : Rq' → Nat → Prop}
variable {szM : Rq → Nat → Prop} {okT : U64 → Prop} {inside : U → U64 → Prop} {okU : Ab → Prop} {header : Option (U → Prop)}

/-- **A chain's upper layer takes a record that its lower layer hands up by itself.** The lower layer is at `mid` when it has
handed the record up, and at `low` when it has the answer. -/
theorem _root_.Machines.Calls.ChainInv.handed_up {fillsUp : Option (Rq' → Nat)} (hu : Lawful up api bound backM backU I₂ szU szM okT inside okU header (fills := fillsUp))
    (inv : ChainInv lo up J₁ I₂ s H) {now : U64} (hok : okT now) {x : Ab} {mid low : L}
    (went : ∀ {h}, J₁ s.lower h → I₁ mid (h ++ [.up (.record x)]))
    (hand : ∀ {h}, I₁ mid h → Ev.up (.record x) ∈ h → okU x) {a : layer.Arrival Ab' Ur} {upper : U}
    (took : up.arrive s.upper now x = ok (a, upper)) (settled : a ≠ .Held) (kept : (∀ why, a ≠ .Refused why) → low = mid)
    (refused : ∀ {why h}, a = .Refused why → backM why x → J₁ s.lower h →
      I₁ low (h ++ [.up (.record x), .above (.refusal why)])) :
    ChainInv lo up I₁ I₂ { s with lower := low, upper } (H ++ answer (handedOn (Rf := Rf) a)) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨_, _, run, holds, took'⟩ := hu.arrive now hok x (hand (went i₁) (by simp)) i₂
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (took.symm.trans run)
  have low₁ : I₁ low (h₁ ++ .up (.record x) :: match a with | .Refused why => [.above (.refusal why)] | _ => []) := by
    cases a with
    | Refused why => exact refused rfl holds i₁
    | _ => exact kept nofun ▸ went i₁
  rcases took' with ⟨_, i₂, -⟩ | ⟨rfl, i₂⟩
  · refine ⟨_, _, low₁, i₂ settled, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals cases a <;> first
      | exact absurd rfl settled
      | simp [handedOn, answer, Item.asked, dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting,
          eb, ev, ed, eu, ea, eh]
  · refine ⟨_, _, low₁, i₂, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [handedOn, answer, dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting,
      eb, ev, ed, eu, ea, eh]

#print axioms ChainInv.crossed_above
#print axioms ChainInv.handed_up

end StackGlue.Poll
