import StackProofs.Top.Glue.PollPublicPollJoinRxJoined

/-! # An arrival after which the upper layer is not asked for a path report

`Chain.arrive` asks the upper layer for a report after every record it took. The native
delivery asks only after an ICMP error. Without the question the composition holds as
well: the record was taken or refused, and nothing else passed. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section Chain

variable {L U Bl Ab Ab' Rf Ur Ur' Rq Rq' Rd N KL KU Q A Q' A' : Type}
variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
variable {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop}
variable {backU : Ur' → Ab' → Prop} {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
variable {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop} {szM szD : _} {szU : Rq' → Nat → Prop}
variable {okT : U64 → Prop} {dL : L → U64 → Prop} {dU : U → U64 → Prop} {okL : Bl → Prop} {okU : Ab → Prop}
variable {headerLo : Option (L → Prop)} {headerUp : Option (U → Prop)}

/-- What the chain hands on when its upper layer answered `a`. -/
def handedOn : layer.Arrival Ab' Ur → layer.Arrival Ab' Rf
  | .Up y => .Up y
  | _ => .Done

theorem chain_arrive_untaught {fillsLo : Option (Rq → Nat)} (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL headerLo (fills := fillsLo))
    (ha : Answers lo backM I₁ okT okL) {fillsUp : Option (Rq' → Nat)} (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp (fills := fillsUp))
    {x : Ab} (hand : ∀ {l h}, I₁ l h → Ev.up (.record x) ∈ h → okU x)
    {s : layer.Chain L U Rq' Rq N} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now) (b : Bl)
    (okb : okL b) (inv : ChainInv lo up I₁ I₂ s H) {s₁ : L}
    (e₁ : lo.arrive s.lower now b = ok (.Up x, s₁)) {a₂ : layer.Arrival Ab' Ur} {s₂ : U}
    (e₂ : up.arrive s.upper now x = ok (a₂, s₂)) (settled : a₂ ≠ .Held) :
    ∃ low, (match a₂ with | .Refused why => lo.refused s₁ now why | _ => ok s₁) = ok low ∧
      ChainInv lo up I₁ I₂ { s with lower := low, upper := s₂ }
        (H ++ .below b :: answer (handedOn (Rf := Rf) a₂)) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨_, _, run₁, hb₁, j₁⟩ := hl.arrive now hok b okb i₁
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (e₁.symm.trans run₁)
  obtain ⟨ls₁, j₁, -⟩ := j₁.resolve_right (fun h => by cases h.1)
  have j₁ := j₁ (by intro c; cases c)
  obtain ⟨_, _, run₂, hb₂, j₂⟩ := hu.arrive now hok x (hand j₁ (by simp [answer])) i₂
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (e₂.symm.trans run₂)
  rcases j₂ with ⟨ls₂, j₂, -⟩ | ⟨rfl, j₂⟩
  · have j₂ := j₂ settled
    cases a₂ with
    | Held => exact absurd rfl settled
    | Done =>
      refine ⟨_, rfl, _, _, j₁, j₂, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [handedOn, dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed,
        lk.waiting, eb, ev, ed, eu, ea, eh]
    | Up y =>
      refine ⟨_, rfl, _, _, j₁, j₂, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [handedOn, dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed,
        lk.waiting, eb, ev, ed, eu, ea, eh]
    | Refused why =>
      obtain ⟨s₃, e₃, j₃⟩ := ha.refused now hok b x why okb i₁ e₁ hb₂
      refine ⟨s₃, e₃, _, _, j₃, j₂, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [handedOn, dk.lower, dk.upper, dk.resolving, dk.failed, answer, Item.asked, lk.up, lk.down,
        lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
  · refine ⟨_, rfl, _, _, j₁, j₂, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [handedOn, dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed,
      lk.waiting, eb, ev, ed, eu, ea, eh]

end Chain

#print axioms chain_arrive_untaught

end StackGlue.Poll
