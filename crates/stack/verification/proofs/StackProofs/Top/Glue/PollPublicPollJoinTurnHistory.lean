import StackProofs.Top.Glue.PollPublicPollJoinParts
import StackProofs.Top.Glue.PollUpperRetry

/-! # What one transport turn adds to the joined history

A turn that sends adds the frame it wrote and nothing else. One that is refused, put off
or left without room adds no frame. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section Retry

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

/-- A refused or deferred SEND adds deferrals to what crossed the join, and nothing else. -/
theorem UpperRetry.keeps_history_grown
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
    {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
    (res : JoinResolution lo up lowerInv upperInv okT)
    {s after : layer.Chain L U Rq' Rq N} {tick : U64}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv s history)
    {goes : Rq → Prop} (retry : UpperRetry lo.LayerInst up.LayerInst goes s tick after) :
    ∃ nextHistory, GrownOnly True (callTime tick) history nextHistory ∧ ChainInv lo up lowerInv upperInv after nextHistory := by
  obtain ⟨lowerHistory, upperHistory, lowerLive, upperLive, linked, below, came,
    down, out, above, lost, deferrals⟩ := inv
  obtain ⟨_, grewUpper, ended⟩ := retry.histories lowerLaws upperLaws res timeOk lowerLive upperLive
  obtain ⟨next, grew, linked, below, came, down, out, above, lost, deferrals⟩ :=
    chain_grown (GrownOnly.refl (P := False) (now := callTime tick) lowerHistory) grewUpper
      linked below came down out above lost deferrals
  rcases ended with ⟨_, _, _, -, -, keptLower, keptUpper⟩ | ⟨token, keptLower, keptUpper⟩
  · exact ⟨next, grew.mono fun _ => trivial, _, _, keptLower, keptUpper,
      ⟨by simp [linked.up], by simp [Item.asked, linked.down], by simp [linked.failed],
        by simp [linked.waiting]⟩, by simp [below], by simp [came], by simp [down],
      by simp [out], by simp [above], lost, by simp [deferrals.lower], by simp [deferrals.upper],
      by simp [deferrals.resolving], by simp [deferrals.failed]⟩
  · obtain ⟨linked, below, came, down, out, above, lost, deferrals⟩ :=
      chain_resolution_step token linked below came down out above lost deferrals
    obtain ⟨last, grewLast, linked, below, came, down, out, above, lost, deferrals⟩ :=
      chain_grown (GrownOnly.refl (P := False) (now := callTime tick) _)
        (GrownOnly.one (P := True) trivial _) linked below came down out above lost deferrals
    exact ⟨last, (grew.mono fun _ => trivial).trans (grewLast.mono fun _ => trivial), _, _, keptLower, keptUpper,
      linked, below, came, down, out, above, lost, deferrals⟩

end Retry

section Frames

variable {Ab Rq Ur Rf Q A N : Type}

local notation "LinkEv" => Ev (fictionet_interface_frames.Wire (Slice U8)) Ab Rq Ur fictionet_interface_frames.Device
  Rf Q A N

/-- Deferrals are no frames. -/
theorem framesOf_grown {P : Prop} {now : Nat} {h more : List LinkEv} (grew : GrownOnly P now h more) :
    framesOf more = framesOf h ∧ came more = came h ∧ downs more = downs h := by
  refine ⟨?_, grew.grown.came_eq, grew.grown.downs_eq⟩
  obtain ⟨k, rfl, _⟩ := grew
  rw [framesOf_append, show framesOf (List.replicate k (Ev.deferred now : LinkEv)) = [] from ?_, List.append_nil]
  exact List.filterMap_eq_nil_iff.mpr fun x here => by rw [List.eq_of_mem_replicate here]

/-- From an empty history, deferrals and one frame written: that frame. -/
theorem framesOf_sent {P : Prop} {now : Nat} {more : List LinkEv} (grew : GrownOnly P now [] more)
    (device : fictionet_interface_frames.Device) (bytes : List U8) :
    framesOf (more ++ [.down (.unit device bytes)]) = [.transmitted bytes] ∧
      came (more ++ [.down (.unit device bytes)] : List LinkEv) = [] := by
  obtain ⟨frames, took, _⟩ := framesOf_grown grew
  exact ⟨by rw [framesOf_append, frames]; rfl, by rw [came_append, took]; rfl⟩

end Frames

#print axioms framesOf_grown
#print axioms framesOf_sent

end StackGlue.Poll
