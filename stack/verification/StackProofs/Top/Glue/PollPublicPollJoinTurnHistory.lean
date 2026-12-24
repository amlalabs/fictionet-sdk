import StackProofs.Top.Glue.PollPublicPollJoinParts
import LayerJoin.ChainIdle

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
theorem scheduledUpperRetry.keeps_history_grown
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
    {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
    (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower)
    (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper)
    (res : JoinResolution lo up lowerInv upperInv okT)
    {s after : layer.Chain L U Rq' Rq N} {tick : U64}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv s history)
    (retry : scheduledUpperRetry lo.LayerInst up.LayerInst s tick = ok (some after)) :
    ∃ nextHistory, GrownOnly True (callTime tick) history nextHistory ∧ ChainInv lo up lowerInv upperInv after nextHistory := by
  obtain ⟨lowerHistory, upperHistory, lowerLive, upperLive, linked, below, came,
    down, out, above, lost, deferrals⟩ := inv
  obtain ⟨answer, upper, preparedHistory, prepared, grewUpper, keptUpper, outputs⟩ :=
    upperLaws.prepare tick timeOk upperLive
  cases answer with
  | none => simp [scheduledUpperRetry, prepared] at retry
  | some unit =>
    obtain ⟨_, _, _, refuseUpper, deferUpper⟩ := outputs unit rfl
    obtain ⟨resolved, lower, header, keptLower, _, _, refuseLower⟩ :=
      lowerLaws.header unit.requested lowerLive
    obtain ⟨next, grew, linked, below, came, down, out, above, lost, deferrals⟩ :=
      chain_grown (GrownOnly.refl (P := False) (now := callTime tick) lowerHistory) grewUpper
        linked below came down out above lost deferrals
    cases resolved with
    | Now _ => simp [scheduledUpperRetry, prepared, header] at retry
    | Never why =>
      obtain ⟨written, unsent, keptUpper⟩ := refuseUpper why
      have eq := Option.some.inj (Library.ok_inj
        ((scheduledUpperRetry.of_refusal prepared header unsent).symm.trans retry))
      subst after
      exact ⟨next, grew.mono fun _ => trivial, _, _, refuseLower why rfl tick timeOk, keptUpper,
        ⟨by simp [linked.up], by simp [Item.asked, linked.down], by simp [linked.failed],
          by simp [linked.waiting]⟩, by simp [below], by simp [came], by simp [down],
        by simp [out], by simp [above], lost, by simp [deferrals.lower], by simp [deferrals.upper],
        by simp [deferrals.resolving], by simp [deferrals.failed]⟩
    | Later =>
      obtain ⟨wanted, want, keptWanted⟩ := lowerLaws.want tick timeOk unit.requested keptLower
      obtain ⟨token, lowerWritten, resolving, keptResolved⟩ := res.resolving unit.requested keptWanted
      obtain ⟨defaultWritten, defaultDeferred, defaultKept⟩ := deferUpper
      obtain ⟨waiting, written, wait, deferred, keptDeferred⟩ : ∃ waiting written,
          (match token with
            | none => ok upper
            | some t => up.LayerInst.waiting_for_v6 upper t) = ok waiting ∧
          up.LayerInst.deferred waiting tick = ok written ∧
          upperInv written ((preparedHistory ++ token.toList.map fun t => Ev.waiting t.val) ++
            [Ev.deferred (callTime tick)]) := by
        cases token with
        | none => exact ⟨upper, defaultWritten, rfl, defaultDeferred, by simpa using defaultKept⟩
        | some t =>
          obtain ⟨waiting, written, wait, deferred, kept⟩ :=
            res.waiting t keptWanted resolving timeOk defaultDeferred defaultKept upperLive prepared keptUpper
          exact ⟨waiting, written, wait, deferred, by simpa using kept⟩
      have eq := Option.some.inj (Library.ok_inj
        ((scheduledUpperRetry.of_deferral prepared header want resolving wait deferred).symm.trans retry))
      subst after
      obtain ⟨linked, below, came, down, out, above, lost, deferrals⟩ :=
        chain_resolution_step token linked below came down out above lost deferrals
      obtain ⟨last, grewLast, linked, below, came, down, out, above, lost, deferrals⟩ :=
        chain_grown (GrownOnly.refl (P := False) (now := callTime tick) _)
          (GrownOnly.one (P := True) trivial _) linked below came down out above lost deferrals
      exact ⟨last, (grew.mono fun _ => trivial).trans (grewLast.mono fun _ => trivial), _, _, keptResolved, keptDeferred, linked, below, came, down, out, above, lost, deferrals⟩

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

#print axioms scheduledUpperRetry.keeps_history_grown
#print axioms framesOf_grown
#print axioms framesOf_sent

end StackGlue.Poll
