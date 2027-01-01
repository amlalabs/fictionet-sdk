import LayerJoin.ChainIdle

/-! # An output of the upper layer that is refused or must wait

The lower layer refuses the output, or it cannot head it yet. Then it is asked for the next hop, or the lookup is put
off; either way the upper layer is told that the output waits. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

/-- The calls of such a step, and the state that they leave. What is known of a request that the lower layer refuses is `goes`. -/
inductive UpperRetry (lower : layer.Layer L Rq Rd N) (upper : layer.Layer U Rq' Rq N) (goes : Rq → Prop)
    (s : layer.Chain L U Rq' Rq N) (tick : U64) : layer.Chain L U Rq' Rq N → Prop
  | refused {unit : layer.Header Rq} {why : N} {offered written : U} {resolved : L}
      (prepared : upper.prepare s.upper tick = ok (some unit, offered))
      (header : lower.header s.lower unit.requested = ok (.Never why, resolved))
      (unsent : upper.unsent offered tick why = ok written) (goes_ : goes unit.requested) :
      UpperRetry lower upper goes s tick ⟨resolved, written, .Nothing⟩
  | waited {unit : layer.Header Rq} {token : Option U128} {offered waiting written : U} {resolved asked left : L}
      (prepared : upper.prepare s.upper tick = ok (some unit, offered))
      (header : lower.header s.lower unit.requested = ok (.Later, resolved))
      (asks : lower.want resolved tick unit.requested = ok asked ∨ asked = resolved)
      (resolving : lower.resolving_v6 asked unit.requested = ok (token, left))
      (wait : (match (generalizing := false) token with
        | none => ok offered
        | some t => upper.waiting_for_v6 offered t) = ok waiting)
      (deferred : upper.deferred waiting tick = ok written) :
      UpperRetry lower upper goes s tick ⟨left, written, .Nothing⟩

variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
variable {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
variable {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
variable {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
variable {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
variable {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
variable {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
variable {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}

/-- What both layers have on record after it. -/
theorem UpperRetry.histories
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
    (res : JoinResolution lo up lowerInv upperInv okT) {s after : layer.Chain L U Rq' Rq N} {tick : U64}
    {below : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {above : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} (timeOk : okT tick)
    (lowerLive : lowerInv s.lower below) (upperLive : upperInv s.upper above)
    {goes : Rq → Prop} (retry : UpperRetry lo.LayerInst up.LayerInst goes s tick after) :
    ∃ offered, GrownOnly (insideUpper s.upper tick) (callTime tick) above offered ∧
      ((∃ rq why next, goes rq ∧ lo.LayerInst.header s.lower rq = ok (.Never why, next) ∧
          lowerInv after.lower (below ++ [.above (.request rq), .up (.never why)]) ∧
          upperInv after.upper (offered ++ [.down (.request rq), .unsent why])) ∨
        ∃ token : Option U128, lowerInv after.lower (below ++ token.toList.map fun t => .resolving t.val) ∧
          upperInv after.upper
            ((offered ++ token.toList.map fun t => .waiting t.val) ++ [.deferred (callTime tick)])) := by
  obtain ⟨_, _, offered, prepares, grew, keptUpper, outputs⟩ := upperLaws.prepare tick timeOk upperLive
  refine ⟨offered, grew, ?_⟩
  cases retry with
  | @refused unit why _ _ _ prepared header unsent goes =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepares.symm.trans prepared)
    obtain ⟨_, _, heads, _, _, _, refuses⟩ := lowerLaws.header unit.requested lowerLive
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (heads.symm.trans header)
    obtain ⟨_, _, _, refused, _⟩ := outputs unit rfl
    obtain ⟨_, ran, kept⟩ := refused why
    cases Library.ok_inj (ran.symm.trans unsent)
    exact .inl ⟨_, why, _, goes, header, refuses why rfl tick timeOk, kept⟩
  | @waited unit _ _ _ _ _ _ _ prepared header asks resolving wait deferred =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepares.symm.trans prepared)
    obtain ⟨_, _, heads, keptLower, _⟩ := lowerLaws.header unit.requested lowerLive
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (heads.symm.trans header)
    replace keptLower := show lowerInv _ below from match asks with
      | .inl want => by
        obtain ⟨_, ran, kept⟩ := lowerLaws.want tick timeOk unit.requested keptLower
        cases Library.ok_inj (ran.symm.trans want)
        exact kept
      | .inr same => same ▸ keptLower
    obtain ⟨token, _, resolves, keptLeft⟩ := res.resolving unit.requested keptLower
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (resolves.symm.trans resolving)
    obtain ⟨_, _, _, _, _, defers, keptDefault⟩ := outputs unit rfl
    refine .inr ⟨_, keptLeft, ?_⟩
    cases token with
    | none =>
      cases Library.ok_inj wait
      cases Library.ok_inj (defers.symm.trans deferred)
      simpa using keptDefault
    | some t =>
      obtain ⟨_, _, waits, ran, kept⟩ :=
        res.waiting t keptLower resolving timeOk defers keptDefault upperLive prepared keptUpper
      cases Library.ok_inj (waits.symm.trans wait)
      cases Library.ok_inj (ran.symm.trans deferred)
      simpa using kept

end StackGlue.Poll
