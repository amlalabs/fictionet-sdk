import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Core.Apply6

/-! # Neighbor Discovery core proofs for `Link<Arrays>` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqTargetLink_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

abbrev apply6FailureQBase (s : ArrayLink) (q : _root_.Link.Calls.State)
    (address : U128) (m : Bool) : _root_.Link.Calls.State :=
  let actions : nd.Actions := { routers := .Keep, solicit := .Nothing, queued := .Unreachable }
  let q' := apply6QBase s q address none actions discovery.Confirmed.No m
  let hop := ip6Of address
  let until' := min (2 ^ 64 - 2) (s.now.val + 3000)
  { q' with nd := { q'.nd with
      failedUntil := fun a => if a = hop then some until' else q.nd.failedUntil a } }

theorem apply6FailureQBase_failedUntil (s : ArrayLink) (q : _root_.Link.Calls.State)
    (address : U128) (m : Bool) (a : U128) :
    (apply6FailureQBase s q address m).nd.failedUntil (ip6Of a) =
      if a = address then some (min (2 ^ 64 - 2) (s.now.val + 3000)) else q.nd.failedUntil (ip6Of a) := by
  by_cases same : a = address
  · subst a
    simp only [apply6FailureQBase, ↓reduceIte]
  · have hip : ip6Of a ≠ ip6Of address := fun h => same (ip6Of_inj h)
    simp only [apply6FailureQBase, same, hip, ↓reduceIte]

end LinkLayerNdCore
