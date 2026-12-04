import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `cleanAt_tick`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore
open LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge

attribute [local instance] LinkLayerNdBridge.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqReach_linkLayer

theorem cleanAt_tick {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now' : U64}
    (inv : StateInv c s q) (hle : s.now.val ≤ now'.val)
    (hclean : CleanAt c s q now'.val) :
    CleanAt c { s with now := now' } (q.at now'.val) now'.val := by
  obtain ⟨hnm, hnod, live, hperm, hlive⟩ := hclean
  refine ⟨hnm, hnod, live, hperm, hlive.imp fun {out sol} h => ?_⟩
  refine { h with received_le := Nat.le_trans h.received_le ?_ }
  change q.arp.clock ≤ now'.val
  rw [inv.clock_eq]; exact hle

end LinkLayerNdBridge
