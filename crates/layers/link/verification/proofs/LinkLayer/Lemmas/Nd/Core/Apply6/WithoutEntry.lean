import LinkLayer.Lemmas.Nd.Core.Apply6.KeepRow
import LinkLayer.Lemmas.ResCap.Helpers

/-! # `apply6` with no entry to write -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerResCap

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- With no entry to write, `apply6` forgets a live row and leaves a failed one in its place. -/
theorem apply6_without_entry {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) (nonzero : address ≠ 0#u128)
    (asks : actions.solicit = .Nothing) (first : Apply6Step12 c s q address none actions confirmed m) (observed : Bool) :
    ∃ s', discovery.Link.apply6 lm.mem s s.now address none actions confirmed = ok s' ∧
      WithoutEntry c s q address actions confirmed m observed s' := by
  have runs {s'} (rest) := LinkEffect.apply6_of_run lm.mem s s.now address none actions confirmed s' (.kept first.hsettle rest)
  have places : first.at0 < s.nd.cache.to_slice.len ↔ first.at0.val < s.nd.cache.val.length := by
    rw [UScalar.lt_equiv, cache_slice_len]
  by_cases inside : first.at0.val < s.nd.cache.val.length
  · obtain ⟨row, read, here⟩ := first.hat0_lt inside
    have readNow : first.s2.nd.cache.val[first.at0.val]? = some row := by rw [first.hs2_keep.nd_cache]; exact read
    have one {other} (member : other ∈ s.nd.cache.val) (same : other.address = address) : other = row :=
      one_row inv.cache_nodup member (List.mem_of_getElem? read) (same ▸ nonzero) (same.trans here.symm)
    have reads := row_failed first.s2 readNow
    cases failed : row.failed with
    | false =>
      obtain ⟨s', forgotten, left⟩ := apply6_forget_row inv address actions confirmed m hm nonzero asks first observed inside
        fun _ member same is => by simp [one member same, failed] at is
      exact ⟨s', runs (.forget ⟨places.mpr inside, failed ▸ reads⟩ forgotten), left⟩
    | true =>
      exact ⟨_, runs (.absent fun _ => failed.subst (motive := LinkEffect.RowFailed lm.mem first.s2 first.at0) reads), apply6_keep_row inv address actions confirmed m hm nonzero asks first
        observed fun _ member same => one member same ▸ failed⟩
  · refine ⟨_, runs (.absent fun is => absurd (places.mp is) inside), apply6_keep_row inv address actions confirmed m hm nonzero asks first observed
      fun row member same => ?_⟩
    obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem member
    exact absurd same (first.hat0_ne i (by omega) _ (List.getElem?_eq_getElem bound))

end LinkLayerNdCore
