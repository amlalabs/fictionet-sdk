import StackProofs.Top.Accept.LastNow
import StackProofs.Top.Glue.PollNetTraceCallSaw
import StackProofs.Top.Glue.PollNetTraceStepLowerStamped

/-! # After public calls no time on IP's record is ahead of the stack's clock -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

theorem ip_latest_of_trace {p : PublicProfile} {first last : p.State} (calls : PublicTrace p first last) {m : PublicModel p}
    (reached : PublicReached p first m) (early : m.ipRules.latest m.ipLog ≤ callTime first.ifaceState.stack.last_now) :
    ∃ n, PublicReached p last n ∧ n.ipRules.latest n.ipLog ≤ callTime last.ifaceState.stack.last_now := by
  induction calls generalizing m with
  | nil => exact ⟨m, reached, early⟩
  | @cons before middle _ call _ ih =>
    obtain ⟨next, _, _, _, saw, ordered, there⟩ := public_call_saw reached call
    have follows := ordered.valid.follows
    have grows : callTime before.ifaceState.stack.last_now ≤ callTime middle.ifaceState.stack.last_now := Nat.le_min.mpr
        ⟨(Nat.min_le_left _ _).trans (last_now_grows reached call), Nat.min_le_right _ _⟩
    obtain ⟨T, now, es, grown, at_, -⟩ : ∃ T, callTime T ≤ callTime middle.ifaceState.stack.last_now ∧ PublicIpAt m T
        next.ipLog := by
      cases kind : call.isPoll with
      | true => exact ⟨_, le_rfl, (saw.of_poll kind).2.ip⟩
      | false => exact ⟨_, grows, (saw.lowerStamped kind follows reached there).2⟩
    refine ih there ?_
    unfold PublicModel.ipRules
    rw [grown, follows.base, IpLayerTop.latest_append]
    exact max_le (early.trans grows) ((IpLayerTop.latest_le_of_at _ _ _ at_).trans now)

end StackAccept
