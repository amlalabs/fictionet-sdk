import StackProofs.Top.Accept.LastNow
import StackProofs.Top.Glue.ListenerStepCall
import StackProofs.Top.Glue.PollNetTraceCallSaw
import StackProofs.Top.Glue.PollNetTraceStepLowerStamped

/-! # After public calls no time on IP's record is ahead of the stack's clock -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {first last : p.State} {m : PublicModel p}

/-- No time on IP's record is ahead of the stack's clock. -/
private def IpEarly (state : p.State) (m : PublicModel p) : Prop :=
  m.ipRules.latest m.ipLog ≤ callTime state.ifaceState.stack.last_now

private theorem ip_early_one (call : PublicCall p first last) (one : call.onListener = false) (reached : PublicReached p first m)
    (early : IpEarly first m) : ∃ n, PublicReached p last n ∧ IpEarly last n := by
  obtain ⟨next, _, _, _, saw, ordered, there⟩ := public_call_saw reached call one
  have follows := ordered.valid.follows
  have grows : callTime first.ifaceState.stack.last_now ≤ callTime last.ifaceState.stack.last_now := Nat.le_min.mpr
      ⟨(Nat.min_le_left _ _).trans (last_now_grows reached call), Nat.min_le_right _ _⟩
  obtain ⟨T, now, es, grown, at_, -⟩ : ∃ T, callTime T ≤ callTime last.ifaceState.stack.last_now ∧ PublicIpAt m T
      next.ipLog := by
    cases kind : call.isPoll with
    | true => exact ⟨_, le_rfl, (saw.of_poll kind).2.ip⟩
    | false => exact ⟨_, grows, (saw.lowerStamped kind follows reached there).2⟩
  refine ⟨next, there, ?_⟩
  unfold IpEarly PublicModel.ipRules
  rw [grown, follows.base, IpLayerTop.latest_append]
  exact max_le (early.trans grows) ((IpLayerTop.latest_le_of_at _ _ _ at_).trans now)

theorem ip_latest_of_trace (calls : PublicTrace p first last) (reached : PublicReached p first m)
    (kept : PublicTcpTableKept p first.sockets.tcp)
    (early : m.ipRules.latest m.ipLog ≤ callTime first.ifaceState.stack.last_now) :
    ∃ n, PublicReached p last n ∧ n.ipRules.latest n.ipLog ≤ callTime last.ifaceState.stack.last_now := by
  induction calls generalizing m with
  | nil => exact ⟨m, reached, early⟩
  | cons call _ ih =>
    have ⟨_, there, early⟩ := match on : call.onListener with
      | false => ip_early_one call on reached early
      | true => call.along_listener (I := IpEarly) on reached kept (fun _ _ _ early => early)
          (fun call one reached _ => ip_early_one call one reached) early
    exact ih there (reached.tcpTableKept kept call) early

end StackAccept
