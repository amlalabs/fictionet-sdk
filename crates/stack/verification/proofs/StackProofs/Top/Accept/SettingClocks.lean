import IpLayer.Top.Runs.OwedHops4
import StackProofs.Top.Accept.LastNow
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # No clock on IP's record is ahead of the stack

The events of IP's record are no later than the time of the stack (`ip_times`). IP checks its owed messages again at a
clock when its addresses, its routes or `any_ip` change, which is no later either (`setting_clock_le`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile}

theorem _root_.StackGlue.Poll.PublicReached.ip_times {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    {e : IpNativeRoutedEv} (logged : e ∈ m.ipLog) {t : Nat} (time : ipNativeRoutedTime m.base.ipCfg e = some t) :
    t ≤ Machines.callTime state.ifaceState.stack.last_now := by
  obtain ⟨⟨_, _, _, _, _, _, at_⟩, clock⟩ := reached.ipRel
  have last := le_latest_of_mem (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) t m.ipLog ⟨e, logged, time⟩
  rw [← at_.now_eq] at last
  exact last.trans clock

/-- At a reached state the later clock of the stack and IP is the stack's. -/
private theorem later_clock {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    (core.cmp.impls.OrdU64.max state.ifaceState.stack.last_now state.ifaceState.stack.ip.host.now).val ≤
      state.ifaceState.stack.last_now.val := by
  rw [core.cmp.impls.OrdU64.max_val]
  exact max_le le_rfl (reached.ipRel.2.trans (Nat.min_le_left _ _))

/-- Nor is it later once IP's clock has reached the time of the call. -/
private theorem clocked_later_clock {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    (core.cmp.impls.OrdU64.max state.ifaceState.stack.last_now (clocked state.ifaceState.stack).ip.host.now).val ≤
      state.ifaceState.stack.last_now.val := by
  rw [core.cmp.impls.OrdU64.max_val, clocked_now, Machines.callNow_val]
  exact max_le le_rfl (max_le (reached.ipRel.2.trans (Nat.min_le_left _ _)) (Nat.min_le_left _ _))

theorem setting_clock_le {before after : p.State} {call : PublicCall p before after} {m : PublicModel p}
    {seen : List (PublicObservation p)} (reached : PublicReached p before m) (low : call.LowerShown seen)
    {e : IpNativeRoutedEv} (here : e ∈ PublicObservation.ipSteps seen) {t : U64} (clock : e.settingClock = some t) :
    t.val ≤ after.ifaceState.stack.last_now.val := by
  have grows : _ ≤ after.ifaceState.stack.last_now.val := last_now_grows reached call
  cases call <;> simp only [PublicCall.LowerShown] at low
  case poll | pollEgress | pollIngressSingle | pollMaintenance =>
    obtain ⟨_, low⟩ := low
    cases e with
    | evolved e =>
      cases e with
      | commit change =>
        cases clock
        obtain ⟨-, _, _, _, at_, -, -, same, rfl⟩ := low.commitOfRoutes change here
        exact same ▸ clocked_later_clock at_
      | setting ev => exact absurd rfl (low.noIpSetting _ here ev)
      | _ => cases clock
    | _ => cases clock
  case setIpAddrs answer _ _ _ =>
    cases answer with
    | false => rw [(low.2.2.1 rfl).2] at here; cases here
    | true =>
      rcases low.2.2.2 rfl with ⟨-, -, none_⟩ | ⟨-, _, _, one⟩
      · rw [none_] at here; cases here
      rw [one] at here
      rcases List.mem_cons.mp here with rfl | here
      · cases clock
      cases List.mem_singleton.mp here
      cases clock
      exact (clocked_later_clock reached).trans grows
  case setAnyIp =>
    rw [low.2] at here
    cases List.mem_singleton.mp here
    cases clock
    exact (later_clock reached).trans grows
  case setHardwareAddr | learnNeighbour4 => rw [low.1] at here; cases here
  all_goals
    rw [low.2] at here
    first
      | (cases List.mem_singleton.mp here; cases clock)
      | cases here

#print axioms setting_clock_le

end StackAccept
