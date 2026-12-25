import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressExpire
import StackProofs.Top.Glue.PollNativeOwedExpireConfig

/-! # The end of the overdue reassemblies in a public poll

Where the device was full the interface ends the reassemblies past their deadline. IP's log
shows it alone: it sends nothing, and no transport hears of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- It returns at every reached state. -/
theorem PublicReached.expire_returns {s : p.State} {m : PublicModel p} (reached : PublicReached p s m) :
    ∃ ip, fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem p.R p.MB) s.ifaceState.stack.ip
      s.ifaceState.stack.last_now = ok ip := by
  rcases reached.lower.lower with staged | aligned
  · obtain ⟨ip, _, ran, _⟩ := ipNativeUnifiedRel_expireAt s.ifaceState.stack.last_now staged.ip staged.clock
    exact ⟨ip, ran⟩
  · obtain ⟨ip, _, ran, _⟩ := ipNativeUnifiedRel_expireAt s.ifaceState.stack.last_now aligned.ip aligned.clock
    exact ⟨ip, ran⟩

theorem public_expire_law (p : PublicProfile) : PublicExpireLaw p := by
  intro before ip ended m at_
  obtain ⟨ie, lower, ipQuiet, timed⟩ := at_.lower.lower.expire (ip := ip) ended
  have ⟨quiet, stamped⟩ : ipOwedOutputs ie = [] ∧
      Stamped m.ipRules m.ipLog before.ifaceState.stack.last_now (m.ipLog ++ ie) := by
    have read {first last : StackDriven.IpState p.R p.MB} (here : IpNativeUnifiedRel m.base.ipCfg [] [] []
        publicInitialSix m.base.ipStart first m.ipLog m.ipEvents) (there : IpNativeUnifiedRel m.base.ipCfg [] [] []
        publicInitialSix m.base.ipStart last (m.ipLog ++ ie) m.ipEvents) : ipOwedOutputs ie = [] ∧
        Stamped m.ipRules m.ipLog before.ifaceState.stack.last_now (m.ipLog ++ ie) :=
      ⟨ipOwed_quiet (more := []) here (by rw [List.append_nil]; exact there) rfl,
        (here.calledInTime there timed).stamped⟩
    rcases at_.lower.lower with staged | aligned <;> rcases lower with staged' | aligned'
    · exact read staged.ip staged'.ip
    · exact read staged.ip aligned'.ip
    · exact read aligned.ip staged'.ip
    · exact read aligned.ip aligned'.ip
  have alone : LowerAlone [] [] := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  refine .lower_alone (owed := ⟨ip⟩) (applied := m.applied) (target := m.linkTarget) (le := []) (ie := ie) at_ ?_ alone
    rfl rfl rfl rfl ipQuiet (fun _ here => nomatch here) (by rw [List.append_nil]; exact .refl _ _) stamped
    (fun _ here => nomatch here)
    ⟨(ipOwedOutputs_append _ _).trans (by rw [quiet, List.append_nil]), alone.units rfl⟩
  refine ⟨?_, at_.lower.ready.expire ended,
    ⟨at_.lower.sources.1, at_.lower.sources.2, at_.lower.sources.3, at_.lower.sources.4⟩,
    at_.lower.anyIpCopied.trans (by rw [native_ip_expire_keeps_config ended]), at_.lower.medium, at_.lower.marked,
    at_.lower.deviceMtu, at_.lower.maxTime, at_.lower.timeRead,
    at_.lower.installed.of_same (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ended)).settled, ⟨rfl⟩⟩
  simp only [PublicModel.lowerWent, List.append_nil]
  exact lower

#print axioms public_expire_law

end StackGlue.Poll
