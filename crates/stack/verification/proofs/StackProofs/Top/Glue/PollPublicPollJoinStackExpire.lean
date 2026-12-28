import StackProofs.Top.Glue.PollAppliedHeldQuiet
import StackProofs.Top.Glue.PollNativeOwedExpireConfig
import StackProofs.Top.Glue.PollNativeUnifiedIpCallsInTime
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollPublicStackStep
import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressExpire

/-! # The end of the overdue reassemblies in a public poll

Where the device was full the interface ends the reassemblies past their deadline. IP's log
shows it alone: it sends nothing, and no transport hears of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- At every reached state IP and the rules agree. -/
theorem PublicReached.ip_reached {s : p.State} {m : PublicModel p} (reached : PublicReached p s m) :
    IpReached s.ifaceState.stack.ip s.ifaceState.stack.last_now := by
  have of {ip : StackDriven.IpState p.R p.MB} {now : U64} {c₀ e4₀ g4 g6 six₀ ctor l h}
      (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h)
          (clock : ip.host.now.val ≤ callTime now) : IpReached ip now :=
    let ⟨_, _, _, _, _, _, at_⟩ := rel
    ⟨⟨_, _, _, at_.routedAt⟩, clock.trans_eq (callNow_val now).symm⟩
  rcases reached.lower.lower with staged | aligned
  exacts [of staged.ip staged.clock, of aligned.ip aligned.clock]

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
        (IpNativeUnifiedRel.calledInTime here there timed).stamped⟩
    rcases at_.lower.lower with staged | aligned <;> rcases lower with staged' | aligned'
    · exact read staged.ip staged'.ip
    · exact read staged.ip aligned'.ip
    · exact read aligned.ip staged'.ip
    · exact read aligned.ip aligned'.ip
  have alone : LowerAlone [] [] := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  refine .lower_alone (owed := ⟨ip⟩) (applied := m.applied) (target := m.linkTarget) (le := []) (ie := ie) at_ ?_ alone
    rfl rfl rfl rfl ipQuiet nofun (by rw [List.append_nil]; exact .refl _ _) stamped nofun
    ⟨⟨(ipOwedOutputs_append _ _).trans (by rw [quiet, List.append_nil]), alone.unasked rfl⟩, rfl, .same (List.append_nil _)⟩
  have went : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      (unlimitedStack { before.ifaceState.stack with ip }) m.linkTarget (m.linkLog ++ []) (m.linkEvents ++ [])
      (m.ipLog ++ ie) (m.ipEvents ++ []) := by
    simp only [List.append_nil]
    exact lower
  exact { at_.lower with
    lower := went, ready := at_.lower.ready.expire ended, sources := { at_.lower.sources with }
    anyIpCopied := at_.lower.anyIpCopied.trans (by rw [native_ip_expire_keeps_config ended])
    installed := at_.lower.installed.of_same
      (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ended)).settled
    owed := ⟨rfl⟩, called := StackStep.keeps_linkCalled (.untouched rfl) at_.lower.called
    held := .quiet (m := m) at_.lower went rfl nofun alone.linked ipQuiet
    arp := at_.lower.arp.frame rfl (List.append_nil _) rfl }

#print axioms public_expire_law

end StackGlue.Poll
