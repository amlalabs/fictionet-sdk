import StackProofs.Top.Glue.PollNetTraceReplay

/-! # A setting a reached state cannot leave yet

The IP relation in `PublicLowerReached` still has `any_ip` off. So the stack's copy is
off too, and turning it on has no law until the relation takes that event. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

theorem PublicLowerReached.any_ip_off {s : p.Iface} {m : PublicModel p} (lower : PublicLowerReached p s m) :
    s.stack.ip.host.config.any_ip = false := by
  have ip : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart s.stack.ip m.ipLog m.ipEvents := by
    rcases lower.lower with staged | still
    · exact staged.ip
    · exact still.ip
  obtain ⟨_, _, _, _, _, _, at_⟩ := ip
  have config : s.stack.ip.host.config = _ := at_.inv.shadowRouted.cfgEq
  rw [config]; exact at_.inv.shadowRouted.cfgOk.any_ip_off

/-- While the IP relation has `any_ip` off, so has the stack's copy. -/
theorem PublicLowerReached.sourcesValid {s : p.Iface} {m : PublicModel p} (lower : PublicLowerReached p s m) :
    StackUdpSourcesValid s.stack :=
  ⟨lower.sources.1, lower.sources.2, lower.sources.3, lower.sources.4, lower.anyIpCopied.trans lower.any_ip_off⟩

/-- `any_ip` on. -/
theorem setAnyIp_no_law {next : Stack p.R p.MB}
    (ran : Stack.set_any_ip before.ifaceState.stack true = ok next) (on : next.ip.host.config.any_ip = true) :
    ¬ (PublicCall.setAnyIp true next ran).Steps model := by
  rintro ⟨_, _, _, reached⟩
  exact Bool.noConfusion (on.symm.trans reached.lower.any_ip_off)

#print axioms PublicLowerReached.sourcesValid
#print axioms setAnyIp_no_law

end StackGlue.Poll
