import LinkLayer.Top.KeepTime
import StackProofs.Top.Accept.CrossedLowerLeftOut

/-! # On Ethernet the link of a reached state keeps a learned pair for some time -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open StackAcceptJoin

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

theorem PublicReached.link_keeps (reached : PublicReached p state m)
    (ethernet : state.ifaceState.stack.link.medium = .Ethernet) : 0 < state.ifaceState.stack.link.keep_ms.val := by
  have medium : m.base.medium = .Ethernet := reached.lower.medium.symm.trans ethernet
  obtain ⟨_, -, stage, -⟩ := reached.arp_stage medium
  rw [m.base.linkClock_stage, medium] at stage
  by_cases ipv6 : 1280 ≤ m.base.mtu.val
  · rw [configuredLinkStage_ethernet ipv6] at stage
    exact stage.1.keeps
  · rw [configuredLinkStage_disabledV6 ipv6] at stage
    exact stage.1.keeps

#print axioms PublicReached.link_keeps

end StackGlue.Poll
