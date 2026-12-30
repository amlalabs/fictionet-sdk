import IpLayer.Top.Routed.InsideRefused
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderDecision
import StackProofs.Top.Glue.PollPublicPollJoinState

/-! # Link and IP at their histories

What a transport's turn starts from below the transports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p}

/-- Link and IP at their histories, ready for a transport's turn. -/
structure LowerAt (m : PublicModel p) (s : stackOn! p.link p.ip) : Prop where
  link : m.base.link.Rel₁ s.link m.linkLog m.linkEvents
  ip : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart s.ip m.ipLog m.ipEvents
  clock : s.ip.host.now.val ≤ callTime s.last_now

theorem PublicTurnReady.lowerAt {before : p.State} (ready : PublicTurnReady p before m) :
    LowerAt m (unlimitedStack before.ifaceState.stack) :=
  ⟨ready.lower.link, ready.lower.ip, ready.lower.clock⟩

theorem LowerAt.medium {s : stackOn! p.link p.ip} (at_ : LowerAt m s) : s.link.medium = m.base.medium := by
  have link := at_.link
  rw [m.base.linkRel] at link
  exact (configuredLinkRelForMedium_media link).1

/-- A packet for the host itself that waits would wait for the link too. -/
theorem LowerAt.header_of_local {i : p.Iface} (at_ : LowerAt m (unlimitedStack i.stack))
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (inside : fictionet_layer_ip.Host.header_local (ipMem p.ip) i.stack.ip.host rq = ok .Later) :
    (ipTakes p.ip).LayerInst.header i.stack.ip rq = ok (.Later, i.stack.ip) :=
  have ⟨_, _, _, _, _, _, unified⟩ := at_.ip
  layer_header_of_host (unified.inv.routed.header_of_local inside)

end StackGlue.Poll
