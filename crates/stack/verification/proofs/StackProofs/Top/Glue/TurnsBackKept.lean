import IpLayer.Top.WaitsInside
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollRoutesClock

/-! # Which packets stay inside the host does not change while its routing is kept -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List U32}
  {g6 : List U128} {six₀ : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop} {a b : stackOn! lm im}

/-- `Stack::turns_back` answers the same at two states of IP that read their routes at one time and have the same routing. -/
theorem turns_back_kept {c₁ e4₁ g4₁ g6₁ six₁ ctor₁ l h l' h'}
    (before : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor a.ip l h)
    (after : IpNativeUnifiedRel c₁ e4₁ g4₁ g6₁ six₁ ctor₁ b.ip l' h') (oldTime : IpRoutesNow a) (newTime : IpRoutesNow b)
    (clock : b.last_now = a.last_now) (hops : Keeps IpHostView.Routed (ipMem im) a.ip b.ip) (medium : b.link.medium = a.link.medium)
    (address : addresses.Address) : tx.Stack.turns_back lm.mem im.mem b address = tx.Stack.turns_back lm.mem im.mem a address := by
  obtain ⟨_, _, _, _, _, _, oldAt⟩ := before
  obtain ⟨_, _, _, _, _, _, newAt⟩ := after
  obtain ⟨v, old⟩ := IpReads.exists StackDriven.ipMem_laws a.ip
  obtain ⟨w, new, kept⟩ := hops v old
  have loopback : b.ip.host.config.loopback = a.ip.host.config.loopback := by
    rw [← new.config, ← old.config, show w.toIpAdmissionView = _ from kept]
  unfold tx.Stack.turns_back fictionet_layer_ip.Ip.loopback
  simp only [StackEffect.is_ip_medium_eq, loopback, medium,
    takes_local_kept (oldAt.inv.routed.admission_reads old) (newAt.inv.routed.admission_reads new) old new oldTime.2
      (clock ▸ newTime.2) kept address]

/-- `Host::takes_local` too. -/
theorem takes_local_still {c₁ e4₁ g4₁ g6₁ six₁ ctor₁ l h l' h'}
    (before : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor a.ip l h)
    (after : IpNativeUnifiedRel c₁ e4₁ g4₁ g6₁ six₁ ctor₁ b.ip l' h') (oldTime : IpRoutesNow a) (newTime : IpRoutesNow b)
    (clock : b.last_now = a.last_now) (hops : Keeps IpHostView.Routed (ipMem im) a.ip b.ip) (address : addresses.Address) :
    fictionet_layer_ip.Host.takes_local (ipMem im) b.ip.host address = fictionet_layer_ip.Host.takes_local (ipMem im) a.ip.host
        address := by
  obtain ⟨_, _, _, _, _, _, oldAt⟩ := before
  obtain ⟨_, _, _, _, _, _, newAt⟩ := after
  obtain ⟨v, old⟩ := IpReads.exists StackDriven.ipMem_laws a.ip
  obtain ⟨w, new, kept⟩ := hops v old
  exact takes_local_kept (oldAt.inv.routed.admission_reads old) (newAt.inv.routed.admission_reads new) old new oldTime.2
    (clock ▸ newTime.2) kept address

end StackGlue.Poll
