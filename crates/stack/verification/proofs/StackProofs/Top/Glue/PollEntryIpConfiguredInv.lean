import StackProofs.Top.Glue.PollEntryIpConfiguredState
import IpLayer.Lemmas.NativeOwedAnswers
import StackProofs.Top.Glue.PollNativeConfigureGateway
import IpLayer.Lemmas.Reconfig.Inv

/-! The six addresses IP has room for (`SixFitBounds`), and the whole list of them as IP's setters read it. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open IpLayerSix (addsSix reportedSix installedSix)

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedInvariant

variable {im : IpMemory}

/-- The three `SixFit` bounds not enforced by `Stack.configure` itself (which
clips `addrs6_len` to `IFACE_MAX_ADDR_COUNT = 8`, whereas `Host.v6` has 4 slots
and IPv6 activation requires `mtu ≥ 1280`). `SixFit.valid` holds unconditionally
from `Stack.configure`'s `Ip.addrs_valid` check. -/
structure SixFitBounds (ip : StackDriven.IpState im) : Prop where
  limit : ip.host.six.len.val ≤ ip.host.address_limits.2.val
  arena : ip.host.six.len.val ≤ 4
  mtu : ip.host.six.len.val ≠ 0 → 1280 ≤ ip.host.config.mtu.val

private theorem assigned_count_le (six : Configured6) (small : six.len.val ≤ 8) :
    (IpLayerSix.assignedFrom six 0).length ≤ six.len.val := by
  rw [IpLayerSix.assignedFrom, List.length_append]
  exact IpLayerSix.assignedFrom_length_le six small

theorem ConfiguredSix.to_sixRel {six : Configured6} {e6 : Addresses6} {gateway6 : U128} {room : Nat}
    {v : Whole.Six} (h : ConfiguredSix six e6 gateway6 room v) (small : six.len.val ≤ 8)
    (fits : six.len.val ≤ room) : SixRel six e6 gateway6 v where
  configured := h.configured; networks := h.networks; duplicates := h.duplicates; held := h.held; gateway := h.gateway; router := h.router
  default := h.default
  held_assigned := by
    rw [h.held_assigned, List.take_of_length_le]
    rw [IpLayerReconfig.assigned_configuredOf six v h.configured, List.length_map]
    exact (assigned_count_le six small).trans fits

end EvolvedInvariant

variable {im : IpMemory}

end StackGlue.Poll
