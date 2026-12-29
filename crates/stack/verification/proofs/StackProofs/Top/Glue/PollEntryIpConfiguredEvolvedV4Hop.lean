import IpLayer.Top.Routed.StaticHop4
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import IpLayer.Top.Report4
import IpLayer.Top.Error4.Cut
import IpLayer.Lemmas.Host.BroadcastHop4
import IpLayer.Top.Routed.PathsHop

/-! IPv4 static routes of the longest prefix: none is a broadcast address in a tie (`Routes4NoBcastTie`), and where a router
is selected, one matches. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedV4HopBridge

variable {im : IpMemory}

/-- Two longest-prefix static IPv4 route matches for the same destination and
time agree on whether their gateway is a broadcast address of `e4`. Trivially
true when `r4 = []`, when all static routes have non-broadcast gateways, or
when no two active matching routes share the same prefix length with mixed
broadcast/unicast gateways. -/
def Routes4NoBcastTie (e4 : List Cidr4) (r4 : List routes.Route4) : Prop :=
  ∀ dst now (gw1 gw2 : BitVec 32),
    LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (some gw1) →
    LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (some gw2) →
    bcastHop4 e4 (UScalar.ofNat gw1.toNat (by have := gw1.isLt; change gw1.toNat ≤ 4294967295; omega)) =
      bcastHop4 e4 (UScalar.ofNat gw2.toNat (by have := gw2.isLt; change gw2.toNat ≤ 4294967295; omega))

theorem lpm4_some_ne_zero {r4 : List routes.Route4} {dst : BitVec 32} {now : Nat} {gw : U32}
    (h : LongestPrefixRoute4 (r4.map toSpecRoute4) dst now (some gw.bv)) : gw ≠ 0#u32 := by
  obtain ⟨r, _, hrm, hrg, _⟩ := h
  intro hz; apply hrm.2.2.1; rw [hrg, hz]; rfl

end EvolvedV4HopBridge

end StackGlue.Poll
