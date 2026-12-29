import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.HostParts
import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollAdmittedClockNativeConcrete
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeLowerQuietCache

/-! # Empty route tables and the Link relation of each medium

Defines `IpNativeEmptyRoutes`, and shows which relation `configuredLinkRelForMedium` is for
IPv6-capable Ethernet, IPv6-disabled Ethernet and bare IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open LinkLayerForm

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace StackGlue.Poll

section EmptyRouteIpOperations

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory}

/-- Live empty-route predicate for an IP state (both IPv4 and IPv6 static route
tables empty). -/
def IpNativeEmptyRoutes (s : StackDriven.IpState im) : Prop :=
  liveRoutes4 s = [] ∧ liveRoutes6 s = []

/-- An empty `liveRoutes4` slice implies `routes4_len = 0#usize` because the
backed IPv4 route table has fixed capacity 8. -/
theorem routes4_len_eq_zero_of_liveRoutes4_nil {s : StackDriven.IpState im}
    (hEmpty : liveRoutes4 s = []) :
    s.host.routes4_len = 0#usize := by
  have hLen : s.host.routes4.val.length = 8 := s.host.routes4.property
  have hTake : (s.host.routes4.val.take s.host.routes4_len.val).length = 0 := by
    rw [← liveRoutes4, hEmpty]
    rfl
  rw [List.length_take, hLen] at hTake
  have hZero : s.host.routes4_len.val = 0 := by omega
  exact UScalar.eq_of_val_eq hZero

/-- Medium specialization of `configuredLinkRelForMedium` to IPv6-capable Ethernet. -/
theorem configuredLinkRelForMedium_eth_v6
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    (hEth : medium = .Ethernet) (h1280 : 1280 ≤ deviceMtu.val) :
    configuredLinkRelForMedium (lm := lm) cfg deviceMtu medium = Unlimited (LinkConfigRel cfg) := by
  subst hEth
  simp only [configuredLinkRelForMedium, h1280, ↓reduceIte]

/-- Medium specialization of `configuredLinkRelForMedium` to IPv6-disabled Ethernet. -/
theorem configuredLinkRelForMedium_eth_disabled_v6
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    (hEth : medium = .Ethernet) (hLt : deviceMtu.val < 1280) :
    configuredLinkRelForMedium (lm := lm) cfg deviceMtu medium = Unlimited (DisabledV6EthConfigRel cfg) := by
  subst hEth
  have hNot : ¬ 1280 ≤ deviceMtu.val := by omega
  simp only [configuredLinkRelForMedium, hNot, ↓reduceIte]

/-- Medium specialization of `configuredLinkRelForMedium` to bare IP. -/
theorem configuredLinkRelForMedium_bare_ip
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    (hIp : medium = .Ip) :
    configuredLinkRelForMedium (lm := lm) cfg deviceMtu medium = Unlimited (BareIpConfigRel cfg) := by
  subst hIp
  rfl

end EmptyRouteIpOperations

#print axioms routes4_len_eq_zero_of_liveRoutes4_nil
#print axioms configuredLinkRelForMedium_eth_v6
#print axioms configuredLinkRelForMedium_eth_disabled_v6
#print axioms configuredLinkRelForMedium_bare_ip

end StackGlue.Poll
