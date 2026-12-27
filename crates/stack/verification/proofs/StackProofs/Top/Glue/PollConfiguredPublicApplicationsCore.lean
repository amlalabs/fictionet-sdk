import StackProofs.Top.Glue.PollEntryIpNativeExpire
import StackProofs.Top.Glue.PollAdmittedClockNativeConcrete
import StackProofs.Top.Glue.PollEntryIpNativeHeader
import StackProofs.Top.Glue.PollEntryIpNativePrepare

/-! # Empty route tables and the Link relation of each medium

Defines `IpNativeEmptyRoutes`, assembles `IpNativeAdmittedOperations` from it and an arrival clause
(`ipNativeAdmittedOperations_of_empty_routes`), and shows which relation `configuredLinkRelForMedium` is for
IPv6-capable Ethernet, IPv6-disabled Ethernet and bare IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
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

variable {R MB : Usize}

/-- Live empty-route predicate for an IP state (both IPv4 and IPv6 static route
tables empty). -/
def IpNativeEmptyRoutes (s : StackDriven.IpState R MB) : Prop :=
  liveRoutes4 s = [] ∧ liveRoutes6 s = []

/-- An empty `liveRoutes4` slice implies `routes4_len = 0#usize` because the
backed IPv4 route table has fixed capacity 8. -/
theorem routes4_len_eq_zero_of_liveRoutes4_nil {s : StackDriven.IpState R MB}
    (hEmpty : liveRoutes4 s = []) :
    s.host.routes4_len = 0#usize := by
  have hLen : s.host.routes4.val.length = 8 := s.host.routes4.property
  have hTake : (s.host.routes4.val.take s.host.routes4_len.val).length = 0 := by
    rw [← liveRoutes4, hEmpty]
    rfl
  rw [List.length_take, hLen] at hTake
  have hZero : s.host.routes4_len.val = 0 := by omega
  exact UScalar.eq_of_val_eq hZero

/-- Standalone arrival-continuation clause matching
`IpNativeAdmittedOperations.arrive` across the full native `68..65535` MTU range. -/
def IpNativeArriveClause (R MB : Usize)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : IpLayerTop.StartSix) (ctor : Whole.State → Prop) : Prop :=
  ∀ {s l h} (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)),
    IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
    s.host.now.val ≤ callTime now →
    let m := StackDriven.Prepare.ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
          ∃ s'' es', m.refused s' now why = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
        ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
          Rel s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

/-- Full-range (`68..65535`) `IpNativeAdmittedOperations` assembly from the
verified empty-route header and prepare theorems together with the explicit live
empty-route predicate and arrival continuation hook. -/
theorem ipNativeAdmittedOperations_of_empty_routes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : IpLayerTop.StartSix} {ctor : Whole.State → Prop}
    (arrive : IpNativeArriveClause R MB c₀ e4₀ g4 g6 six₀ ctor)
    (emptyRoutes : ∀ {s l h},
      IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      IpNativeEmptyRoutes s) :
    IpNativeAdmittedOperations R MB c₀ e4₀ g4 g6 six₀ ctor where
  expire := fun now rel hClk => ipNativeEvolvedRel_expire_of_routes4_empty now rel hClk
    (routes4_len_eq_zero_of_liveRoutes4_nil (emptyRoutes rel).1)
  arrive := arrive
  header := fun rq rel =>
    ipNativeEvolvedRel_header_of_empty_routes rq rel (triedRoutes4_eq_nil.mpr (emptyRoutes rel).1)
      (triedRoutes6_eq_nil.mpr (emptyRoutes rel).2)
  prepare := fun now rel hClk =>
    ipNativeEvolvedRel_prepare_spec_of_routes4_empty now rel hClk
      (routes4_len_eq_zero_of_liveRoutes4_nil (emptyRoutes rel).1)

/-- Medium specialization of `configuredLinkRelForMedium` to IPv6-capable Ethernet. -/
theorem configuredLinkRelForMedium_eth_v6
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    (hEth : medium = .Ethernet) (h1280 : 1280 ≤ deviceMtu.val) :
    configuredLinkRelForMedium cfg deviceMtu medium = Unlimited (LinkConfigRel cfg) := by
  subst hEth
  simp only [configuredLinkRelForMedium, h1280, ↓reduceIte]

/-- Medium specialization of `configuredLinkRelForMedium` to IPv6-disabled Ethernet. -/
theorem configuredLinkRelForMedium_eth_disabled_v6
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    (hEth : medium = .Ethernet) (hLt : deviceMtu.val < 1280) :
    configuredLinkRelForMedium cfg deviceMtu medium = Unlimited (DisabledV6EthConfigRel cfg) := by
  subst hEth
  have hNot : ¬ 1280 ≤ deviceMtu.val := by omega
  simp only [configuredLinkRelForMedium, hNot, ↓reduceIte]

/-- Medium specialization of `configuredLinkRelForMedium` to bare IP. -/
theorem configuredLinkRelForMedium_bare_ip
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    (hIp : medium = .Ip) :
    configuredLinkRelForMedium cfg deviceMtu medium = Unlimited (BareIpConfigRel cfg) := by
  subst hIp
  rfl

end EmptyRouteIpOperations

#print axioms routes4_len_eq_zero_of_liveRoutes4_nil
#print axioms ipNativeAdmittedOperations_of_empty_routes
#print axioms configuredLinkRelForMedium_eth_v6
#print axioms configuredLinkRelForMedium_eth_disabled_v6
#print axioms configuredLinkRelForMedium_bare_ip

end StackGlue.Poll
