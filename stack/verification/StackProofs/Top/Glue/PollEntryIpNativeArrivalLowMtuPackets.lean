import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4Frag
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Acquiring
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Whole

open Aeneas Aeneas.Std
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The remaining low-MTU packet proof is addressed IPv4 fragmentation.
Whole IPv4, unaddressed IPv4 acquisition and all IPv6 arrivals use their
proved native arrival theorems. -/
theorem ipNativeLowMtuPacketObligation_of_v4_fragment
    {R MB : Usize} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    (fragment : ∀ {c e4 e6 r4 r6 s l h st} (now : U64) (p : Slice U8)
        (link : fictionet_interface_packets.LinkCast),
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      c₀.mtu.val < 576 →
      IpEvolvedArriveReady c e4 r4 r6 s st now →
      Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) →
      ¬ Whole4 (wire p.val) →
      IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link))) :
    IpNativeLowMtuPacketObligation R MB c₀ e4₀ g4 g6 six₀ ctor where
  v4Addressed := by
    intro c e4 e6 r4 r6 s l h st now p link atSt low ready _
    by_cases addressed : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
    · by_cases whole : Whole4 (wire p.val)
      · exact ipNativeEvolvedAt_arrive_v4_whole_of_lt_576 now p link atSt low ready addressed whole
      · exact fragment now p link atSt low ready addressed whole
    · exact ipNativeEvolvedAt_arrive_v4_acquiring_or_drop now p link atSt low addressed
  v6MulticastAccepted := ipNativeEvolvedAt_arrive_v6_multicast_of_lt_576

/-- All packet families admitted at low native MTUs satisfy the arrival
obligation, including IPv4 fragment expiry and completed reassembly. -/
theorem ipNativeLowMtuPacketObligation
    {R MB : Usize} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} :
    IpNativeLowMtuPacketObligation R MB c₀ e4₀ g4 g6 six₀ ctor :=
  ipNativeLowMtuPacketObligation_of_v4_fragment ipNativeEvolvedAt_arrive_v4_fragment_of_lt_576

/-- The routed IP clock specification across the native MTU range. Arrival
uses the live-route clock and IPv6 fit laws, including for low-MTU packets.
Header and prepare use the native route and path cache laws. -/
theorem ipNativeEvolvedRel_admittedClockSpec_full_range
    {R MB : Usize} (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (routes : IpNativeHighMtuLiveRouteObligations R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none := by
  apply ipNativeEvolvedRel_admittedClockSpec c₀ e4₀ g4 g6 six₀ ctor
  refine { arrive := ?_, header := ?_, prepare := ?_ }
  · intro s l h now b related clock
    have fit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
      cases b with
      | Parameters _ | Address _ => exact routes.sixFit related
      | Packet _ | Unreachable _ => trivial
    obtain ⟨c, e4, e6, r4, r6, state, relatedAt⟩ := related
    exact ipNativeEvolvedRel_arrive_full_range now b relatedAt
      (routes.arriveReady now relatedAt clock) fit (fun _ => ipNativeLowMtuPacketObligation)
  · intro s l h request related
    exact ipNativeEvolvedRel_header_of_static_obligation request related (routes.headerStatic request related)
  · intro s l h now related clock
    obtain ⟨c, e4, e6, r4, r6, state, relatedAt⟩ := related
    obtain ⟨out, next, events, prepared, clean, atClock, someOut, noOut⟩ :=
      ipNativeEvolvedCleanRel_prepare_spec now
        ⟨c, e4, e6, r4, r6, state, relatedAt, routes.prepareClean relatedAt⟩ clock
    exact ⟨out, next, events, prepared, clean.toNative, atClock, someOut, noOut⟩

#print axioms ipNativeEvolvedRel_admittedClockSpec_full_range
#print axioms ipNativeLowMtuPacketObligation
#print axioms ipNativeLowMtuPacketObligation_of_v4_fragment

end StackGlue.Poll
