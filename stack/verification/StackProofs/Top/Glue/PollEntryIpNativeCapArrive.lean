import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuPackets
import StackProofs.Top.Glue.PollEntryIpNativeCapNotices
import StackProofs.Top.Glue.PollEntryLinkNoticeOff
import StackProofs.Top.Glue.PollNativeRouteFreeArrival

/-! # The clock specification of a host with no static route, on a link of any MTU

The link hands up a report on an IPv6 address only at an MTU of 1280 or more (`linkSixNoticeMtuOk`). With that,
anything arrives, whatever number of addresses is configured. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem ipNativeEmptyRoutesRel_admittedClockSpec_full_range
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) (ctor : Whole.State → Prop)
    (deviceMtu : U32) (same : deviceMtu.val = c₀.mtu.val) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEmptyRoutesRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true (some (linkSixNoticeMtuOk deviceMtu)) :=
  ipNativeEmptyRoutesRel_admittedClockSpec c₀ e4₀ g4 g6 six₀ ctor fun now b rel admitted known =>
    match b, known with
    | .Parameters p, _ => ipNativeEvolvedRel_notice_parameters_always now p rel.1
    | .Address r, enough => ipNativeEvolvedRel_notice_address_of_ge_1280 now r (same ▸ enough) rel.1
    | .Packet p, _ => ipNativeEmptyRoutesRel_arrive now (.Packet p) rel admitted trivial
        fun _ => ipNativeLowMtuPacketObligation
    | .Unreachable u, _ => ipNativeEmptyRoutesRel_arrive now (.Unreachable u) rel admitted trivial
        fun _ => ipNativeLowMtuPacketObligation

end StackGlue.Poll
