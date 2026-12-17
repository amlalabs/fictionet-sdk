import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedReached
import StackProofs.Top.Glue.PollPublicPollJoinIpCalls

/-! IP's law with the clause on its owed messages, with no premise on the native calls: each
keeps the book, and the slots of a reached IP layer are named by their keys. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem ipOwed_law {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    {ctor : Whole.State → Prop} {deviceMtu : U32} (mtu : c₀.mtu.val = deviceMtu.val) (before : IpOwedPoint R MB) :
    IpAdmittedClockSpec R MB (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpOwedRel c₀ e4₀ g4 g6 six₀ ctor before) (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true
      (some (linkSixNoticeMtuOk deviceMtu)) (some (fun s => Last6Fresh (liveRoutes6 s) s)) :=
  ipOwed_admittedClockSpec mtu (ipCallsKeep R MB) (fun live => live.reasmNamed6) before

#print axioms ipOwed_law

end StackGlue.Poll
