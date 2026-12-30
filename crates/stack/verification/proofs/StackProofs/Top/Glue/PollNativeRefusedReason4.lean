import IpLayer.Top.Error4.Refusal
import StackProofs.Top.Glue.PollNativeErrorsCounted4

/-! # The answer to a refused IPv4 datagram is counted -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The call that answers a refused datagram counts the error it owes, among events that owe none. -/
theorem _root_.IpLayerTop.RefusedMessage4.counts {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {q : Whole.State} {before now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    {limit limit' : icmp.Limit} {owe : List StackBoundary.Frame} {pre tail : List IpNativeRoutedEv}
    {why : HandBack} {t : U64} {address : TakenAddress}
    (message : RefusedMessage4 cfg r4 r6 q now p link false limit limit' owe) (le : before ≤ now)
    (quietPre : errorTimes4 pre = []) (quietTail : errorTimes4 tail = []) (past : List Nat)
    (counted : ErrorsCounted limit before past) :
    ErrorsCounted limit' now
      (past ++ errorTimes4 (pre ++ [arrivalEv4 (.handBack4 now p link why owe) t address none] ++ tail)) := by
  have after := message.counted past (counted.kept le)
  rw [errorTimes4_append, errorTimes4_append, quietPre, quietTail, List.nil_append, List.append_nil, errorTimes4,
    List.filterMap_cons, errorTime4_arrivalEv4]
  cases owe with
  | nil => simpa [errorOf4] using after
  | cons _ _ => simpa [errorOf4] using after

end StackGlue.Poll
