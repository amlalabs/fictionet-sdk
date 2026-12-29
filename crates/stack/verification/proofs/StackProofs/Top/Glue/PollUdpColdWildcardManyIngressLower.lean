import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollConfiguredBundlePacks
import StackProofs.Effect.Ingress.RouteTold

/-! # What Link and IP return from one native frame delivery

`Stack.deliver_frame` calls Link, IP and the upper layer in an order its
branch fixes. `LinkFrameCrossed` and `IpPacketCrossed` record that branch by
the native answers, with the exact boundary events it appends. Their result is
collected in `IngressLowerReturn`, whose fields are again the premises the next
frame needs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams fictionet_interface_packets fictionet_interface_frames
open Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The upper layer's refusal as IP takes it, if it answered one. -/
def ipRefusalCrossed (refusal : Option (layer.PairRefusal (Up (Datagram (Slice U8)) (Errored (Slice U8)))
    (PortUnreachable (Datagram (Slice U8))))) : List IpEv :=
  refusal.toList.map fun why => .above (.refusal why)

/-- The path report the upper layer took, as IP's `pathTooBig` call. -/
def ipLessonCrossed : Option TooBig → List IpEv
  | none => []
  | some report => [.above (.call (.pathTooBig report)), .up (.answer .taken)]

section Crossed

variable {R MB : Usize} {S : Type} (upper : Upper S)

/-- The native branch `deliver_ip_packet` took, the refusal it answered to
Link, and what crossed IP's boundaries in it, in order. IP hears a held
record's refusal and release before the path report: that is the order the RFC
log has, and telling IP commutes with its release. -/
inductive IpPacketCrossed (ip : StackDriven.IpState R MB) (before : S) (now : U64)
    (packet : ToIp (Slice U8)) : Option Taken → List IpEv → Prop where
  | taken {reached} (arrived : (ipTakes R MB).arrive ip now packet = ok (.Done, reached)) :
      IpPacketCrossed ip before now packet none [.below packet]
  | untaken {reached} (arrived : (ipTakes R MB).arrive ip now packet = ok (.Done, reached)) :
      IpPacketCrossed ip before now packet none [.offered packet]
  | refused {reached why} (arrived : (ipTakes R MB).arrive ip now packet = ok (.Refused why, reached)) :
      IpPacketCrossed ip before now packet (some why) [.below packet, .down (.refusal why)]
  | up {told reached record refusal handed}
      (told_first : StackEffect.RouteTold upper ip now before told)
      (arrived : (ipTakes R MB).arrive ip now packet = ok (.Up record, reached))
      (kind : is_error record = ok false)
      (delivered : upper.arrive told now record = ok (refusal, handed)) :
      IpPacketCrossed ip before now packet none
        (.below packet :: .up (.record record) :: ipRefusalCrossed refusal)
  | upError {told reached record refusal handed lesson after}
      (told_first : StackEffect.RouteTold upper ip now before told)
      (arrived : (ipTakes R MB).arrive ip now packet = ok (.Up record, reached))
      (kind : is_error record = ok true)
      (delivered : upper.arrive told now record = ok (refusal, handed))
      (learned : upper.too_big_taken handed = ok (lesson, after)) :
      IpPacketCrossed ip before now packet none
        (.below packet :: .up (.record record) :: (ipRefusalCrossed refusal ++ ipLessonCrossed lesson))
  | heldEmpty {told reached lesson after}
      (told_first : StackEffect.RouteTold upper ip now before told)
      (arrived : (ipTakes R MB).arrive ip now packet = ok (.Held, reached))
      (read : (ipTakes R MB).held reached = ok none)
      (learned : upper.too_big_taken told = ok (lesson, after)) :
      IpPacketCrossed ip before now packet none
        (.below packet :: .released :: ipLessonCrossed lesson)
  | held {told reached record refusal handed lesson after}
      (told_first : StackEffect.RouteTold upper ip now before told)
      (arrived : (ipTakes R MB).arrive ip now packet = ok (.Held, reached))
      (read : (ipTakes R MB).held reached = ok (some record))
      (delivered : upper.arrive told now record = ok (refusal, handed))
      (learned : upper.too_big_taken handed = ok (lesson, after)) :
      IpPacketCrossed ip before now packet none
        (.below packet :: .up (.record record) :: (ipRefusalCrossed refusal ++ ipLessonCrossed lesson))

/-- The native branch `Stack.deliver_frame` took at Link, with what crossed
Link's boundaries and IP's. Link never answers `Held`. -/
inductive LinkFrameCrossed (start : stackOn! lm R MB) (before : S) (frame : Slice U8) :
    List PollLinkEv → List IpEv → Prop where
  | taken {link} (arrived : lm.takes.arrive start.link start.last_now { bytes := frame } = ok (.Done, link)) :
      LinkFrameCrossed start before frame [.below { bytes := frame }] []
  | untaken {link} (arrived : lm.takes.arrive start.link start.last_now { bytes := frame } = ok (.Done, link)) :
      LinkFrameCrossed start before frame [.offered { bytes := frame }] []
  | refused {link why}
      (arrived : lm.takes.arrive start.link start.last_now { bytes := frame } = ok (.Refused why, link)) :
      LinkFrameCrossed start before frame [.below { bytes := frame }, .down (.refusal why)] []
  | up {link packet refusal ipEvents}
      (arrived : lm.takes.arrive start.link start.last_now { bytes := frame } = ok (.Up packet, link))
      (crossed : IpPacketCrossed upper start.ip before start.last_now packet refusal ipEvents) :
      LinkFrameCrossed start before frame
        (.below { bytes := frame } :: .up (.record packet) ::
          refusal.toList.map fun why => .above (.refusal why)) ipEvents

/-- The lower state one native frame returns: Link's and IP's relations on the
reached `final.link` and `final.ip`, over the logs and histories they had with
`linkEvents`, `linkCrossed`, `ipEvents` and `ipCrossed` appended. -/
structure IngressLowerReturn {E : Type} {linkBase : lm.State} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : StartSix) (ctor : Whole.State → Prop)
    (start final : stackOn! lm R MB) (before : S) (frame : Slice U8)
    (linkLog : List E) (linkHistory : List PollLinkEv)
    (ipLog : List IpNativeRoutedEv) (ipHistory : List IpEv)
    (linkEvents : List E) (linkCrossed : List PollLinkEv)
    (ipEvents : List IpNativeRoutedEv) (ipCrossed : List IpEv) : Prop where
  crossed : LinkFrameCrossed upper start before frame linkCrossed ipCrossed
  link : pack.Rel₁ final.link (linkLog ++ linkEvents) (linkHistory ++ linkCrossed)
  ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor final.ip (ipLog ++ ipEvents) (ipHistory ++ ipCrossed)
  linkAt : pack.r₁.At (pack.r₁.clock linkLog start.last_now) linkEvents
  linkOnTime : OnTime pack.r₁ linkLog linkEvents
    (pack.r₁.clock linkLog start.last_now) (pack.r₁.clock linkLog start.last_now)
  ipAt : (ipNativeRoutedRfc ipCfg e4 g4 g6 six).At (callTime start.last_now) ipEvents
  ipOnTime : OnTime (ipNativeRoutedRfc ipCfg e4 g4 g6 six) ipLog ipEvents
    (callTime start.last_now) (callTime start.last_now)
  lastNow : final.last_now = start.last_now
  clock : final.ip.host.now.val ≤ callTime final.last_now
  settled : Stack.sync_link_due lm.mem { start with link := final.link, ip := final.ip } = ok final

end Crossed

end StackGlue.Poll
