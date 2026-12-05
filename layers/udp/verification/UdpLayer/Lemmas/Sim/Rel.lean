import UdpLayer.Lemmas.Sim.Arrival
import UdpLayer.Lemmas.Rfc.Find

/-! # What UDP hands up and down, read as `rfc/udp`'s

`belowOf` reads what IP hands UDP as `rfc/udp`'s `FromIp`, `upRel` and
`downRel` what UDP hands up and down as its `Up` and `ToIp`, and
`pathNoticeOf` a path notice. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

/-- A path notice IP hands up (a PMTU that may be probed), read as `rfc/udp`'s
`PathNotice`. -/
def pathNoticeOf (n : fictionet_interface_datagrams.PathNotice) : Udp.Host.PathNotice :=
  ⟨toAddress n.source, toAddress n.destination, n.tos.val, n.mtu.val⟩

/-- What IP hands UDP, read as `rfc/udp`'s `FromIp`. -/
def belowOf : Took Bl Nr → Udp.Host.FromIp Msg
  | .never f => .sendError (ipSendRefusalOf f)
  | .record (.Upward (.Transport _ dg)) =>
      match dg.specific with
      | .Acquiring => .acquired (arrivalOf dg)
      | _ => .arrival (arrivalOf dg)
  | .record (.Upward (.Error _ e)) => .icmp (erroredOf e)
  | .record (.ProbeDue _ n) => .probeDue (pathNoticeOf n)

/-- What UDP hands up stands for this `rfc/udp` `Up`. -/
def upRel : Up' → Udp.Host.Up Msg → Prop
  | .record (.Icmp _ rp e), u => u = .result (.icmp (.passedUp (portOfRec rp) (icmpOf e)))
  | .record (.IpResult _ (.Refused f)), u => u = .result (.sendError (.passedUp (ipSendRefusalOf f)))
  | .record (.Sent (.Refused r)), u => u = .result (.send (.refused (udpSendRefusalOf r)))
  | .answer a, u => answerUp a u
  | _, _ => False

/-- What UDP hands down stands for this `rfc/udp` `ToIp`. -/
def downRel : Item Rd Rf → Udp.Host.ToIp → Prop
  | .unit rq octets, .send o =>
      o.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
      o.source = addrOcts rq.source ∧
      o.destination = addrOcts rq.destination ∧
      o.protocol = rq.protocol.val ∧
      o.tos = rq.tos.val ∧
      o.hopLimit = rq.hop_limit.map (·.val) ∧
      o.dontFragment = rq.dont_fragment ∧
      o.initializing = rq.initializing ∧
      o.receiverLimit = none ∧
      o.options = [] ∧
      o.payload = octs octets ∧
      rq.payload.val = octets.length
  | .request rq, .send o =>
      o.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
      o.source = addrOcts rq.source ∧
      o.destination = addrOcts rq.destination ∧
      o.protocol = rq.protocol.val ∧
      o.tos = rq.tos.val ∧
      o.hopLimit = rq.hop_limit.map (·.val) ∧
      o.dontFragment = rq.dont_fragment ∧
      o.initializing = rq.initializing ∧
      o.receiverLimit = none ∧
      o.options = [] ∧
      rq.payload.val = o.payload.length
  | .refusal pu, .portUnreachable a => a = arrivalOf pu.datagram
  | _, _ => False

end UdpLayerSim
