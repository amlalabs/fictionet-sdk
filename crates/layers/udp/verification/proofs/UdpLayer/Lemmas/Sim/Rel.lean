import UdpLayer.Lemmas.Sim.Arrival
import UdpLayer.Lemmas.Sim.Errored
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
  | .record (.Unsent _ r _), u => u = .result (.send (.refused (udpSendRefusalOf r)))
  | .answer a, u => answerUp a u
  | _, _ => False

/-- What UDP hands IP as a datagram it built (`.unit`, with its octets) stands for this IP send. -/
@[mk_iff unitSend_fields]
structure UnitSend (rq : Rd) (octets : List U8) (o : Udp.Host.IpSend) : Prop where
  /-- IPv6 exactly when the destination is. -/
  ipv6 : o.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true)
  /-- The source address. -/
  source : o.source = addrOcts rq.source
  /-- The destination address. -/
  destination : o.destination = addrOcts rq.destination
  /-- The protocol number. -/
  protocol : o.protocol = rq.protocol.val
  /-- The type of service. -/
  tos : o.tos = rq.tos.val
  /-- The hop limit, if one was asked for. -/
  hop_limit : o.hopLimit = rq.hop_limit.map (·.val)
  /-- The fragment policy given to IP. -/
  df_mode : o.dfMode = Udp.Host.udpDfMode rq.df_mode
  /-- Whether it is an initialization send. -/
  initializing : o.initializing = rq.initializing
  /-- No receiver limit. -/
  receiver_limit : o.receiverLimit = none
  /-- The IP options are the octets in front. -/
  options : o.options = octs (octets.take rq.options.len.val)
  /-- The payload is the octets behind them. -/
  payload : o.payload = octs (octets.drop rq.options.len.val)
  /-- The length asked for is theirs. -/
  length : rq.payload.val = octets.length

/-- What UDP asks of IP (`.request`) stands for this IP send. -/
@[mk_iff requestSend_fields]
structure RequestSend (rq : Rd) (o : Udp.Host.IpSend) : Prop where
  /-- IPv6 exactly when the destination is. -/
  ipv6 : o.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true)
  /-- The source address. -/
  source : o.source = addrOcts rq.source
  /-- The destination address. -/
  destination : o.destination = addrOcts rq.destination
  /-- The protocol number. -/
  protocol : o.protocol = rq.protocol.val
  /-- The type of service. -/
  tos : o.tos = rq.tos.val
  /-- The hop limit, if one was asked for. -/
  hop_limit : o.hopLimit = rq.hop_limit.map (·.val)
  /-- The fragment policy given to IP. -/
  df_mode : o.dfMode = Udp.Host.udpDfMode rq.df_mode
  /-- Whether it is an initialization send. -/
  initializing : o.initializing = rq.initializing
  /-- No receiver limit. -/
  receiver_limit : o.receiverLimit = none
  /-- The count of IP options asked for is theirs. -/
  options : o.options.length = rq.options.len.val
  /-- The length asked for is theirs and the payload's. -/
  length : rq.payload.val = o.options.length + o.payload.length

/-- What UDP hands down stands for this `rfc/udp` `ToIp`. -/
def downRel : Item Rd Rf → Udp.Host.ToIp → Prop
  | .unit rq octets, .send o => UnitSend rq octets o
  | .request rq, .send o => RequestSend rq o
  | .refusal pu, .portUnreachable a => a = arrivalOf pu.datagram
  | _, _ => False

end UdpLayerSim
