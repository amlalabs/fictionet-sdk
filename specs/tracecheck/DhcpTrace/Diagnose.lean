module

public import DhcpTrace.Session
import all DhcpTrace.Decide
import all DhcpProtoSpec

/-! Which parts of `SessionConforms` a captured session fails, as text, for
reading rejections. Each named check decides one conjunct of the spec
relation it reports on (`ClientSendMust`, `ClientDestOk`, `ServerSendMust`,
`ServerTimesMust`, `ServerBytesMust`, `ReplyDestOk`, `WireConforms`). The
verdict itself is `SessionConforms`; this file only explains it. -/

public section

namespace DhcpTrace
open Dhcp

def failing (checks : List (String × Bool)) : List String :=
  (checks.filter (fun c => !c.2)).map (·.1)

def badOptions (rule : UInt8 → Req) (m : Message) : List Nat :=
  (List.range 256).filter fun i => !optionMust rule m (UInt8.ofNat i)

def clientFaults (link : Link) (s : ClientSend) (d : Datagram) : List String :=
  match decode d.wire with
  | .error e => [s!"does not decode: {repr e}"]
  | .ok rd =>
    let m := rd.msg
    let known := match s with
      | .discover _ | .requestInitReboot _ => none
      | _ => some link.serverIp
    failing [
      ("op", decide (m.op = .bootRequest)), ("htype", decide (m.htype = 1)),
      ("hlen/chaddr", decide (m.hlen.toNat = link.clientMac.length ∧ m.hwAddr = link.clientMac)),
      ("hops", decide (m.hops = 0)), ("yiaddr", decide (m.yiaddr = 0)),
      ("siaddr", decide (m.siaddr = 0)), ("giaddr", decide (m.giaddr = 0)),
      ("flags MBZ", decide (m.reservedFlags = 0)), ("ciaddr", decide (m.ciaddr = s.ciaddr)),
      ("message type", decide (m.msgType = some s.type)),
      (s!"option rules at codes {badOptions (clientOptionRule s) m}",
        decide (∀ c, (clientOptionRule s c).mustHold (m.has c))),
      ("state fields (server id, requested IP, xid, secs, flags)",
        decide (ClientSendMust 1 link.clientMac s m)),
      ("destination", decide (ClientDestOk s known d.destination))]

def serverFaults (link : Link) (s : ServerSend) (d : Datagram) : List String :=
  match decode d.wire with
  | .error e => [s!"does not decode: {repr e}"]
  | .ok rd =>
    let m := rd.msg
    let req := s.req
    failing [
      ("answers a request of the right type", decide (req.msgType = some s.reqType)),
      ("op", decide (m.op = .bootReply)),
      ("htype/hlen", decide (m.htype = req.htype ∧ m.hlen = req.hlen)),
      ("hops", decide (m.hops = 0)), ("xid", decide (m.xid = req.xid)),
      ("secs", decide (m.secs = 0)),
      ("ciaddr", match s with
        | .offer _ | .nak _ => decide (m.ciaddr = 0)
        | _ => decide (m.ciaddr = req.ciaddr ∨ m.ciaddr = 0)),
      ("yiaddr", match s with
        | .nak _ => decide (m.yiaddr = 0 ∧ m.siaddr = 0)
        | .ackRequest _ => decide (req.requestAddr = some m.yiaddr)
        | _ => true),
      ("flags", decide (m.reservedFlags = req.reservedFlags)),
      ("giaddr/chaddr", decide (m.giaddr = req.giaddr ∧ m.chaddr = req.chaddr)),
      ("message type", decide (m.msgType = some s.type)),
      (s!"option rules at codes {badOptions (serverOptionRule s) m}",
        decide (∀ c, (serverOptionRule s c).mustHold (m.has c))),
      ("client identifier echoed (RFC 6842 §3)",
        decide (∀ id, req.opts 61 = some id → m.opts 61 = some id)),
      ("server identifier", decide (m.serverId = some link.serverIp)),
      ("broadcast bit", decide (if (match s with | .nak _ => true | _ => false) && req.giaddr != 0 &&
            req.isInitRebootRequest then m.broadcast = true else m.broadcast = req.broadcast)),
      ("lease time present", match s with
        | .offer _ | .ackRequest _ => (m.durationOpt 51).isSome
        | _ => true),
      ("T1 < T2 < lease (§4.4.5)", decide (ServerTimesMust m)),
      ("subnet mask before router, size limit", decide (ServerBytesMust s d.wire)),
      ("destination", decide (ReplyDestOk (fun _ _ => true) s m d.destination))]

def roleFaults (link : Link) (steps : List Step) (d : Datagram) : Role → List String
  | .discover => clientFaults link (.discover d.destination.dstIp) d
  | .selecting o q =>
    match steps[q]?, msgAt steps q, msgAt steps o with
    | some disc, some dm, some off =>
      clientFaults link (.requestSelecting off dm.secs disc.datagram.destination.dstIp false) d
    | _, _, _ => ["references a datagram that does not decode"]
  | .initReboot a => clientFaults link (.requestInitReboot a) d
  | .renewing k => (msgAt steps k).elim ["no ACK"] fun ack =>
      clientFaults link (.requestRenewing ack.yiaddr link.serverIp) d
  | .rebinding k => (msgAt steps k).elim ["no ACK"] fun ack =>
      clientFaults link (.requestRebinding ack.yiaddr) d
  | .decline k => (msgAt steps k).elim ["no ACK"] fun ack =>
      clientFaults link (.decline ack.yiaddr link.serverIp) d
  | .release k => (msgAt steps k).elim ["no ACK"] fun ack =>
      clientFaults link (.release ack.yiaddr link.serverIp) d
  | .inform a => clientFaults link (.inform a) d
  | .offer r => (msgAt steps r).elim ["no request"] fun req => serverFaults link (.offer req) d
  | .ackRequest r => (msgAt steps r).elim ["no request"] fun req =>
      serverFaults link (.ackRequest req) d
  | .ackInform r => (msgAt steps r).elim ["no request"] fun req =>
      serverFaults link (.ackInform req) d
  | .nak r => (msgAt steps r).elim ["no request"] fun req => serverFaults link (.nak req) d

/-- Every failing step with its failing checks, then the session rules. -/
def diagnoseSession (link : Link) (steps : List Step) : List String :=
  let perStep := (List.range steps.length).filterMap fun i =>
    match steps[i]? with
    | none => none
    | some s =>
      let wire := if decide (WireConforms s.datagram) then [] else ["wire format (deviations)"]
      let role := if decide (RoleOk link steps s.datagram s.role) then []
        else roleFaults link steps s.datagram s.role
      if wire ++ role = [] then none
      else some s!"step {i} {repr s.role}: {wire ++ role}"
  perStep ++
    (if decide (ClientSessionMust (clientMessages (clientDatagrams steps))) then []
     else ["client session: identifier or parameter request list changed"])

end DhcpTrace
