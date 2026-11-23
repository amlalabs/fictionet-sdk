import DhcpEngineServerRun

/-! # The server's steps, one contract per kind of call

`receive` reads the datagram (`Request::read`), then answers by its type.
The contracts below split `CallContract` along that code:

* `ReadContract`: a request `read` accepts is the spec's reading of the
  payload (`ReqOf`), and its key and request list are the spec's.
* `DiscoverContract`, `RequestContract`, `DeclineContract`,
  `ReleaseContract`, `InformContract`: each method, from an invariant state,
  on a request that is the spec's reading `m` of the payload, keeps the
  invariant and the clock and makes a step `ServerStepOk` allows.
* `TickContract`: `tick` keeps the invariant and makes a `ServerTickStep`.

`DhcpServerCall.call_ok` puts them together. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun

namespace DhcpServerStep

/-- The joined value an option the server reads holds. -/
def octetsOf (o : server.request.Octets) : Option Dhcp.Bytes :=
  if o.present then some (octs (o.bytes.val.take o.length.val)) else none

/-- An address option as the server reads it, against the spec's raw value
`raw` (`Message.opts c`) and its reading `addr` (`Message.addrOpt c`). -/
def AddrRel (a : server.request.Address) (raw : Option Dhcp.Bytes) (addr : Option Dhcp.IPv4) :
    Prop :=
  match a with
  | .Absent => raw = none ∧ addr = none
  | .Invalid => raw.isSome ∧ addr = none
  | .Valid x => raw.isSome ∧ addr = some (ip x)

/-- The request `r` is the spec's message `m`. -/
structure ReqOf (r : server.request.Request) (m : Dhcp.Message) : Prop where
  op : m.op = .bootRequest ↔ r.header.op = 1#u8
  type : m.msgType = some (DhcpDecode.typeOf r.kind)
  direction : (m.op = .bootRequest) = (DhcpDecode.typeOf r.kind).fromClient
  htype : m.htype = oct r.header.htype
  hlen : m.hlen = oct r.header.hlen
  hlenLe : r.header.hlen.val ≤ 16
  hops : m.hops = oct r.header.hops
  xid : m.xid = UInt32.ofNat r.header.xid.val
  broadcast : m.broadcast = decide (32768 ≤ r.header.flags.val)
  reserved : m.reservedFlags = UInt16.ofNat (r.header.flags.val % 32768)
  ciaddr : m.ciaddr = ip r.header.ciaddr
  yiaddr : m.yiaddr = ip r.header.yiaddr
  siaddr : m.siaddr = ip r.header.siaddr
  giaddr : m.giaddr = ip r.header.giaddr
  chaddr : m.chaddr = octs r.chaddr.val
  serverId : AddrRel r.server_id (m.opts 54) m.serverId
  requested : AddrRel r.requested (m.opts 50) m.requestedIp
  lease : m.durationOpt 51 = r.lease.map durOf
  prl : m.opts 55 = octetsOf r.prl
  vendorClass : m.opts 60 = octetsOf r.class
  clientId : m.opts 61 = octetsOf r.client_id
  prlLen : r.prl.length.val ≤ 255
  classLen : r.class.length.val ≤ 255
  clientIdLen : r.client_id.length.val ≤ 255
  maxSize : ∀ n, m.u16Opt 57 = some n → 576 ≤ n.toNat
  decodes : ∃ b rd, Dhcp.decode b = .ok rd ∧ rd.msg = m

/-- `Request::read` accepts only the spec's readings, and its key and
request list are the spec's. -/
def ReadContract : Prop :=
  ∀ (payload : Slice U8) (idmax : Usize) (r : server.request.Request),
    server.request.Request.read payload idmax = ok (some r) →
    ReqOf r (msgOf (octs payload.val)) ∧ r.client_id.length.val ≤ idmax.val ∧
    payload.val.length ≤ 1472 ∧
    (∃ k, server.request.Request.key r = ok k ∧ keyOf k = (msgOf (octs payload.val)).key ∧
      k.length.val ≤ 255) ∧
    ∀ c, server.request.Request.requests r c = ok ((msgOf (octs payload.val)).requests (oct c))

/-- What a method of `receive` owes, given its result: from an invariant
state, on a request `r` that is the spec's message `m` (received on the
interface with address `iface`, with a reply buffer `out` of at least
`REPLY_BYTES_MAX` octets), the new state keeps the invariant and the
clock; a refusal changes nothing the spec sees; any other outcome is a step
`ServerStepOk` allows, its reply read from the returned buffer. -/
def Answers {M B O D : Type} (inst : server.Memory M B O D) (config : server.config.Config)
    (s : server.Server M B O D) (m : Dhcp.Message) (iface : U32)
    (o : server.Outcome) (s' : server.Server M B O D) (out' : Slice U8) : Prop :=
  Inv inst config s' ∧ s'.now_ms = s.now_ms ∧
  (o = .Refused → dbOf inst s' = dbOf inst s) ∧
  (o ≠ .Refused → Dhcp.ServerStepOk (selfOf config) (specCfg config) (nowOf s) (ip iface)
    (dbOf inst s) m (replyOf m o out') (dbOf inst s'))

/-- The premises every method contract has. -/
def Premises {M B O D : Type} (inst : server.Memory M B O D) (config : server.config.Config)
    (s : server.Server M B O D) (r : server.request.Request) (m : Dhcp.Message)
    (out : Slice U8) : Prop :=
  Laws inst ∧ Inv inst config s ∧ ReqOf r m ∧
  r.client_id.length.val ≤ s.config.client_id_bytes_max.val ∧
  548 ≤ out.val.length ∧
  (∃ k, server.request.Request.key r = ok k ∧ keyOf k = m.key ∧ k.length.val ≤ 255) ∧
  ∀ c, server.request.Request.requests r c = ok (m.requests (oct c))

/-- DHCPDISCOVER (RFC 2131 section 4.3.1). -/
def DiscoverContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s r m iface out o s' out', Premises inst config s r m out →
    r.kind = .Discover →
    server.receive.Server.discover inst s r iface out = ok (o, s', out') →
    Answers inst config s m iface o s' out'

/-- DHCPREQUEST (RFC 2131 section 4.3.2). -/
def RequestContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s r m iface out o s' out', Premises inst config s r m out →
    r.kind = .Request →
    server.acknowledge.Server.request inst s r iface out = ok (o, s', out') →
    Answers inst config s m iface o s' out'

/-- DHCPDECLINE (RFC 2131 section 4.3.3). -/
def DeclineContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s r m iface out o s', Premises inst config s r m out →
    r.kind = .Decline →
    server.notice.Server.decline inst s r iface = ok (o, s') →
    Answers inst config s m iface o s' out

/-- DHCPRELEASE (RFC 2131 section 4.3.4). -/
def ReleaseContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s r m iface out o s', Premises inst config s r m out →
    r.kind = .Release →
    server.notice.Server.release inst s r iface = ok (o, s') →
    Answers inst config s m iface o s' out

/-- DHCPINFORM (RFC 2131 sections 3.4 and 4.3.5). -/
def InformContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s r m iface out o out', Premises inst config s r m out →
    r.kind = .Inform →
    server.notice.Server.inform inst s r out = ok (o, out') →
    Answers inst config s m iface o s out'

/-- `tick` (RFC 2131 sections 4.3.1 to 4.3.3, `ServerTickStep`). -/
def TickContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s ms s', Laws inst → Inv inst config s →
    server.Server.tick inst s ms = ok (true, s') →
    Inv inst config s' ∧ nowOf s ≤ nowOf s' ∧
    Dhcp.ServerTickStep (specCfg config) (nowOf s') (dbOf inst s) (dbOf inst s')

end DhcpServerStep
