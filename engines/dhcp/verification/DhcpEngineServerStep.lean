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

/-- The binding a reply's RFC 2131 section 4.3.1 selection reads
(`ServerReplyOk`): the client's, none for a DHCPACK to a DHCPINFORM. -/
def bindingFor (cfg : Dhcp.ServerConfig) (db : Dhcp.ServerDb) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (send : Dhcp.ServerSend) : Option Dhcp.Binding :=
  match send with
  | .ackInform _ => none
  | _ => db.binding (cfg.key m rx)

/-- What a method of `receive` owes for RFC 2131's SHOULDs on its reply and
for the offers it holds. Its reply meets `ServerSendShould` with no earlier
offer, under the section 4.3.1 selection; a DHCPACK to a DHCPREQUEST that
carries a 'server identifier' answers an offer held for the client with the
request's 'xid', no configuration parameter of the two conflicting (RFC
2131 section 3.1 step 4). A DHCPOFFER is held, for the client and the 'xid'
it carries, with every configuration parameter it carries, every other row
held one held before and of another client. With no DHCPOFFER, every row
held was held before. -/
def Holds {M B O D : Type} (inst : server.Memory M B O D) (config : server.config.Config)
    (s : server.Server M B O D) (m : Dhcp.Message) (iface : U32)
    (o : server.Outcome) (s' : server.Server M B O D) (out' : Slice U8) : Prop :=
  (∀ x, replyOf m o out' = some x →
    (∀ want, (specCfg config).SelectOk
        (bindingFor (specCfg config) (dbOf inst s) m (ip iface) x.1)
        (Dhcp.netOf m (ip iface)) m want → Dhcp.ServerSendShould (selfOf config) want x.1 none x.2.1) ∧
    (x.1 = .ackRequest m → m.has 54 = true → ∃ h ∈ offersOf inst s,
      scopedOf config.pools.val h.pool h.key = (specCfg config).key m (ip iface) ∧
      UInt32.ofNat h.xid.val = m.xid ∧
      ∀ c v w, Dhcp.isConfigParam c = true → x.2.1.opts c = some v →
        paramsOf h.params c = some w → v = w)) ∧
  (∀ x, replyOf m o out' = some x → x.1 = .offer m →
    ∃ nw ∈ offersOf inst s',
      scopedOf config.pools.val nw.pool nw.key = (specCfg config).key m (ip iface) ∧
      UInt32.ofNat nw.xid.val = x.2.1.xid ∧
      (∀ c v, Dhcp.isConfigParam c = true → x.2.1.opts c = some v →
        paramsOf nw.params c = some v) ∧
      ∀ h ∈ offersOf inst s', h = nw ∨ (h ∈ offersOf inst s ∧
        scopedOf config.pools.val h.pool h.key ≠ (specCfg config).key m (ip iface))) ∧
  ((∀ x, replyOf m o out' = some x → x.1 ≠ .offer m) →
    ∀ h ∈ offersOf inst s', h ∈ offersOf inst s)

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
    Answers inst config s m iface o s' out' ∧ Holds inst config s m iface o s' out'

/-- DHCPREQUEST (RFC 2131 section 4.3.2). -/
def RequestContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s r m iface out o s' out', Premises inst config s r m out →
    r.kind = .Request →
    server.acknowledge.Server.request inst s r iface out = ok (o, s', out') →
    Answers inst config s m iface o s' out' ∧ Holds inst config s m iface o s' out'

/-- DHCPDECLINE (RFC 2131 section 4.3.3). -/
def DeclineContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s r m iface out o s', Premises inst config s r m out →
    r.kind = .Decline →
    server.notice.Server.decline inst s r iface = ok (o, s') →
    Answers inst config s m iface o s' out ∧ Holds inst config s m iface o s' out

/-- DHCPRELEASE (RFC 2131 section 4.3.4). -/
def ReleaseContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s r m iface out o s', Premises inst config s r m out →
    r.kind = .Release →
    server.notice.Server.release inst s r iface = ok (o, s') →
    Answers inst config s m iface o s' out ∧ Holds inst config s m iface o s' out

/-- DHCPINFORM (RFC 2131 sections 3.4 and 4.3.5). -/
def InformContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s r m iface out o out', Premises inst config s r m out →
    r.kind = .Inform →
    server.notice.Server.inform inst s r out = ok (o, out') →
    Answers inst config s m iface o s out' ∧ Holds inst config s m iface o s out'

/-- `tick` (RFC 2131 sections 4.3.1 to 4.3.3, `ServerTickStep`). -/
def TickContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ config s ms s', Laws inst → Inv inst config s →
    server.Server.tick inst s ms = ok (true, s') →
    Inv inst config s' ∧ nowOf s ≤ nowOf s' ∧
    Dhcp.ServerTickStep (specCfg config) (nowOf s') (dbOf inst s) (dbOf inst s') ∧
    ∀ h ∈ offersOf inst s', h ∈ offersOf inst s

/-! ## The replies the methods share -/

/-- A reply `receive` returns, of `send` to `m` received on `rx`, from a
state the spec sees as `db`: the octets the buffer holds, of the message
type `send` names, meet `ServerReplyOk`. -/
def ReplyFacts (c : server.config.Config) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb)
    (m : Dhcp.Message) (send : Dhcp.ServerSend) (len : Usize) (dest : server.Dest)
    (out' : Slice U8) : Prop :=
  len.val ≤ out'.val.length ∧
  (msgOf (octs (out'.val.take len.val))).msgType = some send.type ∧
  Dhcp.ServerReplyOk (selfOf c) (specCfg c) rx db m
    (send, msgOf (octs (out'.val.take len.val)), octs (out'.val.take len.val), destOf dest)

/-- The premises the reply contracts share: a sound configuration, pool row
`p` the pool of the client's network, a request that is the spec's `m`,
its key and request list the spec's, and a reply buffer of at least 548
octets. -/
structure ReplyPremises (c : server.config.Config) (p : Usize) (k : server.Key)
    (r : server.request.Request) (m : Dhcp.Message) (rx : Dhcp.IPv4) (out : Slice U8) : Prop where
  sound : server.config.sound c = ok true
  pool : p.val < c.pools.val.length
  poolOf : poolAt c.pools.val (Dhcp.netOf m rx) = c.pools.val[p.val]?
  req : ReqOf r m
  idLen : r.client_id.length.val ≤ c.client_id_bytes_max.val
  key : keyOf k = m.key
  keyLen : k.length.val ≤ 255
  requests : ∀ code, server.request.Request.requests r code = ok (m.requests (oct code))
  room : 548 ≤ out.val.length

/-- `grant`: a DHCPOFFER to a DHCPDISCOVER, or a DHCPACK of the address the
DHCPREQUEST names, built over the client's binding parameters `prm` (the
spec's `db.binding` of the client, whose stored codes are configuration
parameters), with a lease of at least a second that is not the
0xffffffff the wire reads as infinity, meets `ServerReplyOk`; it gives the
address and the lease, and the parameters it returns for the binding are
the configuration parameters the reply carries, and only those. -/
def GrantContract : Prop :=
  ∀ (c : server.config.Config) (p : Usize) (k : server.Key) (r : server.request.Request)
    (prm : server.Params) (m : Dhcp.Message) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb)
    (answer : server.reply.Answer) (address : U32) (lease : Duration) (out : Slice U8)
    (len : Usize) (dest : server.Dest) (params : server.Params) (out' : Slice U8),
    ReplyPremises c p k r m rx out →
    (∀ code, ((db.binding ((specCfg c).key m rx)).bind fun b => b.params code) =
      paramsOf prm code) →
    prm.count.val ≤ 154 →
    (∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308) →
    (∀ e ∈ prm.entries.val.take prm.count.val, Dhcp.isConfigParam (oct e.code) = true) →
    lease ≠ .Seconds 0#u32 →
    lease ≠ .Seconds 4294967295#u32 →
    ((answer = .Offer ∧ m.msgType = some .discover) ∨
      (answer = .Ack ∧ m.msgType = some .request ∧ m.requestAddr = some (ip address))) →
    server.receive.grant ⟨c, p, k, r, prm⟩ answer address lease out =
      ok (some (len, dest, params), out') →
    let b := octs (out'.val.take len.val)
    ReplyFacts c rx db m (match answer with | .Offer => .offer m | _ => .ackRequest m)
      len dest out' ∧
    (msgOf b).yiaddr = ip address ∧ (msgOf b).durationOpt 51 = some (durOf lease) ∧
    (∀ code v, Dhcp.isConfigParam code = true → (msgOf b).opts code = some v →
      paramsOf params code = some v) ∧
    (∀ code v, Dhcp.isConfigParam code = true → paramsOf params code = some v →
      (msgOf b).opts code = some v) ∧
    params.count.val ≤ 154 ∧
    (∀ e ∈ params.entries.val.take params.count.val, e.start.val + e.length.val ≤ 308) ∧
    (∀ e ∈ params.entries.val.take params.count.val, Dhcp.isConfigParam (oct e.code) = true) ∧
    (msgOf b).has 56 = true ∧
    (∀ want, (specCfg c).SelectOk (db.binding ((specCfg c).key m rx)) (Dhcp.netOf m rx) m want →
      Dhcp.TimersReturned (selfOf c) want (match answer with | .Offer => .offer m | _ => .ackRequest m)
        (msgOf b)) ∧
    out'.val.length = out.val.length

/-- `nak`: a DHCPNAK to a DHCPREQUEST meets `ServerReplyOk`, from any
state (a DHCPNAK carries no parameters). -/
def NakContract {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  ∀ (s : server.Server M B O D) (p : Usize) (k : server.Key) (r : server.request.Request)
    (m : Dhcp.Message) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (out : Slice U8)
    (o : server.Outcome) (out' : Slice U8),
    ReplyPremises s.config p k r m rx out → m.msgType = some .request →
    server.acknowledge.Server.nak inst s r p out = ok (o, out') →
    o = .Silent ∨ ∃ len dest, o = .Reply len dest ∧ ReplyFacts s.config rx db m (.nak m) len dest out' ∧
      (msgOf (octs (out'.val.take len.val))).has 56 = true

/-- `parameters_only`: a DHCPACK to a DHCPINFORM with a nonzero 'ciaddr',
whose pool is row `p`, meets `ServerReplyOk` from any state (RFC 2131
section 3.4: the server "MUST NOT check for an existing lease"); and the
server is silent only when the request's client identifier is one no
reply may carry (a value RFC 2132 section 9.14 refuses). -/
def InformReplyContract : Prop :=
  ∀ (c : server.config.Config) (p : Usize) (k : server.Key) (r : server.request.Request)
    (m : Dhcp.Message) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (out : Slice U8)
    (res : Option (Usize × server.Dest)) (out' : Slice U8),
    ReplyPremises c p k r m rx out → m.msgType = some .inform → m.ciaddr ≠ 0 →
    server.receive.parameters_only c r p k server.Params.EMPTY out = ok (res, out') →
    match res with
    | some (len, dest) => ReplyFacts c rx db m (.ackInform m) len dest out' ∧
      (msgOf (octs (out'.val.take len.val))).has 56 = true ∧
      (msgOf (octs (out'.val.take len.val))).has 58 = false ∧
      (msgOf (octs (out'.val.take len.val))).has 59 = false ∧
      (msgOf (octs (out'.val.take len.val))).yiaddr = 0
    | none => ∃ id, m.opts 61 = some id ∧ (Dhcp.Kind.decode .clientId id).isNone

end DhcpServerStep
