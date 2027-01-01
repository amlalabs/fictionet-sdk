import DhcpEngine.Lemmas.Server.Run

/-! # The server's steps, one contract per kind of call

`receive` reads the datagram (`Request::read`), then answers by its type.
The contracts below split `CallContract` along that code:

* `ReadContract`: a request `read` accepts is the spec's reading of the
  payload (`ReqOf`), and its key and request list are the spec's.
* `DiscoverContract`, `RequestContract`, `DeclineContract`,
  `ReleaseContract`, `InformContract`: each method, from an invariant state,
  on a request that is the spec's reading `m` of the payload, keeps the
  invariant and the clock and makes a step `ServerStepOk` allows.
* `TickContract`: `step` keeps the invariant and makes a `ServerTickStep`.

`DhcpServerCall.call_ok` puts them together. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun
open DhcpAddress (num)
open DhcpServerReplyCfg (CfgOk)

namespace DhcpServerStep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The octets of an option's joined value in the joined-value arena `j`. -/
def valueOf (j : List U8) (o : server.request.Octets) : List U8 :=
  (j.drop o.start.val).take o.length.val

/-- A value is no longer than its `length`. -/
theorem valueOf_length_le (j : List U8) (o : server.request.Octets) :
    (valueOf j o).length ≤ o.length.val := by
  unfold valueOf
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- The joined value an option the server reads holds, in the joined-value
arena `j`. -/
def octetsOf (j : List U8) (o : server.request.Octets) : Option Dhcp.Bytes :=
  if o.present then some (octs (valueOf j o)) else none

/-- The joined-value arena of state `s`. -/
def joinedOf (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    List U8 :=
  viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst s.joined

/-- An address option as the server reads it, against the spec's raw value
`raw` (`Message.opts c`) and its reading `addr` (`Message.addrOpt c`). -/
def AddrRel (a : server.request.Address) (raw : Option Dhcp.Bytes) (addr : Option Dhcp.IPv4) :
    Prop :=
  match a with
  | .Absent => raw = none ∧ addr = none
  | .Invalid => raw.isSome ∧ addr = none
  | .Valid x => raw.isSome ∧ addr = some (ip x)

/-- The joined-value arena of a state, from what its `as_ref` returned. -/
theorem joinedOf_of {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.State M B O D Pl J Po Va Pa Cl Cs Su} {sl : Slice U8}
    (h : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok sl) :
    joinedOf inst s = sl.val := by
  simp only [joinedOf, viewOf, h, Result.match.ok]

/-- The request `r`, its joined values in the arena `j`, is the spec's
message `m`. -/
structure ReqOf (r : server.request.Request) (m : Dhcp.Message) (j : List U8) : Prop where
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
  prl : m.opts 55 = octetsOf j r.prl
  vendorClass : m.opts 60 = octetsOf j r.class
  clientId : m.opts 61 = octetsOf j r.client_id
  prlIn : r.prl.start.val + r.prl.length.val ≤ j.length
  classIn : r.class.start.val + r.class.length.val ≤ j.length
  clientIdIn : r.client_id.start.val + r.client_id.length.val ≤ j.length
  prlAbsent : r.prl.present = false → r.prl.length.val = 0
  classAbsent : r.class.present = false → r.class.length.val = 0
  clientIdAbsent : r.client_id.present = false → r.client_id.length.val = 0
  maxSize : ∀ n, m.u16Opt 57 = some n → 576 ≤ n.toNat
  decodes : ∃ b rd, Dhcp.decode b = .ok rd ∧ rd.msg = m

/-- `Request::key` over the joined-value arena `j` is the spec's key of `m`,
for a client identifier a key keeps. -/
def KeyFacts (r : server.request.Request) (m : Dhcp.Message) (j : List U8) : Prop :=
  ∀ jsl : Slice U8, jsl.val = j → r.client_id.length.val ≤ 255 →
    ∃ k, server.request.Request.key r jsl = ok k ∧ keyOf k = m.key ∧ k.length.val ≤ 255

/-- `Request::requests` over the joined-value arena `j` is the spec's
`Message.requests` of `m`. -/
def ReqsFacts (r : server.request.Request) (m : Dhcp.Message) (j : List U8) : Prop :=
  ∀ jsl : Slice U8, jsl.val = j → ∀ c,
    server.request.Request.requests r jsl c = ok (m.requests (oct c))

/-- `Request::read` into a joined-value arena of at least `JOINED_BYTES`
octets keeps the arena's length; it accepts only the spec's readings, its
key and request list the spec's; and it refuses only a payload the spec
does not read, or reads with 'op' against the message type. -/
def ReadContract : Prop :=
  ∀ (payload arena : Slice U8) (o : Option server.request.Request) (arena' : Slice U8),
    196521 ≤ arena.val.length →
    server.request.Request.read payload arena = ok (o, arena') →
    arena'.val.length = arena.val.length ∧
    match o with
    | some r => ReqOf r (msgOf (octs payload.val)) arena'.val ∧
        KeyFacts r (msgOf (octs payload.val)) arena'.val ∧
        ReqsFacts r (msgOf (octs payload.val)) arena'.val
    | none => (∃ e, Dhcp.decode (octs payload.val) = .error e) ∨
        ∃ rd, Dhcp.decode (octs payload.val) = .ok rd ∧ Dhcp.Deviation.opMismatch ∈ rd.deviations

/-- A selecting ACK agrees with an offer still on the books or with
the live lease after the offer has gone. -/
def Selection (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (m : Dhcp.Message) (rx : Dhcp.IPv4)
        (ack : Dhcp.Message) : Prop :=
  let k := (specCfg config).key m rx
  (∃ h ∈ offersOf inst s, scopedOf config.pools.val h.pool h.key = k ∧
    ip (num h.address) = ack.yiaddr ∧
    ∀ c v w, Dhcp.isConfigParam c = true →
      (c = 58 ∨ c = 59 → ack.durationOpt 51 = some (durOf (leaseOf h.lease_s))) →
      ack.opts c = some v → paramsOf h.params c = some w → v = w) ∨
  Dhcp.BindingRetry (dbOf inst s config) (nowOf s) k ack ∧ Dhcp.ClassRetry (specCfg config) m rx ack

/-- What a method of `receive` owes, given its result: from an invariant
state, on a request `r` that is the spec's message `m` (received on the
interface with address `iface`, with a reply buffer `out` of at least
`REPLY_BYTES_MAX` octets), the new state keeps the invariant and the
clock; a refusal changes nothing the spec sees, and is for a `MsgRefusal`;
any other outcome is a step `ServerStepOk` allows, its reply read from the
returned buffer. -/
def Answers (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (m : Dhcp.Message) (iface : U32)
    (o : server.Outcome) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (out' : Slice U8) : Prop
        :=
  Inv inst config s' ∧ s'.now_ms = s.now_ms ∧
  (o = .Refused → dbOf inst s' config = dbOf inst s config ∧ MsgRefusal inst config s m) ∧
  (o ≠ .Refused → Dhcp.ServerStepOk (selfOf config) (specCfg config) (nowOf s) (ip iface)
    (dbOf inst s config) m (replyOf m o out') (dbOf inst s' config))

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
carries a 'server identifier' meets `Selection` (RFC 2131 sections 3.1
and 4.1). A DHCPOFFER is held, for the client and the address it gives, with
its lease and every configuration parameter it carries, every other row
held one held before and of another client. With no DHCPOFFER, every row
held was held before. -/
def Holds (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (m : Dhcp.Message) (iface : U32)
    (o : server.Outcome) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (out' : Slice U8) : Prop
        :=
  (∀ x, replyOf m o out' = some x →
    (∀ want, (specCfg config).SelectOk
        (bindingFor (specCfg config) (dbOf inst s config) m (ip iface) x.1)
        (Dhcp.netOf m (ip iface)) m want → Dhcp.ServerSendShould (selfOf config) want x.1 none
            x.2.1) ∧
    (x.1 = .ackRequest m → m.has 54 = true →
      m.requestedIp = some x.2.1.yiaddr ∧
      Selection inst config s m (ip iface) x.2.1)) ∧
  (∀ x, replyOf m o out' = some x → x.1 = .offer m →
    ∃ nw ∈ offersOf inst s',
      scopedOf config.pools.val nw.pool nw.key = (specCfg config).key m (ip iface) ∧
      ip (num nw.address) = x.2.1.yiaddr ∧
      x.2.1.durationOpt 51 = some (durOf (leaseOf nw.lease_s)) ∧
      (∀ c v, Dhcp.isConfigParam c = true → x.2.1.opts c = some v →
        paramsOf nw.params c = some v) ∧
      ∀ h ∈ offersOf inst s', h = nw ∨ (h ∈ offersOf inst s ∧
        scopedOf config.pools.val h.pool h.key ≠ (specCfg config).key m (ip iface))) ∧
  ((∀ x, replyOf m o out' = some x → x.1 ≠ .offer m) →
    ∀ h ∈ offersOf inst s', h ∈ offersOf inst s)

/-- The premises every method contract has. -/
structure Premises (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (r : server.request.Request)
        (m : Dhcp.Message)
    (out : Slice U8) : Prop where
  laws : Laws inst
  inv : Inv inst config s
  req : ReqOf r m (joinedOf inst s)
  out_len : 548 ≤ out.val.length
  key_facts : KeyFacts r m (joinedOf inst s)
  reqs_facts : ReqsFacts r m (joinedOf inst s)

/-- DHCPDISCOVER (RFC 2131 section 4.3.1). -/
def DiscoverContract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  ∀ config s r m iface out o s' out', Premises inst config s r m out →
    r.kind = .Discover →
    server.receive.State.discover inst s config r iface out = ok (o, s', out') →
    Answers inst config s m iface o s' out' ∧ Holds inst config s m iface o s' out'

/-- DHCPREQUEST (RFC 2131 section 4.3.2). -/
def RequestContract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  ∀ config s r m iface out o s' out', Premises inst config s r m out →
    r.kind = .Request →
    server.acknowledge.State.request inst s config r iface out = ok (o, s', out') →
    Answers inst config s m iface o s' out' ∧ Holds inst config s m iface o s' out'

/-- DHCPDECLINE (RFC 2131 section 4.3.3). -/
def DeclineContract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  ∀ config s r m iface out o s', Premises inst config s r m out →
    r.kind = .Decline →
    server.notice.State.decline inst s config r iface = ok (o, s') →
    Answers inst config s m iface o s' out ∧ Holds inst config s m iface o s' out

/-- DHCPRELEASE (RFC 2131 section 4.3.4). -/
def ReleaseContract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  ∀ config s r m iface out o s', Premises inst config s r m out →
    r.kind = .Release →
    server.notice.State.release inst s config r iface = ok (o, s') →
    Answers inst config s m iface o s' out ∧ Holds inst config s m iface o s' out

/-- DHCPINFORM (RFC 2131 sections 3.4 and 4.3.5). -/
def InformContract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  ∀ config s r m iface out o out', Premises inst config s r m out →
    r.kind = .Inform →
    server.notice.State.inform inst s config r out = ok (o, out') →
    Answers inst config s m iface o s out' ∧ Holds inst config s m iface o s out'

/-- `step` (RFC 2131 sections 4.3.1 to 4.3.3, `ServerTickStep`). -/
def TickContract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  ∀ config s ms s', Laws inst → Inv inst config s → ms.val ≤ 2 ^ 62 →
    server.State.step inst s config ms = ok (true, s') →
    Inv inst config s' ∧ (s.now_ms.val ≤ ms.val ∧ s'.now_ms = ms) ∧
    Dhcp.ServerTickStep (specCfg config) (nowOf s') (dbOf inst s config) (dbOf inst s' config) ∧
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
    (r : server.request.Request) (j : Slice U8) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (out : Slice U8) : Prop where
  sound : CfgOk c
  pool : p.val < c.pools.val.length
  poolOf : poolAt c.pools.val (Dhcp.netOf m rx) = c.pools.val[p.val]?
  req : ReqOf r m j.val
  idLen : r.client_id.length.val ≤ c.rules.client_id_bytes.val
  idLe : r.client_id.length.val ≤ 255
  key : keyOf k = m.key
  keyLen : k.length.val ≤ 255
  requests : ∀ code, server.request.Request.requests r j code = ok (m.requests (oct code))
  room : 548 ≤ out.val.length

/-- Facts about a DHCPOFFER or DHCPACK built by `grant`: `ReplyFacts`,
assigned address, lease duration, carried parameters, option 56, timers, and
preserved buffer length. -/
structure GrantFacts (c : server.config.Config) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (db : Dhcp.ServerDb) (answer : server.reply.Answer) (address : U32) (lease : Duration)
    (out : Slice U8) (len : Usize) (dest : server.Dest) (params : server.Params)
    (out' : Slice U8) : Prop where
  facts : ReplyFacts c rx db m (match answer with | .Offer => .offer m | _ => .ackRequest m)
    len dest out'
  yiaddr : (msgOf (octs (out'.val.take len.val))).yiaddr = ip address
  lease_dur : (msgOf (octs (out'.val.take len.val))).durationOpt 51 = some (durOf lease)
  params_of_msg : ∀ code v, Dhcp.isConfigParam code = true →
    (msgOf (octs (out'.val.take len.val))).opts code = some v → paramsOf params code = some v
  msg_of_params : ∀ code v, Dhcp.isConfigParam code = true →
    paramsOf params code = some v → (msgOf (octs (out'.val.take len.val))).opts code = some v
  count_le : params.count.val ≤ 154
  entries_ok : ∀ e ∈ params.entries.val.take params.count.val, e.start.val + e.length.val ≤ 308
  codes_ok : ∀ e ∈ params.entries.val.take params.count.val, Dhcp.isConfigParam (oct e.code) = true
  has_56 : (msgOf (octs (out'.val.take len.val))).has 56 = true
  timers : ∀ want, (specCfg c).SelectOk (db.binding ((specCfg c).key m rx)) (Dhcp.netOf m rx) m want
      →
    Dhcp.TimersReturned (selfOf c) want
      (match answer with | .Offer => .offer m | _ => .ackRequest m)
      (msgOf (octs (out'.val.take len.val)))
  out_len : out'.val.length = out.val.length

/-- `grant`: a DHCPOFFER to a DHCPDISCOVER, or a DHCPACK of the address the
DHCPREQUEST names, built over the binding parameters `ctx.binding` (the
spec's `db.binding` of the client, whose stored codes are configuration
parameters), with a lease of at least a second that is not the
0xffffffff the wire reads as infinity, meets `ServerReplyOk`; it gives the
address and the lease, and the parameters it returns for the binding are
the configuration parameters the reply carries, and only those. -/
def GrantContract : Prop :=
  ∀ (ctx : server.select.Context) (m : Dhcp.Message) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb)
    (answer : server.reply.Answer) (address : U32) (lease : Duration) (out : Slice U8)
    (len : Usize) (dest : server.Dest) (params : server.Params) (out' : Slice U8),
    server.receive.grant ctx answer address lease out = ok (some (len, dest, params), out') →
    ReplyPremises ctx.config ctx.pool ctx.key ctx.request ctx.joined m rx out →
    (∀ code, ((db.binding ((specCfg ctx.config).key m rx)).bind fun b => b.params code) =
      paramsOf ctx.binding code) →
    ctx.binding.count.val ≤ 154 →
    (∀ e ∈ ctx.binding.entries.val.take ctx.binding.count.val,
      e.start.val + e.length.val ≤ 308) →
    (∀ e ∈ ctx.binding.entries.val.take ctx.binding.count.val,
      Dhcp.isConfigParam (oct e.code) = true) →
    lease ≠ .Seconds 0#u32 →
    lease ≠ .Seconds 4294967295#u32 →
    ((answer = .Offer ∧ m.msgType = some .discover) ∨
      (answer = .Ack ∧ m.msgType = some .request ∧ m.requestAddr = some (ip address))) →
    GrantFacts ctx.config m rx db answer address lease out len dest params out'

/-- `nak`: a DHCPNAK to a DHCPREQUEST meets `ServerReplyOk`, from any
state (a DHCPNAK carries no parameters). -/
def NakContract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  ∀ (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (p : Usize) (k : server.Key) (r : server.request.Request)
    (j : Slice U8) (m : Dhcp.Message) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (out : Slice U8)
    (o : server.Outcome) (out' : Slice U8),
    inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.joined = ok j →
    ReplyPremises config p k r j m rx out → m.msgType = some .request →
    server.acknowledge.State.nak inst s config r p out = ok (o, out') →
    o = .Silent ∨ ∃ len dest, o = .Reply len dest ∧ ReplyFacts config rx db m (.nak m) len dest out'
        ∧
      (msgOf (octs (out'.val.take len.val))).has 56 = true

/-- Facts about a `DHCPACK` reply to `DHCPINFORM`: `ReplyFacts`, option 56
present, timers 58 and 59 absent, and `yiaddr = 0`. -/
structure InformReplyFacts (c : server.config.Config) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb)
    (m : Dhcp.Message) (len : Usize) (dest : server.Dest) (out' : Slice U8) : Prop where
  facts : ReplyFacts c rx db m (.ackInform m) len dest out'
  has_56 : (msgOf (octs (out'.val.take len.val))).has 56 = true
  no_58 : (msgOf (octs (out'.val.take len.val))).has 58 = false
  no_59 : (msgOf (octs (out'.val.take len.val))).has 59 = false
  yiaddr_zero : (msgOf (octs (out'.val.take len.val))).yiaddr = 0

/-- `parameters_only`: a DHCPACK to a DHCPINFORM with a nonzero 'ciaddr',
whose pool is row `p`, meets `ServerReplyOk` from any state (RFC 2131
section 3.4: the server "MUST NOT check for an existing lease"); and the
server is silent only when the request's client identifier is one no
reply may carry (a value RFC 2132 section 9.14 refuses). -/
def InformReplyContract : Prop :=
  ∀ (c : server.config.Config) (p : Usize) (k : server.Key) (r : server.request.Request)
    (j : Slice U8) (m : Dhcp.Message) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (out : Slice U8)
    (res : Option (Usize × server.Dest)) (out' : Slice U8),
    ReplyPremises c p k r j m rx out → m.msgType = some .inform → m.ciaddr ≠ 0 →
    server.receive.parameters_only c r j p k server.Params.EMPTY out = ok (res, out') →
    match res with
    | some (len, dest) => InformReplyFacts c rx db m len dest out'
    | none => ∃ id, m.opts 61 = some id ∧ (Dhcp.Kind.decode .clientId id).isNone

end DhcpServerStep
