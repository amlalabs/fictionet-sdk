module
public import DhcpProtoSpec
@[expose] public section

/-! # DHCP behavior across messages

The server's binding database and the client's state machine, stated as
the RFC MUSTs over the wire types of `DhcpProtoSpec`. They relate messages
to each other over time, so they live with the engine; the protocol
package keeps one message's format, content and addressing. The MUST
table in `DhcpProtoSpec` names the definitions of both modules. -/

namespace Dhcp

/-! ## Part 4: behavior -/

/-! ### Server -/

/-- RFC 2131 §4.2: the client is identified by its 'client identifier' if
present, else by the contents of 'chaddr'. -/
inductive ClientKey
  | clientId (id : Bytes)
  | hw (htype : UInt8) (addr : Bytes)
  /-- RFC 2131 §2.1: identifiers are scoped to an IP subnet. -/
  | scoped (subnet : IPv4) (client : ClientKey)
  deriving DecidableEq

def Message.key (m : Message) : ClientKey :=
  match m.opts 61 with
  | some id => .clientId id
  | none => .hw m.htype m.hwAddr

/-- Ordered moments on one clock; `none` is never (infinity). Server
database moments are seconds; client state moments below are milliseconds. -/
def ltT : Option Nat → Option Nat → Bool
  | some x, some y => x < y
  | some _, none => true
  | none, _ => false

/-- The time from `now` to the moment `t`, as a message carries it
(§3.3: "times are represented in DHCP messages as relative times"). -/
def relTo (now : Nat) : Option Nat → Duration
  | some t => .seconds (t - now)
  | none => .infinity

/-- A binding (RFC 2131 §2.1, §4.3): the client's address, the expiry and
T1 and T2 the server committed (moments on the server's clock, `none` =
infinity), the configuration parameters recorded for the client, and
whether the client released it (§4.3.4: the address is "not allocated";
"The server SHOULD retain a record of the client's initialization
parameters"). A binding past its expiry, or released, is the client's
"previous address" of §4.3.1. -/
structure Binding where
  addr : IPv4
  expiry : Option Nat
  t1 : Option Nat
  t2 : Option Nat
  params : UInt8 → Option Bytes
  released : Bool

/-- The server's binding database (RFC 2131 §2.1, §4). -/
structure ServerDb where
  binding : ClientKey → Option Binding
  /-- Addresses marked "not available" (§4.3.3). -/
  unavailable : IPv4 → Prop
  /-- §4.3.1: "The server may choose to record the address as offered to
  the client": the client an address is on record as offered to. -/
  offered : IPv4 → Option ClientKey

/-- The step leaves bindings and unavailable addresses as they were. The
record of offers is the server's own bookkeeping: "servers have not
committed any network address assignments on the basis of a DHCPOFFER" and
"may use an implementation-specific timeout mechanism to decide when to
reuse an offered address" (§4.3.2), so the MUSTs leave it free. -/
def ServerDb.sameLeases (db db' : ServerDb) : Prop :=
  db'.binding = db.binding ∧ db'.unavailable = db.unavailable

/-- The client's current binding at `now`: recorded, not released, not
expired. -/
def ServerDb.active (db : ServerDb) (now : Nat) (k : ClientKey) : Option Binding :=
  match db.binding k with
  | some b => if !b.released && ltT (some now) b.expiry then some b else none
  | none => none

/-- §4.3.1: "The client's previous address as recorded in the client's (now
expired or released) binding". -/
def ServerDb.previous (db : ServerDb) (now : Nat) (k : ClientKey) : Option IPv4 :=
  match db.binding k, db.active now k with
  | some b, none => some b.addr
  | _, _ => none

/-- An address may be given to `k` at `now`: not marked unavailable
(§4.3.3) and not allocated to another client by a current binding (§1.6:
"Guarantee that any specific network address will not be in use by more
than one DHCP client at a time"; an expired lease frees its address). -/
def ServerDb.mayGive (db : ServerDb) (now : Nat) (k : ClientKey) (a : IPv4) : Prop :=
  ¬ db.unavailable a ∧ ∀ k', k' ≠ k → ∀ b, db.active now k' = some b → b.addr ≠ a

/-- What a server is configured with (RFC 2131 §4.3.1). `netOf` locates
the client's network and `subnetOf` converts that address to the canonical
subnet used by binding, parameter and address-pool lookups. -/
structure ServerConfig where
  /-- "the server has been explicitly configured with a default value for
  the parameter". -/
  explicit : UInt8 → Option Bytes
  /-- Actual Host Requirements parameter recognition, fixed for the run
  (RFC 2131 §4.3.1), not a per-response omission choice. -/
  recognizesHostParameter : UInt8 → Bool
  /-- The bounded keepalive default; the shared HostDefaults catalog
  determines values, not a caller-supplied table. Client capability flags
  do not restrict what a server can supply to other hosts. -/
  hostContext : DhcpHostDefaults.Context := {}
  /-- "parameters specific to this client (as identified by the contents of
  'chaddr' or 'client identifier' ...)". -/
  perClient : ClientKey → UInt8 → Option Bytes
  /-- "parameters specific to this client's class", keyed by the class
  identifier octets, so the lookup is the "exact match between the client's
  vendor class identifiers and the client's classes identified in the
  server". -/
  perClass : Bytes → UInt8 → Option Bytes
  /-- "Parameters with non-default values on the client's subnet". -/
  perSubnet : IPv4 → UInt8 → Option Bytes
  /-- "the server's pool of available addresses" for a subnet. -/
  pool : IPv4 → IPv4 → Prop
  /-- RFC 2131 §2.1, §4.3.2: the canonical subnet number of an address,
  determined by the local or remote subnet mask. Addresses on the same
  subnet have the same number, including different relay addresses. -/
  subnetOf : IPv4 → IPv4
  /-- RFC 1122 §3.3.6: the actual mask for each canonical client subnet,
  including remote subnets. Used to derive its standard broadcast. -/
  subnetMask : IPv4 → IPv4
  /-- RFC 2131 §4.1: the server's knowledge of which of its addresses is
  reachable from a client's subnet. This is network knowledge, not a
  per-response permission to disregard reachability. -/
  reachable : IPv4 → IPv4 → Prop
  /-- RFC 2132 §9.13: class identifiers this server can interpret. -/
  understandsClass : Bytes → Bool
  /-- RFC 2132 §8.4: whether vendor-specific information can be
  interpreted, including through configuration when option 60 is absent. -/
  understandsVendor : Option Bytes → Bool
  /-- RFC 2131 §4.1: whether the network interface can deliver a unicast
  to this IP and hardware address. The broadcast fallback is conditional
  on this capability, not a free choice on each reply. -/
  canUnicast : IPv4 → Bytes → Bool
  /-- "a locally configured default lease time". -/
  defaultLease : Duration
  /-- §4.3.2: addresses whose leases the server has "local administrative
  authority" to extend. -/
  authority : IPv4 → Prop

/-- RFC 2131 §4.3.1: only recognized parameters with an actual default
given by the Host Requirements Document qualify. Bounds and host-specific
values are not invented defaults; use `explicit` for configured values.
The complete parameter/default catalog is in `HostDefaults`. -/
def ServerConfig.hostReq (cfg : ServerConfig) (net : IPv4) (code : UInt8) : Option Bytes :=
  if cfg.recognizesHostParameter code then
    (DhcpHostDefaults.subnetDefault cfg.hostContext (cfg.subnetOf net)
      (cfg.subnetMask (cfg.subnetOf net)) code.toNat).map (·.bytes)
  else none

/-- Sections 3.4 and 4.3.5: an INFORM client's configured address locates
the subnet whose parameters it requests, including relayed INFORM.
Section 4.3.1 uses giaddr or the receiving interface for allocation;
section 4.3.2 uses ciaddr for a routed configured client's unicast. -/
def netOf (req : Message) (rxIface : IPv4) : IPv4 :=
  if req.msgType == some .inform && req.ciaddr != 0 then req.ciaddr
  else if req.giaddr ≠ 0 then req.giaddr
  else if req.ciaddr ≠ 0 then req.ciaddr else rxIface

/-- RFC 2131 §4.3.2 and §3.4: the observed arrival network, independent
of the address the client claims. It is used for consistency checks on
relayed or local broadcast requests, not to locate a routed unicast's
client subnet. -/
def arrivalNetOf (req : Message) (rxIface : IPv4) : IPv4 :=
  if req.giaddr ≠ 0 then req.giaddr else rxIface

/-- RFC 2131 §4.3.2: test the local or remote subnet mask. -/
def ServerConfig.onSubnet (cfg : ServerConfig) (net addr : IPv4) : Prop :=
  cfg.subnetOf net = cfg.subnetOf addr

/-- RFC 2131 §2.1 and §4.2: the subnet and the opaque client identity
together identify a binding. -/
def ServerConfig.key (cfg : ServerConfig) (req : Message) (rxIface : IPv4) : ClientKey :=
  .scoped (cfg.subnetOf (netOf req rxIface)) req.key

/-- RFC 2131 §4.3.1, the rules after the requested parameters, "in the
order given": "Any parameters from the existing binding that differ from
the Host Requirements Document defaults", "Any parameters specific to this
client", "Any parameters specific to this client's class", "Parameters
with non-default values on the client's subnet"; the first rule that
supplies a value for `c`. `binding` is the client's existing binding
(`none` for DHCPINFORM, where the server "MUST NOT check for an existing
lease", §3.4). -/
def ServerConfig.later (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (c : UInt8) : Option Bytes :=
  let differs : Option Bytes → Option Bytes := fun v =>
    match v with
    | some x => if cfg.hostReq net c = some x then none else some x
    | none => none
  let fromBinding := differs (binding.bind (fun b => b.params c))
  let fromClient := cfg.perClient (.scoped (cfg.subnetOf net) req.key) c
  let fromClass := (req.opts 60).bind (fun cls =>
    if cfg.understandsClass cls then cfg.perClass cls c else none)
  let fromSubnet := differs (cfg.perSubnet (cfg.subnetOf net) c)
  fromBinding <|> fromClient <|> fromClass <|> fromSubnet

/-- RFC 2131 §4.3.1: apply the rules in the stated order. A requested
parameter takes the explicit default, otherwise the recognized Host
Requirements default, otherwise no value. Later rules cannot override
that selection or the explicit MUST NOT. For unrequested parameters the
first applicable binding, client, class or subnet rule supplies the value. -/
def ServerConfig.choices (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (c : UInt8) : List (Option Bytes) :=
  if req.requests c then
    [cfg.explicit c <|> cfg.hostReq net c]
  else [cfg.later binding net req c]

/-- A selection `want` of every parameter's value obeys §4.3.1. -/
def ServerConfig.SelectOk (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (want : UInt8 → Option Bytes) : Prop :=
  ∀ c, want c ∈ cfg.choices binding net req c

/-- RFC 2131 §4.3.1, the lease expiration in a DHCPOFFER: with no lease
requested and a current address, "the lease expiration time previously
assigned to that address"; with no lease requested and no address, "a
locally configured default lease time"; with a lease requested, the
server's choice. §3.3: "the server may return a shorter lease duration to
the client than the server commits". -/
def OfferLeaseMust (cfg : ServerConfig) (db : ServerDb) (now : Nat) (rxIface : IPv4)
    (req m : Message) : Prop :=
  ∃ d, m.durationOpt 51 = some d ∧
    (req.has 51 = false →
      match db.active now (cfg.key req rxIface) with
      | some b => durLe d (relTo now b.expiry) = true
      | none => durLe d cfg.defaultLease = true)

/-- A DHCPACK to a DHCPREQUEST commits the binding (§3.1 step 4: "commits
the binding for the client to persistent storage"): the acknowledged
address may be given to the client, the new binding holds it unexpired,
the lease sent is at most the one committed (§3.3), and an extension of a
lease named by 'ciaddr' needs "local administrative authority" (§4.3.2). -/
def AckCommits (cfg : ServerConfig) (db db' : ServerDb) (now : Nat) (rxIface : IPv4)
    (req m : Message) : Prop :=
  let k := cfg.key req rxIface
  db.mayGive now k m.yiaddr ∧
  (∃ b', db'.binding k = some b' ∧ b'.addr = m.yiaddr ∧ b'.released = false ∧
    ltT (some now) b'.expiry = true ∧
    (∃ d, m.durationOpt 51 = some d ∧ durLe d (relTo now b'.expiry) = true) ∧
    (∀ c v, isConfigParam c = true → m.opts c = some v → b'.params c = some v) ∧
    (req.ciaddr ≠ 0 → ¬ cfg.authority req.ciaddr →
      ∃ b, db.binding k = some b ∧ b.addr = req.ciaddr ∧ b.expiry = b'.expiry)) ∧
  db'.unavailable = db.unavailable ∧
  -- RFC 2131 section 4.3.4 recommends retaining initialization history;
  -- it does not require keeping released or expired records forever.
  -- Eviction may remove only a closed record, never another active lease.
  (∀ k', k' ≠ k → db'.binding k' = db.binding k' ∨
    (db.active now k' = none ∧ db'.binding k' = none))

/-- All server MUSTs on one reply datagram, with `want` the §4.3.1
selection. -/
def ServerEncodeMust (self : IPv4 → Prop) (want : UInt8 → Option Bytes)
    (s : ServerSend) (m : Message) (b : Bytes) : Prop :=
  Conforms b m ∧ ServerSendMust self s m ∧ ServerTimesMust m ∧
    ServerParamsMust self want s m ∧ ServerBytesMust s b ∧ ServerOrderMust s m b ∧
    ServerAddressMust s m

/-- The complete contract for an actual reply, including selected
parameters, routing, size, source ownership and server reachability.
An INFORM intentionally has no existing-binding input to selection. -/
def ServerReplyOk (self : IPv4 → Prop) (cfg : ServerConfig) (rxIface : IPv4)
    (db : ServerDb) (req : Message) (x : ServerSend × Message × Bytes × Dest) : Prop :=
  let binding := match x.1 with
    | .ackInform _ => none
    | _ => db.binding (cfg.key req rxIface)
  (∃ want, cfg.SelectOk binding (netOf req rxIface) req want ∧
    ServerEncodeMust self want x.1 x.2.1 x.2.2.1) ∧
    ReplyDestOk cfg.canUnicast x.1 x.2.1 x.2.2.2 ∧
    DatagramSizeOk x.2.2.1 x.2.2.2 ∧
    x.2.2.1.length + x.2.2.2.ipHeaderLength + 8 ≤
      ((req.u16Opt 57).map UInt16.toNat).getD 576 ∧
    (∃ a, x.2.2.2.srcIp = some a ∧ self a) ∧
    (∃ a, x.2.1.serverId = some a ∧ cfg.reachable (cfg.subnetOf (netOf req rxIface)) a)

/-- One server step at time `now` on receiving `req` on the interface with
address `rxIface` (RFC 2131 §3.1, §3.2, §3.4, §4.2, §4.3): the reply it
may send (or none) and the new database. Servers "are not required to
respond to every DHCPDISCOVER and DHCPREQUEST" (§4.2). -/
def ServerStep (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (rxIface : IPv4)
    (db : ServerDb) (req : Message) (reply : Option (ServerSend × Message)) (db' : ServerDb) :
    Prop :=
  let k := cfg.key req rxIface
  let net := netOf req rxIface
  match req.op, req.msgType with
  | .bootRequest, some .discover =>
    -- §3.1 step 2, §4.3.1: an OFFER of an available address, or nothing.
    -- "servers have not committed any network address assignments on the
    -- basis of a DHCPOFFER" (§4.3.2).
    db.sameLeases db' ∧
    (reply = none ∨ ∃ m, reply = some (.offer req, m) ∧ db.mayGive now k m.yiaddr ∧
      OfferLeaseMust cfg db now rxIface req m)
  | .bootRequest, some .request =>
    match req.serverId with
    | some sid =>
      -- §3.1 step 4: the selected server commits the binding and ACKs, or
      -- NAKs if it cannot satisfy the request.
      (self sid →
        (reply = none ∧ db.sameLeases db') ∨
        (∃ m, reply = some (.nak req, m) ∧ db.sameLeases db') ∨
        (∃ m, reply = some (.ackRequest req, m) ∧ AckCommits cfg db db' now rxIface req m)) ∧
      -- §3.1 step 4: a server not selected takes it as a decline of its
      -- offer and does not answer.
      (¬ self sid → reply = none ∧ db.sameLeases db')
    | none =>
      -- §4.3.2 INIT-REBOOT: with the network correct, "If the DHCP server
      -- has no record of this client, then it MUST remain silent".
      (req.isInitRebootRequest = true → db.binding k = none →
        (∀ r, req.requestedIp = some r → cfg.onSubnet net r) → reply = none) ∧
      ((reply = none ∧ db.sameLeases db') ∨
       (∃ m, reply = some (.nak req, m) ∧ db.sameLeases db') ∨
       (∃ m, reply = some (.ackRequest req, m) ∧ AckCommits cfg db db' now rxIface req m))
  | .bootRequest, some .decline =>
    -- §4.3.3: "The server MUST mark the network address as not available".
    reply = none ∧
    (∀ a, db'.unavailable a ↔ (db.unavailable a ∨ req.requestedIp = some a)) ∧
    (match db.binding k with
     | none => db'.binding k = none
     | some b => if req.requestedIp = some b.addr then
         db'.binding k = some b ∨ db'.binding k = none ∨
           db'.binding k = some { b with released := true }
       else db'.binding k = some b) ∧
    (∀ k', k' ≠ k → db'.binding k' = db.binding k')
  | .bootRequest, some .release =>
    -- §4.3.4: "the server marks the network address as not allocated" and
    -- may keep the record (the lease is named by the client and 'ciaddr',
    -- §3.1 step 6); retaining initialization parameters is a SHOULD.
    reply = none ∧ db'.unavailable = db.unavailable ∧
    (match db.binding k with
     | some b => if b.addr = req.ciaddr then
         db'.binding k = none ∨ db'.binding k = some { b with released := true }
       else db'.binding k = db.binding k
     | none => db'.binding k = none) ∧
    (∀ k', k' ≠ k → db'.binding k' = db.binding k')
  | .bootRequest, some .inform =>
    -- §3.4, §4.3.5: an ACK with local parameters, no address allocation;
    -- the server "MUST NOT check for an existing lease". "The server
    -- responds to a DHCPINFORM message by sending a DHCPACK message"
    -- (§4.3.5), and §4.2 excepts no DHCPINFORM: "DHCP servers are not
    -- required to respond to every DHCPDISCOVER and DHCPREQUEST message
    -- they receive". So the server is silent only when no reply meets
    -- every rule. All reply rules must hold together: parameter selection
    -- and client-subnet reachability (sections 4.3.1 and 4.1), direct
    -- addressing (section 4.3.5, never to 'ciaddr' 0), and encoding and
    -- size. Testing the core message alone could demand a reply with no
    -- valid server identifier.
    db.sameLeases db' ∧
      ((reply = none ∧ ¬ ∃ x, x.1 = .ackInform req ∧
        ServerReplyOk self cfg rxIface db req x) ∨
       ∃ m, reply = some (.ackInform req, m))
  | _, _ =>
    -- §4.3: a server receives DHCPDISCOVER, DHCPREQUEST, DHCPDECLINE,
    -- DHCPRELEASE and DHCPINFORM from clients only.
    reply = none ∧ db.sameLeases db'

/-- A whole server step is correct when the step is allowed and its reply
(message, datagram and addressing) meets every MUST. -/
def ServerStepOk (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (rxIface : IPv4)
    (db : ServerDb) (req : Message) (reply : Option (ServerSend × Message × Bytes × Dest))
    (db' : ServerDb) : Prop :=
  ServerStep self cfg now rxIface db req (reply.map fun x => (x.1, x.2.1)) db' ∧
  ∀ x, reply = some x → ServerReplyOk self cfg rxIface db req x

/-- RFC 2131 §2 and RFC 2132 §8.4, §9.13: fields the server must ignore
cannot influence its decision. Reserved flags are still copied to replies
as Table 3 requires. Vendor data and class identifiers are ignored when
the server does not interpret that vendor's information. -/
def ServerConfig.effectiveRequest (cfg : ServerConfig) (req : Message) : Message :=
  let vendor := cfg.understandsVendor (req.opts 60)
  let cls := (req.opts 60).any cfg.understandsClass
  { req with reservedFlags := 0, opts := fun c =>
      if (c == 43 && !vendor) || (c == 60 && !cls) then none else req.opts c }

/-- RFC 2131 Table 3: compare reply decisions after removing the copied
reserved bits and the embedded request. Padding and option splitting are
encoding choices, so the comparison is on decoded messages and routing. -/
def serverReplyMeaning (out : Option (ServerSend × Message × Bytes × Dest)) :
    Option (Message × Dest) :=
  out.map (fun x => ({ x.2.1 with reservedFlags := 0 }, x.2.2.2))

/-- RFC 2131 §2, §3 and Table 5: a client request that breaks no client
rule, allowing the relay to change hops and giaddr and allowing reserved
flags that the server is required to ignore. The server contract does not
depend on it (`ServerImplOk` binds every request); the examples use it to
show their requests are ones a conforming client sends. -/
def ServerRequestOk (req : Message) : Prop :=
  ∃ b intent, Conforms b req ∧
    ClientSendMust req.htype req.hwAddr intent
      { req with hops := 0, giaddr := 0, reservedFlags := 0 }

/-- RFC 2131 §2, §3.4, §4.3.5 and RFC 2132 §8.4, §9.13: a server
implementation, with its explicit internal/random state `σ`, obeys each
step contract, for every message its decoder hands it. The server rules
of the RFC are not conditional on the client's conduct: §4.3.3 "If the
server receives a DHCPDECLINE message ... The server MUST mark the network
address as not available" and Table 3 bind the server whatever client rule
the request breaks (a DHCPDECLINE with a nonzero 'secs', say). A step may
always stay silent on such a request, except to a DHCPINFORM a full reply
exists for; what it does send or record obeys every rule. For the same
state, ignored input fields cannot change its reply or lease updates.
DHCPINFORM replies cannot depend on any existing binding, even indirectly
through optional parameters or whether to answer. This relational
obligation cannot be expressed by checking a single output alone. -/
def ServerImplOk {σ : Type} (self : IPv4 → Prop) (cfg : ServerConfig)
    (step : σ → Nat → IPv4 → ServerDb → Message →
      Option (ServerSend × Message × Bytes × Dest) × ServerDb) : Prop :=
  (∀ st now iface db req,
    let out := step st now iface db req
    ServerStepOk self cfg now iface db req out.1 out.2) ∧
  (∀ st now iface db a b,
    cfg.effectiveRequest a = cfg.effectiveRequest b →
    let x := step st now iface db a
    let y := step st now iface db b
    serverReplyMeaning x.1 = serverReplyMeaning y.1 ∧
      x.2.binding = y.2.binding ∧ x.2.unavailable = y.2.unavailable) ∧
  (∀ st now iface db db' req, req.msgType = some .inform →
    serverReplyMeaning (step st now iface db req).1 =
      serverReplyMeaning (step st now iface db' req).1)

/-- RFC 2131 §2 and RFC 2132 §9.14: client identifiers assigned to
different interfaces on one subnet must be distinct. This is an
obligation on the actual population and its administrative assignment,
not a requirement that a client discover other clients' identifiers. -/
def ClientIdentifiersMust {ι : Type} (subnet : ι → IPv4) (id : ι → Option Bytes) : Prop :=
  ∀ a b v, subnet a = subnet b → id a = some v → id b = some v → a = b

/-- RFC 2131 §4.4.1: when probing a proposed address with ARP before
configuration, use the client's hardware address and a zero sender IP.
The result of that external probe is the client's `inUse` input. -/
def ClientArpProbeMust (hw senderHw : Bytes) (senderIp : IPv4) : Prop :=
  senderHw = hw ∧ senderIp = 0

/-- RFC 2131 §4.3.1: the new address "SHOULD be chosen as follows: The
client's current address as recorded in the client's current binding,
ELSE The client's previous address as recorded in the client's (now
expired or released) binding, if that address is in the server's pool of
available addresses and not already allocated, ELSE The address requested
in the 'Requested IP Address' option, if that address is valid and not
already allocated, ELSE A new address allocated from the server's pool of
available addresses" on the request's subnet. -/
def OfferAddrShould (cfg : ServerConfig) (db : ServerDb) (now : Nat) (net : IPv4)
    (req : Message) (a : IPv4) : Prop :=
  let k := ClientKey.scoped (cfg.subnetOf net) req.key
  let usable := fun p => cfg.pool (cfg.subnetOf net) p ∧ db.mayGive now k p
  let prevUnusable := ∀ p, db.previous now k = some p → ¬ usable p
  let reqUnusable := ∀ r, req.requestedIp = some r → ¬ usable r
  (∀ b, db.active now k = some b → a = b.addr) ∧
  (db.active now k = none → ∀ p, db.previous now k = some p → usable p → a = p) ∧
  (db.active now k = none → prevUnusable → ∀ r, req.requestedIp = some r → usable r → a = r) ∧
  (db.active now k = none → prevUnusable → reqUnusable → cfg.pool (cfg.subnetOf net) a)

/-- RFC 2131 SHOULDs on a server step: `rxSrc` and `rxDst` are the actual
received IP addresses, distinguishing routed unicast from local broadcast.
The address choice of §4.3.1; T1 and
T2 "adjusted from their original values to take account of the time
remaining on the lease" (§4.4.5): they name the same moments as the
binding's; a NAK when the selected server "is unable to satisfy the
DHCPREQUEST" (§3.1 step 4); for INIT-REBOOT a NAK when the client "is on
the wrong net" or "the client's notion of its IP address" is not correct
(§4.3.2); for RENEWING "should return a DHCPACK message regardless"
(§4.3.2); for REBINDING "SHOULD check 'ciaddr' for correctness before
replying" (§4.3.2); the 'server identifier' "the IP address the server
is using for communication on that subnet" (giaddr zero) or "an address
from the interface on which the message was recieved" (through a relay),
§4.1, both an address of the server on the receiving interface's subnet;
"the server SHOULD NOT reuse the selected network address before the
client responds to the server's DHCPOFFER message" (§4.3.1) and "servers
SHOULD NOT reuse offered addresses" (§4.3.2): an offer is recorded, and an
address on record as offered to another client is not offered or
acknowledged; "The server SHOULD check the network address in a
DHCPINFORM message for consistency" (§3.4). -/
def ServerStepShould (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (rxIface : IPv4)
    (rxSrc rxDst : IPv4)
    (db : ServerDb) (req : Message) (reply : Option (ServerSend × Message)) (db' : ServerDb) :
    Prop :=
  let k := cfg.key req rxIface
  let net := netOf req rxIface
  (∀ m, reply = some (.offer req, m) → OfferAddrShould cfg db now net req m.yiaddr) ∧
  (∀ m b, reply = some (.offer req, m) → req.has 51 = false → db.active now k = some b →
    m.durationOpt 58 = some (relTo now b.t1) ∧ m.durationOpt 59 = some (relTo now b.t2)) ∧
  (∀ m b', reply = some (.ackRequest req, m) → db'.binding k = some b' →
    m.durationOpt 58 = some (relTo now b'.t1) ∧ m.durationOpt 59 = some (relTo now b'.t2)) ∧
  (∀ sid r, req.msgType = some .request → req.serverId = some sid → self sid →
    req.requestedIp = some r → ¬ db.mayGive now k r → ∃ m, reply = some (.nak req, m)) ∧
  (req.isInitRebootRequest = true → ∀ r, req.requestedIp = some r →
    (¬ cfg.onSubnet net r ∨ ∃ b, db.binding k = some b ∧ b.addr ≠ r) →
    ∃ m, reply = some (.nak req, m)) ∧
  (req.msgType = some .request → req.has 54 = false → req.ciaddr ≠ 0 →
    (∃ b, db.active now k = some b ∧ b.addr = req.ciaddr) →
    ∃ m, reply = some (.ackRequest req, m)) ∧
  (∀ m, reply = some (.ackRequest req, m) → req.ciaddr ≠ 0 →
    (req.giaddr ≠ 0 ∨ rxDst = limitedBroadcast) →
    cfg.onSubnet (arrivalNetOf req rxIface) req.ciaddr) ∧
  (∀ x m, reply = some (x, m) →
    ∃ a, m.serverId = some a ∧ (a = rxIface ∨ (self a ∧ cfg.onSubnet rxIface a))) ∧
  (∀ m, reply = some (.offer req, m) → db'.offered m.yiaddr = some k) ∧
  (∀ m k', (reply = some (.offer req, m) ∨ reply = some (.ackRequest req, m)) →
    db.offered m.yiaddr = some k' → k' = k) ∧
  (∀ m, reply = some (.ackInform req, m) → req.ciaddr ≠ 0 ∧
    (if req.giaddr ≠ 0 ∨ rxDst = limitedBroadcast
     then cfg.onSubnet (arrivalNetOf req rxIface) req.ciaddr
     else req.ciaddr = rxSrc)) ∧
  (req.msgType = some .release → ∀ b, db.binding k = some b → b.addr = req.ciaddr →
    db'.binding k = some { b with released := true })

/-! ### Client (RFC 2131 Figure 5, §3.1, §3.2, §4.4) -/

inductive ClientPhase
  | init | selecting | requesting | initReboot | rebooting | bound | renewing | rebinding
  | informing | informed
  deriving DecidableEq, Repr

/-- A lease as the client records it; times are milliseconds on the
client's clock (`ltT`). RFC 2131 section 4.4.5 permits fractional-second
default T1 and T2 even though lease options are integral wire seconds. -/
structure Lease where
  addr : IPv4
  server : IPv4
  t1 : Option Nat
  t2 : Option Nat
  expiry : Option Nat

structure ClientState where
  phase : ClientPhase
  /-- 'xid' of the request now outstanding. -/
  xid : UInt32
  /-- When the request the lease will count from was sent (§4.4.1, §4.4.2,
  §4.4.5). -/
  sentAt : Nat
  /-- Table 5: the beginning of the current DHCP initialization or renewal
  process, used by the elapsed 'secs' field. -/
  processStartedAt : Nat
  /-- 'secs' of the DHCPDISCOVER (§3.1 step 3). -/
  discoverSecs : UInt16
  /-- IP destination of the DHCPDISCOVER (§3.1 step 3). -/
  discoverDst : IPv4
  offers : List Message
  /-- The DHCPOFFER selected in SELECTING. -/
  chosen : Option Message
  lease : Option Lease
  /-- The lease remembered from before, verified from INIT-REBOOT (§3.2,
  §4.4.2). -/
  remembered : Option Lease
  /-- The externally configured address used for this DHCPINFORM exchange
  (§4.4.3), retained for retransmission. -/
  informAddr : Option IPv4
  /-- §4.4.4: finite remaining unicast retries before falling back to
  broadcast. Chosen once per exchange; no fixed retry count is required. -/
  unicastLeft : Nat
  /-- The actual destination of the last initialization request. -/
  lastDst : IPv4
  /-- Whether this exchange has tried the broadcast fallback (§4.4.4). -/
  broadcastTried : Bool
  /-- The 'client identifier' the client "is configured to send" (RFC 6842
  §3), if any. No step changes it. -/
  clientId : Option Bytes
  /-- The interface's hardware type and address, the 'htype' and 'chaddr'
  of every message the client sends (Table 5). No step changes them. -/
  htype : UInt8
  hw : Bytes
  /-- Addresses the client may not reuse through INIT-REBOOT: §3.2 step 3,
  "If the client receives a DHCPNAK message, it cannot reuse its
  remembered network address. It must instead request a new address by
  restarting the configuration process, this time using the
  (non-abbreviated) procedure described in section 3.1." An address leaves
  the list when that procedure gives it to the client again. -/
  noReuse : List IPv4

/-- §4.4.4: an unanswered exchange may keep unicasting only while its
finite retry budget remains. Once broadcast is used, subsequent retries
continue to use it. The budget decreases in each retransmission step. -/
def ClientState.fallbackDestOk (s : ClientState) (dst : IPv4) : Prop :=
  dst = limitedBroadcast ∨
    (dst = s.lastDst ∧ dst ≠ limitedBroadcast ∧ 0 < s.unicastLeft)

/-- §4.4.5: "T1 MUST be earlier than T2, which, in turn, MUST be earlier
than the time at which the client's lease will expire." -/
def LeaseTimesOk (t1 t2 expiry : Option Nat) : Prop :=
  (ltT t1 t2 ∧ ltT t2 expiry) ∨ (expiry = none ∧ t1 = none ∧ t2 = none)

/-- A lease the client may record from DHCPACK `ack` to a request sent at
`sentAt` (§3.3, §4.4.1, §4.4.2, §4.4.5): expiry = send time + lease time;
client moments are milliseconds, wire durations are seconds.
provided T1 and T2 are the intervals specified by RFC 2132 §9.11 and
§9.12, measured from that send time. Unspecified timers obey
`LeaseTimesOk`, with the defaults and random fuzz in `LeaseTimesShould`.
The ACK names its server (Table 3: 'server identifier' MUST), which the
client keeps for RENEWING and DHCPRELEASE (§4.1 "DHCP clients MUST use the
IP address provided in the 'server identifier' option for any unicast
requests to the DHCP server"), and its 'yiaddr' is an address a host may
have (RFC 1122 §3.2.1.3, `usableAddress`): the client sends its renewals
from it (§4.4.5). -/
def LeaseFrom (sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  l.addr = ack.yiaddr ∧
  ack.serverId = some l.server ∧
  usableAddress ack.yiaddr (ack.addrOpt 1) = true ∧
  (match ack.durationOpt 51 with
   | some (.seconds n) => l.expiry = some (sentAt + 1000 * n)
   | some .infinity => l.expiry = none
   | none => False) ∧
  (∀ d, ack.durationOpt 58 = some d →
    l.t1 = (match d with | .seconds n => some (sentAt + 1000 * n) | .infinity => none)) ∧
  (∀ d, ack.durationOpt 59 = some d →
    l.t2 = (match d with | .seconds n => some (sentAt + 1000 * n) | .infinity => none)) ∧
  LeaseTimesOk l.t1 l.t2 l.expiry

/-- §4.4.5: "T1 defaults to (0.5 * duration_of_lease). T2 defaults to
(0.875 * duration_of_lease)", server values when given; SHOULD be chosen
"with some random fuzz around a fixed value" (stated as within `fuzz`). -/
def LeaseTimesShould (fuzz sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  match ack.durationOpt 51 with
  | some (.seconds n) =>
    let base1 := match ack.durationOpt 58 with | some (.seconds x) => 1000 * x | _ => 1000 * n / 2
    let base2 := match ack.durationOpt 59 with | some (.seconds x) => 1000 * x | _ => 1000 * n * 7 / 8
    (∃ x, l.t1 = some x ∧ sentAt + base1 ≤ x + fuzz ∧ x ≤ sentAt + base1 + fuzz) ∧
    (∃ x, l.t2 = some x ∧ sentAt + base2 ≤ x + fuzz ∧ x ≤ sentAt + base2 + fuzz)
  | _ => True

/-- Messages the client is waiting for: BOOTREPLY with the outstanding
'xid' (§4.4.1, §4.4.2, §4.4.3, §4.4.5) that names this client. A reply
names its client as §4.2 identifies clients: by the 'client identifier'
when the reply carries one, else by the hardware address. With an
identifier, RFC 6842 §3: "the client MUST compare that client identifier
to the one it is configured to send. If the two client identifiers do not
match, the client MUST silently discard the message". Without one, the
reply's 'htype' and 'chaddr' are the request's (Table 3: "'chaddr' from
client DHCPDISCOVER message"), so a reply with another hardware address
answers another client: the 'xid' "alone cannot guarantee that a
particular response is for a particular client, as 'xid' values generated
by multiple clients within a subnet need not be unique" (RFC 6842 §2).
Every other message falls to a discard step. -/
def ClientState.matches (s : ClientState) (m : Message) : Prop :=
  m.op = .bootReply ∧ m.xid = s.xid ∧
    match m.opts 61 with
    | some id => s.clientId = some id
    | none => m.htype = s.htype ∧ m.hwAddr = s.hw

/-- A DHCPOFFER the client can select: it names its server (Table 3:
'server identifier' MUST; §4.4.1, the client "records the address of the
server that supplied the parameters from the 'server identifier' field")
and offers an address a host may have (RFC 1122 §3.2.1.3, `hostAddress`;
the client would put it in the 'requested IP address' option, §3.1 step
3). -/
def selectableOffer (m : Message) : Prop :=
  m.msgType = some .offer ∧ m.serverId.isSome = true ∧ hostAddress m.yiaddr = true

/-- The address the outstanding DHCPREQUEST asks for (Table 4): the chosen
offer's 'yiaddr' in REQUESTING, the remembered address in REBOOTING, the
leased address in RENEWING and REBINDING. -/
def ClientState.requested (s : ClientState) : Option IPv4 :=
  match s.phase with
  | .requesting => s.chosen.map (·.yiaddr)
  | .rebooting => s.remembered.map (·.addr)
  | .renewing | .rebinding => s.lease.map (·.addr)
  | _ => none

/-- The lease a DHCPACK gives for the outstanding DHCPREQUEST, timed from
that request (`LeaseFrom`). §3.1 step 4: "The 'yiaddr' field in the
DHCPACK messages is filled in with the selected network address", so a
DHCPACK for another address does not answer the request. Its 'server
identifier' may be any address of the server: "A server with multiple
network address (e.g., a multi-homed host) MAY use any of its network
addresses in outgoing DHCP messages" (§4.1). -/
def ClientState.LeaseOf (s : ClientState) (ack : Message) (l : Lease) : Prop :=
  LeaseFrom s.sentAt ack l ∧ s.requested = some l.addr

inductive ClientEvent
  /-- Start, or restart from INIT, with no remembered lease (INIT) or
  with one (INIT-REBOOT). -/
  | boot (remembered : Option Lease) (now : Nat)
  /-- Start with an externally configured address (§4.4.3). -/
  | startInform (addr : IPv4) (now : Nat)
  /-- A message arrives. `inUse`: the client's check of the address in a
  DHCPACK found it in use (§3.1 step 5, §3.2 step 3, §4.4.1). -/
  | recv (m : Message) (inUse : Bool) (now : Nat)
  /-- The client picks a collected DHCPOFFER (§4.4.1). -/
  | select (offer : Message) (now : Nat)
  | timeT1 (now : Nat)
  | timeT2 (now : Nat)
  | expire (now : Nat)
  | retransmit (now : Nat)
  /-- Retransmissions gave no answer (§3.1 step 5, §3.2 step 3, §4.4.3). -/
  | giveUp (now : Nat)
  | release (now : Nat)

/-- The time an event happens, on the client's clock. -/
def ClientEvent.time : ClientEvent → Nat
  | .boot _ t | .startInform _ t | .recv _ _ t | .select _ t | .timeT1 t | .timeT2 t
  | .expire t | .retransmit t | .giveUp t | .release t => t

def ClientEvent.isRetransmit : ClientEvent → Bool
  | .retransmit _ => true
  | _ => false

/-- One client step: from `s` on event `e` to `s'`, sending `out` (each a
message with the data its rules refer to). Every sent message must also
satisfy `ClientSendMust` and `ClientDestOk`. `hw` and `htype` identify the
interface. -/
inductive ClientStep : ClientState → ClientEvent → ClientState → List (ClientSend × Message) → Prop
  /-- INIT: send DHCPDISCOVER with a fresh 'xid', go to SELECTING (§4.4.1). -/
  | discover (s : ClientState) (now : Nat) (dst : IPv4) (budget : Nat) (m : Message) :
      ClientStep s (.boot none now)
        { s with phase := .selecting, xid := m.xid, sentAt := now, processStartedAt := now,
                 discoverSecs := m.secs,
                 discoverDst := dst, offers := [], chosen := none, lease := none,
                 remembered := none, informAddr := none, unicastLeft := budget,
                 lastDst := dst, broadcastTried := dst == limitedBroadcast }
        [(.discover dst, m)]
  /-- INIT-REBOOT: send DHCPREQUEST with the remembered address, go to
  REBOOTING (§4.4.2), unless a DHCPNAK took that address (§3.2 step 3). -/
  | reboot (s : ClientState) (l : Lease) (now : Nat) (dst : IPv4) (budget : Nat) (m : Message) :
      (s.remembered = some l ∨ s.lease = some l) →
      LeaseTimesOk l.t1 l.t2 l.expiry →
      l.addr ∉ s.noReuse →
      ClientStep s (.boot (some l) now)
        { s with phase := .rebooting, xid := m.xid, sentAt := now, processStartedAt := now,
                 offers := [], chosen := none,
                 lease := none, remembered := some l, informAddr := none,
                 unicastLeft := budget, lastDst := dst, broadcastTried := dst == limitedBroadcast }
        [(.requestInitReboot l.addr, m)]
  /-- §4.4.3: send DHCPINFORM. -/
  | inform (s : ClientState) (a : IPv4) (now : Nat) (dst : IPv4) (budget : Nat) (m : Message) :
      ClientStep s (.startInform a now)
        { s with phase := .informing, xid := m.xid, sentAt := now, processStartedAt := now,
                 informAddr := some a,
                 lease := none, remembered := none, chosen := none, offers := [],
                 unicastLeft := budget, lastDst := dst, broadcastTried := dst == limitedBroadcast }
        [(.inform a, m)]
  /-- SELECTING: collect the selectable DHCPOFFERs with the DHCPDISCOVER's
  'xid'. -/
  | collect (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .selecting → s.matches m → selectableOffer m →
      ClientStep s (.recv m u now) { s with offers := s.offers ++ [m] } []
  /-- SELECTING: an offer with another 'xid' "must be silently discarded";
  "Any arriving DHCPACK messages must be silently discarded" (§4.4.1). An
  offer the client cannot select (`selectableOffer`) is not kept either. -/
  | selectingDiscard (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .selecting → ¬ (s.matches m ∧ selectableOffer m) →
      ClientStep s (.recv m u now) s []
  /-- SELECTING: pick an offer carrying a server identifier and broadcast
  the DHCPREQUEST, go to REQUESTING (§3.1 step 3, §4.4.1). The lease counts
  from this DHCPREQUEST: "the sum of the time at which the original request
  was sent and the duration of the lease" (§4.4.1), "the time at which the
  client sent the DHCPREQUEST message" (§4.4.2, §4.4.5). -/
  | select (s : ClientState) (o : Message) (now : Nat) (budget : Nat) (m : Message) :
      s.phase = .selecting → o ∈ s.offers → selectableOffer o →
      ClientStep s (.select o now)
        { s with phase := .requesting, chosen := some o, xid := m.xid, sentAt := now,
                 unicastLeft := budget, lastDst := s.discoverDst,
                 broadcastTried := s.discoverDst == limitedBroadcast }
        [(.requestSelecting o s.discoverSecs s.discoverDst false, m)]
  /-- REQUESTING or REBOOTING: a matching DHCPACK whose address is not in
  use: record the lease, go to BOUND (§4.4.1, §4.4.2). -/
  | ackBound (s : ClientState) (m : Message) (now : Nat) (l : Lease) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.matches m → m.msgType = some .ack →
      s.LeaseOf m l →
      ltT (some now) l.expiry = true →
      (s.phase = .rebooting → l.addr ∉ s.noReuse) →
      ClientStep s (.recv m false now)
        { s with phase := .bound, lease := some l, remembered := some l,
                 noReuse := if s.phase = .requesting then s.noReuse.filter (· ≠ l.addr)
                            else s.noReuse } []
  /-- REQUESTING or REBOOTING: the DHCPACK's address is in use: the client
  "MUST send a DHCPDECLINE message to the server" and goes to INIT (§3.1
  step 5, §3.2 step 3, §4.4.1). -/
  | ackDecline (s : ClientState) (m : Message) (now : Nat) (srv : IPv4) (d : Message) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.matches m → m.msgType = some .ack →
      m.serverId = some srv →
      ClientStep s (.recv m true now)
        { s with phase := .init, lease := none, remembered := none, chosen := none, offers := [] }
        [(.decline m.yiaddr srv, d)]
  /-- REQUESTING, REBOOTING, RENEWING, REBINDING: a matching DHCPNAK: go to
  INIT (Figure 5, §3.1 step 5, §3.2 step 3); stop using the address. In
  REBOOTING the remembered address may not be reused (§3.2 step 3). -/
  | nak (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
        s.phase = .rebinding) →
      s.matches m → m.msgType = some .nak →
      ClientStep s (.recv m u now)
        { s with phase := .init, lease := none, chosen := none, offers := [],
                 remembered := none,
                 noReuse := (if s.phase = .rebooting then (s.remembered.map (·.addr)).toList
                             else []) ++ s.noReuse } []
  /-- Messages a state does not act on are discarded: in REQUESTING and
  REBOOTING anything but a matching DHCPACK or DHCPNAK (Figure 5
  "DHCPOFFER/Discard"); in BOUND everything (Figure 5); in RENEWING and
  REBINDING anything but a matching DHCPACK or DHCPNAK (§4.4.5 "Any
  DHCPACK messages that arrive with an 'xid' that does not match ... are
  silently discarded"); in INFORMING anything but a matching DHCPACK. -/
  | discard (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .bound ∨ s.phase = .informed ∨ s.phase = .init ∨ s.phase = .initReboot ∨
        ((s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
          s.phase = .rebinding) ∧
          ¬ (s.matches m ∧ (m.msgType = some .ack ∨ m.msgType = some .nak))) ∨
        (s.phase = .informing ∧ ¬ (s.matches m ∧ m.msgType = some .ack))) →
      ClientStep s (.recv m u now) s []
  /-- Sections 3.7, 4.4.1 and 4.4.5: an ACK whose lease parameters
  cannot describe a coherent lease of the requested address cannot
  initialize or renew the client. In particular, matching xid and hardware
  do not make an inverted T1/T2 pair, another address than the one
  requested, or an address no host may have usable. Keep waiting for a
  usable response. -/
  | unusableAck (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨ s.phase = .rebinding) →
      s.matches m → m.msgType = some .ack →
      (¬ ∃ lease, s.LeaseOf m lease) →
      ClientStep s (.recv m u now) s []
  /-- INFORMING: a matching DHCPACK completes configuration (§4.4.3). -/
  | informAck (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .informing → s.matches m → m.msgType = some .ack →
      ClientStep s (.recv m u now) { s with phase := .informed } []
  /-- BOUND: at T1, unicast a DHCPREQUEST to the leasing server, go to
  RENEWING (§4.4.5). A renewal before T1 is allowed ("A client MAY choose
  to renew or extend its lease prior to T1"). -/
  | renew (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .bound → s.lease = some l →
      ClientStep s (.timeT1 now)
        { s with phase := .renewing, xid := m.xid, sentAt := now, processStartedAt := now }
        [(.requestRenewing l.addr l.server, m)]
  /-- RENEWING: at T2, broadcast a DHCPREQUEST, go to REBINDING (§4.4.5). -/
  | rebind (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .renewing → s.lease = some l → (∃ t, l.t2 = some t ∧ t ≤ now) →
      ClientStep s (.timeT2 now) { s with phase := .rebinding, xid := m.xid, sentAt := now }
        [(.requestRebinding l.addr, m)]
  /-- RENEWING or REBINDING: a matching DHCPACK: new lease counted from the
  time the DHCPREQUEST was sent, back to BOUND (§4.4.5). -/
  | reacquire (s : ClientState) (l l' : Lease) (m : Message) (now : Nat) :
      (s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l → s.matches m →
      m.msgType = some .ack → s.LeaseOf m l' →
      ltT (some now) l'.expiry = true →
      ClientStep s (.recv m false now)
        { s with phase := .bound, lease := some l', remembered := some l' } []
  /-- §3.7 and §4.4.5: an ACK received after its lease has already expired
  cannot authorize use of that address; restart configuration. -/
  | expiredAck (s : ClientState) (m : Message) (now : Nat) (l : Lease) :
      (s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
        s.phase = .rebinding) → s.matches m → m.msgType = some .ack →
      s.LeaseOf m l →
      ltT (some now) l.expiry = false →
      ClientStep s (.recv m false now)
        { s with phase := .init, lease := none, chosen := none, offers := [] } []
  /-- Lease expired before a DHCPACK: go to INIT and "MUST immediately stop
  any other network processing" (§4.4.5, §3.7). `ClientExpiryMust` makes
  this the only step once the expiry has come. -/
  | expire (s : ClientState) (l : Lease) (now : Nat) :
      (s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l →
      ltT (some now) l.expiry = false →
      ClientStep s (.expire now) { s with phase := .init, lease := none, chosen := none } []
  /-- Retransmission of the outstanding message (§4.1, §3.1 step 5, §4.4.5):
  same kind of message; a DHCPDISCOVER may take a new 'xid' (§4.1), and a
  new destination: "If the client receives
  no response to DHCP messages sent to the IP address of a known DHCP
  server, the DHCP client reverts to using the IP broadcast address"
  (§4.4.4). -/
  | retransmitDiscover (s : ClientState) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .selecting → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid, discoverDst := dst,
                 discoverSecs := if m.xid = s.xid then s.discoverSecs else m.secs,
                 offers := if m.xid = s.xid then s.offers else [],
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.discover dst, m)]
  | retransmitRequest (s : ClientState) (o : Message) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .requesting → s.chosen = some o → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.requestSelecting o s.discoverSecs dst true, m)]
  | retransmitReboot (s : ClientState) (l : Lease) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .rebooting → s.remembered = some l → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.requestInitReboot l.addr, m)]
  | retransmitRenew (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .renewing → s.lease = some l →
      ClientStep s (.retransmit now)
        { s with xid := m.xid, sentAt := if m.xid = s.xid then s.sentAt else now }
        [(.requestRenewing l.addr l.server, m)]
  | retransmitRebind (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .rebinding → s.lease = some l →
      ClientStep s (.retransmit now)
        { s with xid := m.xid, sentAt := if m.xid = s.xid then s.sentAt else now }
        [(.requestRebinding l.addr, m)]
  | retransmitInform (s : ClientState) (a : IPv4) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .informing → s.informAddr = some a → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.inform a, m)]
  /-- No DHCPACK or DHCPNAK after retransmitting: back to INIT (§3.1 step 5,
  §3.2 step 3). -/
  | giveUp (s : ClientState) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.broadcastTried = true →
      ClientStep s (.giveUp now)
        { s with phase := .init, lease := none, chosen := none, offers := [] } []
  /-- §3.2 step 3: after REBOOTING gets no answer, the client "MAY choose to
  use the previously allocated network address and configuration
  parameters for the remainder of the unexpired lease" (BOUND): the
  remembered lease, before its expiry. -/
  | giveUpKeep (s : ClientState) (l : Lease) (now : Nat) :
      s.phase = .rebooting → s.remembered = some l → ltT (some now) l.expiry = true →
      s.broadcastTried = true →
      ClientStep s (.giveUp now) { s with phase := .bound, lease := some l } []
  /-- §4.4.3: with no DHCPACK to its DHCPINFORM "within a reasonable period
  of time", the client "SHOULD begin network processing using suitable
  defaults" (`InformGiveUpDue` says when). -/
  | informGiveUp (s : ClientState) (now : Nat) :
      s.phase = .informing → s.broadcastTried = true →
      ClientStep s (.giveUp now) { s with phase := .informed } []
  /-- §3.1 step 6, §4.4.6: relinquish the lease with a DHCPRELEASE. -/
  | release (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      (s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l →
      ClientStep s (.release now) { s with phase := .init, lease := none, chosen := none }
        [(.release l.addr l.server, m)]

/-- The client may use its leased address only in BOUND, RENEWING and
REBINDING (§3.7, §4.4.5). -/
def ClientState.usesAddress (s : ClientState) : Bool :=
  s.phase == .bound || s.phase == .renewing || s.phase == .rebinding

/-- §4.4.5: "If the lease expires before the client receives a DHCPACK,
the client moves to INIT state, MUST immediately stop any other network
processing"; §3.7: "the client must immediately discontinue use of the
previous network address". In a state that uses the address, once the
lease's expiry has come the only step is `expire`: no message received,
retransmitted or released, and no DHCPACK taken, after that moment. -/
def ClientExpiryMust (s : ClientState) (e : ClientEvent) : Prop :=
  ∀ l x, s.usesAddress = true → s.lease = some l → l.expiry = some x → x ≤ e.time →
    e = .expire e.time

/-- §4.4.5: a run cannot skip T1 or T2 and continue in the earlier phase.
An already expired lease takes priority. `ClientRunOk` fixes the transition
time from the preceding observation; a newly received lease can have T1
already past, in which case renewal is immediate. -/
def ClientTimersMust (s : ClientState) (e : ClientEvent) (s' : ClientState) : Prop :=
  (∀ l t, s.phase = .bound → s.lease = some l → ltT (some e.time) l.expiry = true →
    l.t1 = some t → t ≤ e.time → s'.phase ≠ .bound) ∧
  (∀ l t, s.phase = .renewing → s.lease = some l → ltT (some e.time) l.expiry = true →
    l.t2 = some t → t ≤ e.time → s'.phase ≠ .renewing)

/-- A whole client step is correct when the step is allowed, the state
holds the interface's own hardware type and address, it obeys the
expiry rule, and every message it sends meets its MUSTs and addressing
rules, with any 'client identifier' it carries the configured one
(RFC 6842 §3). -/
def ClientStepOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (s : ClientState) (e : ClientEvent) (s' : ClientState)
    (out : List (ClientSend × Message × Bytes × Dest)) : Prop :=
  ClientStep s e s' (out.map fun x => (x.1, x.2.1)) ∧
  (s.htype = htype ∧ s.hw = hw) ∧
  ClientExpiryMust s e ∧ ClientTimersMust s e s' ∧
  ∀ x ∈ out, ClientSendMust htype hw x.1 x.2.1 ∧ Conforms x.2.2.1 x.2.1 ∧
    ClientDestOk x.1 known x.2.2.2 ∧ DatagramSizeOk x.2.2.1 x.2.2.2 ∧
    x.2.1.opts 61 = s.clientId ∧
    (s'.phase = .selecting ∨ s'.phase = .requesting ∨ s'.phase = .rebooting ∨
      s'.phase = .informing → x.2.2.2.dstIp = s'.lastDst) ∧
    -- Table 5 permits zero instead of elapsed seconds; SELECTING keeps
    -- the DISCOVER value under the more specific rule of §3.1 step 3.
    (match x.1 with
     | .requestSelecting .. => True
     | _ => x.2.1.secs = 0 ∨ x.2.1.secs.toNat = (e.time - s'.processStartedAt) / 1000)

/-- §4.1 retransmission recommendation: delay before retransmission `k`
(0-based) is 4 s doubled each time up to 64 s, randomized by ±1 s;
§4.4.5: in RENEWING and REBINDING, wait half the remaining time to T2 or
to expiry, at least 60 s. Client delays and moments are milliseconds. -/
def BackoffShould (k : Nat) (delay : Nat) : Prop :=
  let base := min (4000 * 2 ^ k) 64000
  base ≤ delay + 1000 ∧ delay ≤ base + 1000

def RenewWaitShould (now target : Nat) (delay : Nat) : Prop :=
  delay = max ((target - now) / 2) 60000

/-- The random words a client draws, uniform 32-bit values from its random
source: `xid i` for the message sent in step `i` of a run (§4.4.1 "The
client generates and records a random transaction identifier"), and
`jitter i k` for the delay before retransmission `k` of that message
(§4.1 "randomized"). -/
structure RandomSource where
  xid : Nat → UInt32
  jitter : Nat → Nat → UInt32

/-- A retransmission strategy: the delay in milliseconds before retransmission
`k` (0-based), given the random word drawn for it. -/
abbrev Backoff := Nat → UInt32 → Nat

/-- The sum of a stage's millisecond delays over all possible words. Dividing by
2^32 gives its expected delay for the uniform source of §4.1. This is a
mathematical finite sum, not a sampling approximation. -/
def backoffMass (pol : Backoff) (k : Nat) : Nat :=
  (List.range (2 ^ 32)).foldl (fun total w => total + pol k (UInt32.ofNat w)) 0

/-- §4.1 randomized exponential backoff, interpreted through expected
delays: their finite sums follow a fixed ratio greater than one, optionally
capped, within one second of rounding. The sums strictly increase whenever
the target increases, so a constant randomized delay cannot pass. Each
stage varies with its draw. There is no bound on an individual draw's
jitter amplitude and no mandated distribution, growth factor or cap.
This states the precise exponential interpretation used by the model;
the RFC gives an example, not a quantitative definition of the term. -/
def BackoffMust (pol : Backoff) : Prop :=
  ∃ (cap : Option Nat), ∃ base num den,
    let target := fun k =>
      let grown := base * num ^ k / den ^ k
      min grown (cap.getD grown)
    0 < base ∧ (∀ c, cap = some c → base < c) ∧ 0 < den ∧ den < num ∧
    (∀ k, backoffMass pol k ≤ target k + 1000 * 2 ^ 32 ∧
      target k ≤ backoffMass pol k + 1000 * 2 ^ 32) ∧
    (∀ k, target k < target (k + 1) → backoffMass pol k < backoffMass pol (k + 1)) ∧
    ∀ k, ∃ w w', pol k w ≠ pol k w'

/-- §4.1: 'xid's chosen "to minimize the chance of using an 'xid' identical
to one used by another client": a picked 'xid' is `xidOf` of a uniform
random word, and a one-to-one `xidOf` keeps it uniform over all 2^32
values. -/
def XidMapMust (xidOf : UInt32 → UInt32) : Prop :=
  ∀ a b, xidOf a = xidOf b → a = b

/-- The randomness MUSTs on a client's strategy. -/
def ClientRandomMust (pol : Backoff) (xidOf : UInt32 → UInt32) : Prop :=
  BackoffMust pol ∧ XidMapMust xidOf

/-- One step of a client's run: state, event, next state, and the datagrams
sent. -/
structure ClientRunStep where
  s : ClientState
  e : ClientEvent
  s' : ClientState
  out : List (ClientSend × Message × Bytes × Dest)

/-- Retransmission times before the next phase change or other send.
`ClientRetryDeadlineMust` additionally checks intervening observations
and ends an unanswered interval when a response arrives. -/
def retransmitTimes (rest : List ClientRunStep) : List Nat :=
  ((rest.takeWhile fun r =>
      r.e.isRetransmit || (r.s'.phase == r.s.phase && r.out.isEmpty)).filter
    (fun r => r.e.isRetransmit)).map (fun r => r.e.time)

/-- The gaps between consecutive recorded times. -/
def gaps : List Nat → List Nat
  | a :: b :: rest => (b - a) :: gaps (b :: rest)
  | _ => []

/-- A start or restart of the client (INIT, INIT-REBOOT, §4.4.3). -/
def ClientEvent.isStart : ClientEvent → Bool
  | .boot .. | .startInform .. => true
  | _ => false

/-- Messages whose 'xid' the client picks: all but the first DHCPREQUEST
in SELECTING, which carries the DHCPOFFER's (§4.4.1, Table 5 "'xid' from
server"). A retransmission may pick another identifier (§4.1). -/
def ClientSend.picksXid : ClientSend → Bool
  | .requestSelecting _ _ _ retry => retry
  | _ => true

/-- §3.1, §3.2 and §4.4.3: phases that can have an outstanding
initialization request. Whether one is still unanswered is determined by
`clientRetryContext`; retaining older offers does not answer a new send.
RENEWING and REBINDING use the separate §4.4.5 timer rules. -/
def ClientState.retryWaiting (s : ClientState) : Bool :=
  s.phase == .selecting || s.phase == .requesting ||
    s.phase == .rebooting || s.phase == .informing

/-- The outstanding unanswered exchange (§4.1): its initial send's run
index, the number of retries already sent, and its last send time.
Unrelated receives preserve this context; a response or a new exchange
ends it. Sending another DISCOVER after collecting unacceptable offers
starts a fresh unanswered interval. -/
def clientRetryContext (pre : List ClientRunStep) : Option (Nat × Nat × Nat) :=
  pre.zipIdx.foldl (fun ctx entry =>
    let r := entry.1
    if !r.s'.retryWaiting then none
    else if r.out.isEmpty then
      if r.s.phase == .selecting && r.s.offers.length < r.s'.offers.length then none else ctx
    else if r.e.isRetransmit then
      match ctx with
      | some (start, count, _) => some (start, count + 1, r.e.time)
      | none => some (entry.2, 0, r.e.time)
    else some (entry.2, 0, r.e.time)) none

/-- §4.1 and §3.1/§3.2 timeout behavior: unrelated incoming packets cannot
postpone the next randomized retransmission deadline. At the deadline the
client retries, obtains a response, restarts externally, or leaves the
waiting state. Ordinary give-up is a timeout decision, not an immediate
escape from the retransmission algorithm. No fixed retry count is imposed. -/
def ClientRetryDeadlineMust (src : RandomSource) (pol : Backoff)
    (pre : List ClientRunStep) (r : ClientRunStep) : Prop :=
  match clientRetryContext pre with
  | none => True
  | some (start, count, sentAt) =>
    let deadline := sentAt + pol count (src.jitter start count)
    r.s.retryWaiting = true →
      r.e.time ≤ deadline ∧
      (r.e.isRetransmit = true → deadline ≤ r.e.time) ∧
      (r.e = .giveUp r.e.time → deadline ≤ r.e.time) ∧
      (deadline ≤ r.e.time → r.e.isRetransmit = true ∨ r.e.isStart = true ∨
        r.s'.retryWaiting = false ∨ r.s'.phase ≠ r.s.phase ∨
        (r.s.phase = .selecting ∧ r.s.offers.length < r.s'.offers.length))

/-- §4.4.5 deadlines in a run: the next event may precede the pending
deadline, or occur at it; a deadline already past when the state was
entered is handled at that same time. Later observations therefore cannot
skip a pending renewal, rebinding or expiry deadline. -/
def ClientDeadlineMust (previousTime : Nat) (r : ClientRunStep) : Prop :=
  ∀ l, r.s.lease = some l →
    (∀ t, r.s.phase = .bound → l.t1 = some t → r.e.time ≤ max previousTime t) ∧
    (∀ t, r.s.phase = .renewing → l.t2 = some t → r.e.time ≤ max previousTime t) ∧
    (∀ t, r.s.usesAddress = true → l.expiry = some t → r.e.time ≤ max previousTime t)

/-- The last 'xid' the client picked since it last started, after the
steps `pre`. -/
def lastXid (pre : List ClientRunStep) : Option UInt32 :=
  pre.foldl
    (fun acc r =>
      (r.out.filter (fun x => x.1.picksXid)).foldl (fun _ x => some x.2.1.xid)
        (if r.e.isStart then none else acc))
    none

/-- §4.1 and §4.4.1 to §4.4.3 on the 'xid' of each message the client
picks one for, in a step with random word `w` and last picked 'xid'
`last`: a random 'xid' (`xidOf w`); or, after the first since the client
started, the next sequential one ("a different, random initial 'xid' each
time the client is rebooted, and subsequently use sequential 'xid's");
or, on a retransmission, the outstanding 'xid' ("A client may choose to
reuse the same 'xid' or select a new 'xid' for each retransmitted
message"). -/
def XidMust (xidOf : UInt32 → UInt32) (w : UInt32) (last : Option UInt32)
    (r : ClientRunStep) : Prop :=
  ∀ x ∈ r.out, x.1.picksXid = true →
    x.2.1.xid = xidOf w ∨
    (r.e.isStart = false ∧ ∃ p, last = some p ∧ x.2.1.xid = p + 1) ∨
    (r.e.isRetransmit = true ∧ x.2.1.xid = r.s.xid)

/-- A client run on random source `src`, with retransmission strategy `pol`
and 'xid' map `xidOf`, is correct (RFC 2131 Figure 5, §4.1, §4.4.5): each
step starts where the one before ended, each step is correct
(`ClientStepOk`), the messages sent over the run obey the rules across
messages (`ClientSessionMust`), event times do not go back, each picked
'xid' obeys `XidMust`, and the retransmissions of each message come at
the delays `pol` gives for the words drawn for them. Intervening unrelated
receives cannot skip the next retry deadline. A DHCPREQUEST in RENEWING or REBINDING is
excepted from the backoff: §4.4.5 gives those retransmissions their own
schedule ("wait one-half of the remaining time until T2 ... down to a
minimum of 60 seconds", `RenewWaitShould`). -/
def ClientRunOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (src : RandomSource) (pol : Backoff) (xidOf : UInt32 → UInt32)
    (run : List ClientRunStep) : Prop :=
  (∀ r, run.head? = some r → r.e.isStart = true ∧ r.s.lease = none ∧
    (r.s.phase = .init ∨ r.s.phase = .initReboot)) ∧
  (∀ i (h : i + 1 < run.length), run[i].s' = run[i + 1].s ∧
    ClientDeadlineMust run[i].e.time run[i + 1]) ∧
  (∀ r ∈ run, ClientStepOk htype hw known r.s r.e r.s' r.out) ∧
  ClientSessionMust (run.flatMap fun r => r.out.map fun x => x.2.1) ∧
  (∀ i (h : i + 1 < run.length), run[i].e.time ≤ run[i + 1].e.time) ∧
  (∀ i (h : i < run.length), XidMust xidOf (src.xid i) (lastXid (run.take i)) run[i]) ∧
  (∀ i (h : i < run.length), ClientRetryDeadlineMust src pol (run.take i) run[i])

/-- Trace correctness for a client with a retransmission strategy and
'xid' map (§4.1): each run produced on a source obeys that source and the
protocol rules. The source represents external random draws; uniformity,
independence and progress of an implementation are not established by a
predicate on its finite traces alone. -/
def ClientRunsOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (runs : RandomSource → List ClientRunStep → Prop) : Prop :=
  ∃ pol xidOf, ClientRandomMust pol xidOf ∧
    ∀ src run, runs src run → ClientRunOk htype hw known src pol xidOf run

/-- A finite protocol prefix with the actual configured initial state,
fixed independently of the random source (§4.4.1 to §4.4.3). -/
def ClientPrefixOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (initial : ClientState) (src : RandomSource) (pol : Backoff)
    (xidOf : UInt32 → UInt32) (run : List ClientRunStep) : Prop :=
  (∀ r, run.head? = some r → r.s = initial) ∧
  ClientRunOk htype hw known src pol xidOf run

/-- A total event-driven client implementation (§4.4): on every valid
history and every enabled event, it returns a valid next step. The initial
configuration is fixed for all random sources. Unlike a predicate selecting
arbitrary traces, this function cannot suppress an enabled invocation or
omit a random source. The event source supplies receives and timer events;
`ClientDeadlineMust` bounds when the next observation can occur. This is
total event response, not a claim about fairness of an infinite scheduler. -/
def ClientImplOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (initial : ClientState)
    (step : RandomSource → List ClientRunStep → ClientEvent → ClientRunStep) : Prop :=
  initial.lease = none ∧ (initial.phase = .init ∨ initial.phase = .initReboot) ∧
  ∃ pol xidOf, ClientRandomMust pol xidOf ∧
    (∀ src, ∃ r, ClientPrefixOk htype hw known initial src pol xidOf [r]) ∧
    ∀ src pre e, ClientPrefixOk htype hw known initial src pol xidOf pre →
      (∃ r, r.e = e ∧ ClientPrefixOk htype hw known initial src pol xidOf (pre ++ [r])) →
      let r := step src pre e
      r.e = e ∧ r.s = ((pre.getLast?).map (·.s')).getD initial ∧
        ClientPrefixOk htype hw known initial src pol xidOf (pre ++ [r])

/-- §3.1 step 5: after sending a DHCPDECLINE, "The client SHOULD wait a
minimum of ten seconds before restarting the configuration process". -/
def DeclineRestartShould (declineAt restartAt : Nat) : Prop :=
  declineAt + 10000 ≤ restartAt

/-- §4.4.1: "The client SHOULD wait a random time between one and ten
seconds to desynchronize the use of DHCP at startup": the first
DHCPDISCOVER goes out between 1 and 10 seconds after the start. -/
def StartDelayShould (startAt firstDiscoverAt : Nat) : Prop :=
  startAt + 1000 ≤ firstDiscoverAt ∧ firstDiscoverAt ≤ startAt + 10000

/-- §4.4.3: "If the client does not receive a DHCPACK within a reasonable
period of time (60 seconds or 4 tries if using timeout suggested in
section 4.1), then it ... SHOULD begin network processing using suitable
defaults": once this holds for the DHCPINFORM first sent at `sentAt` and
sent `tries` times, the client SHOULD take `ClientStep.informGiveUp`. -/
def InformGiveUpDue (sentAt now tries : Nat) : Prop :=
  sentAt + 60000 ≤ now ∨ 4 ≤ tries

/-- §3.1 step 5: "The client SHOULD perform a final check on the
parameters (e.g., ARP for allocated network address)"; §4.4.1: "The client
SHOULD perform a check on the suggested address to ensure that the address
is not already in use." `checked a`: the client has probed `a` since the
DHCPACK arrived. A client that takes a lease from REQUESTING or REBOOTING
has checked its address (the `inUse` input of `ClientEvent.recv` is that
check's result; `ClientArpProbeMust` says how an ARP probe is filled in). -/
def ClientCheckShould (checked : IPv4 → Prop) (s : ClientState) (e : ClientEvent)
    (s' : ClientState) : Prop :=
  ∀ m u now l, e = .recv m u now → (s.phase = .requesting ∨ s.phase = .rebooting) →
    s'.phase = .bound → s'.lease = some l → checked l.addr

/-- §4.4.1: "The client SHOULD broadcast an ARP reply to announce the
client's new IP address and clear any outdated ARP cache entries in hosts
on the client's subnet." `announced a`: the step broadcasts that ARP reply
for `a`. -/
def ClientAnnounceShould (announced : IPv4 → Prop) (s : ClientState) (e : ClientEvent)
    (s' : ClientState) : Prop :=
  ∀ m u now l, e = .recv m u now → (s.phase = .requesting ∨ s.phase = .rebooting) →
    s'.phase = .bound → s'.lease = some l → announced l.addr

/-- §3.1 step 2: "When allocating a new address, servers SHOULD check that
the offered network address is not already in use; e.g., the server may
probe the offered address with an ICMP Echo Request. Servers SHOULD be
implemented so that network administrators MAY choose to disable probes of
newly allocated addresses." `probesEnabled` is the administrator's choice
and `probedFree a` says the server's probe of `a` found it not in use. A
new address is one that is not the client's current address. -/
def OfferProbeShould (cfg : ServerConfig) (db : ServerDb) (now : Nat) (rxIface : IPv4)
    (probesEnabled : Bool) (probedFree : IPv4 → Prop)
    (req : Message) (reply : Option (ServerSend × Message)) : Prop :=
  ∀ m, reply = some (.offer req, m) → probesEnabled = true →
    (∀ b, db.active now (cfg.key req rxIface) = some b → b.addr ≠ m.yiaddr) →
    probedFree m.yiaddr

/-- §3.1 step 4, on the DHCPREQUEST that selects the server: "The server
SHOULD NOT check the offered network address at this point." §3.2 step 2,
on the DHCPREQUEST from INIT-REBOOT: "Servers SHOULD NOT check that the
client's network address is already in use; the client may respond to ICMP
Echo Request messages at this point." `probed a`: the server probes `a`
while handling `req`. -/
def RequestProbeShould (probed : IPv4 → Prop) (req : Message) : Prop :=
  req.msgType = some .request → ∀ a, req.requestAddr = some a → ¬ probed a

/-- §4.3.3, on a DHCPDECLINE: the server "SHOULD notify the local system
administrator of a possible configuration problem". `notified a`: the
server reports the declined address `a` to the administrator. -/
def DeclineNoticeShould (notified : IPv4 → Prop) (req : Message) : Prop :=
  req.op = .bootRequest → req.msgType = some .decline →
    ∀ a, req.requestedIp = some a → notified a

namespace Examples

-- RFC 2131 section 4.1: the Ethernet example's jitter intervals and cap.
example : BackoffShould 0 3000 ∧ BackoffShould 0 4000 ∧ BackoffShould 0 5000 := by
  unfold BackoffShould; decide
example : BackoffShould 1 7000 ∧ BackoffShould 1 8000 ∧ BackoffShould 1 9000 := by
  unfold BackoffShould; decide
example : BackoffShould 4 64000 ∧ BackoffShould 5 64000 := by
  unfold BackoffShould; decide
example : ¬ BackoffShould 0 2000 ∧ ¬ BackoffShould 1 10000 := by
  unfold BackoffShould; decide

private def initial : ClientState := {
  phase := .init
  xid := 0
  sentAt := 0
  processStartedAt := 0
  discoverSecs := 0
  discoverDst := limitedBroadcast
  offers := []
  chosen := none
  lease := none
  remembered := none
  informAddr := none
  unicastLeft := 0
  lastDst := limitedBroadcast
  broadcastTried := false
  clientId := none
  htype := 1
  hw := [2, 0, 0, 0, 0, 1]
  noReuse := [] }

private def started : ClientState :=
  { initial with phase := .selecting, xid := 0x12345678, broadcastTried := true }

private def broadcastDest : Dest :=
  ⟨some 0, limitedBroadcast, 67, true, none, 20⟩

private def discoveryRun : List ClientRunStep := [{
  s := initial
  e := .boot none 0
  s' := started
  out := [(.discover limitedBroadcast, discoverMessage, discover, broadcastDest)] }]

set_option maxRecDepth 4096 in
private theorem discoverConforms : Conforms discover discoverMessage := by
  refine ⟨⟨discoverMessage, [(53, [1])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

private theorem discoveryStep : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none
    initial (.boot none 0) started
    [(.discover limitedBroadcast, discoverMessage, discover, broadcastDest)] := by
  refine ⟨ClientStep.discover initial 0 limitedBroadcast 0 discoverMessage, ⟨rfl, rfl⟩,
    ?_, ?_, ?_⟩
  · simp [ClientExpiryMust, ClientState.usesAddress, initial]
  · simp [ClientTimersMust, initial]
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    refine ⟨?_, discoverConforms, ?_, ?_, rfl, ?_, Or.inl rfl⟩
    · unfold ClientSendMust
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, trivial⟩
      · decide +kernel
      · intro c
        unfold clientOptionRule Req.mustHold
        split <;> decide +revert +kernel
    · simp [ClientDestOk, broadcastDest, serverPort]
    · unfold DatagramSizeOk
      decide +kernel
    · intro; rfl

example : ClientRunOk 1 [2, 0, 0, 0, 0, 1] none
    ⟨fun _ => 0x12345678, fun _ _ => 0⟩ (fun _ _ => 4000) id discoveryRun := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [discoveryRun, initial, ClientEvent.isStart]
  · simp [discoveryRun]
  · simpa only [discoveryRun, List.mem_singleton, forall_eq] using discoveryStep
  · intro i j hij hi hj
    have : i = 0 := by simpa [discoveryRun] using hi
    have : j = 0 := by simpa [discoveryRun] using hj
    omega
  · simp [discoveryRun]
  · intro i hi
    have : i = 0 := by simpa [discoveryRun] using hi
    subst i
    simp [XidMust, discoveryRun, discoverMessage, initial]
  · intro i hi
    have : i = 0 := by simpa [discoveryRun] using hi
    subst i
    trivial

-- The same named run with its initial state incorrectly marked BOUND
-- violates the run contract before it can authorize any address use.
private def badDiscoveryRun : List ClientRunStep :=
  discoveryRun.map (fun step => { step with s := { initial with phase := .bound } })

example : ¬ ClientRunOk 1 [2, 0, 0, 0, 0, 1] none
    ⟨fun _ => 0x12345678, fun _ _ => 0⟩ (fun _ _ => 4000) id badDiscoveryRun := by
  intro h
  simpa [badDiscoveryRun, discoveryRun, initial] using h.1

end Examples

end Dhcp
