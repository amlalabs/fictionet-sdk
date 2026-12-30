import FictionetEngineDhcp
import DhcpRfc
import DhcpBehavior
import StorageLaws
import DhcpEngine.Record.Address

/-! # The DHCP server as the RFC spec sees it

The views the server's top theorem reads the translated server through
(`crates/engines/dhcp/src/server.rs`), each written from the Rust it reads:

* `specCfg`: a translated `server.config.Config` as the spec's
  `Dhcp.ServerConfig`: its pools (`pool`, `subnetOf`, `subnetMask`,
  `reachable`, `authority`), its parameter tables (`explicit`, `perClient`,
  `perClass`, `perSubnet`, the first row of a code in each, and for the
  subnet mask no row gives the pool's own), the Host
  Requirements recognition and context, the default lease, the unicast
  capability and the decline probation.
* `selfOf`: the server's own addresses, each pool's `server_address`.
* `dbOf`: the server's state as the spec's `Dhcp.ServerDb`: the first
  binding row of each scoped client key (a pool's subnet and the client's
  identity, RFC 2131 sections 2.1 and 4.2), the declined rows as the
  addresses marked not available and when, and the held offers.
* `nowOf`: the clock in whole seconds (RFC 2131 section 3.3).
* `msgOf`: the spec's reading of a datagram.
* `replyOf`: the reply a `receive` wrote, with the spec's `ServerSend`
  named by the request and the reply's message types, its octets, its
  reading and its destination.
* `Refusal`: why a `receive` may refuse a datagram (`Outcome::Refused`,
  no step of the trace): a reply buffer under 548 octets, a payload the
  spec does not read as a DHCP message or reads with 'op' against the
  message type, a DHCPINFORM whose client identifier is longer than the
  configuration's `client_id_bytes_max`, or a DHCPDECLINE naming this
  server of an address outside every pool when the declined rows past
  one per pool address are all held by such addresses.

`EngineDhcpAcceptance.lean` restates the top theorem with these written out, so that
its statement names only the translation and the RFC spec. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpServerView

open DhcpAddress (num)

variable {M B O D Pl J : Type}

/-! ## Octets and addresses -/

/-- A translated octet as the spec's. -/
def oct (x : U8) : UInt8 := ⟨x.bv⟩

/-- Translated octets as the spec's `Bytes`. -/
def octs (l : List U8) : Dhcp.Bytes := l.map oct

/-- A translated address as the spec's. -/
def ip (x : U32) : Dhcp.IPv4 := UInt32.ofNat x.val

theorem ip_limited : ip (num DhcpAddress.broadcast) = Dhcp.limitedBroadcast := by
  rw [DhcpAddress.num_addr]
  rfl

/-- The `length` octets of `values` from `start`. -/
def spanOf (values : List U8) (sp : server.config.Span) : Dhcp.Bytes :=
  octs ((values.drop sp.start.val).take sp.length.val)

/-- A translated duration as the spec's. -/
def durOf : Duration → Dhcp.Duration
  | .Seconds n => .seconds n.val
  | .Infinity => .infinity

/-! ## Configuration -/

/-- The first pool whose subnet holds `a` (`config::pool_of`). -/
def poolAt (pools : List server.config.Pool) (a : Dhcp.IPv4) : Option server.config.Pool :=
  pools.find? (fun p => (a &&& ip p.mask) == ip p.network)

/-- `subnetOf`: the subnet number of the pool holding `a`, else `a`. -/
def subnetOf (pools : List server.config.Pool) (a : Dhcp.IPv4) : Dhcp.IPv4 :=
  match poolAt pools a with
  | some p => ip p.network
  | none => a

/-- The subnet number of pool row `i`, none past the table. -/
def networkOf (pools : List server.config.Pool) (i : Usize) : Option Dhcp.IPv4 :=
  (pools[i.val]?).map (fun p => ip p.network)

/-- A client identity of the configuration. -/
def keySpanOf (values : List U8) (k : server.config.KeySpan) : Dhcp.ClientKey :=
  match k.kind with
  | .ClientId => .clientId (spanOf values k.octets)
  | .Hardware => .hw (oct k.htype) (spanOf values k.octets)

/-- Whether `code` is in a translated `Codes` set: bit `code % 64` of word
`code / 64` (`Codes::has`). -/
def codesHas (c : Codes) (code : UInt8) : Bool :=
  ((c.val.getD (code.toNat / 64) 0#u64).val >>> (code.toNat % 64)) % 2 == 1

/-- The Host Requirements context: the host's capabilities and its TCP
keepalive interval, two hours when the configured one is shorter (which
`Server::new` refuses). -/
def ctxOf (h : HostContext) : DhcpHostDefaults.Context where
  ethernet := h.ethernet
  tcpKeepalive := h.tcp_keepalive
  routerDiscovery := h.router_discovery
  multicast := h.multicast
  keepaliveInterval :=
    if hk : 7200 ≤ (UInt32.ofNat h.keepalive_interval_seconds.val).toNat
    then ⟨UInt32.ofNat h.keepalive_interval_seconds.val, hk⟩ else ⟨7200, by decide⟩

/-- The configuration as the spec's `Dhcp.ServerConfig`. -/
def specCfg (c : server.config.Config) : Dhcp.ServerConfig where
  explicit := fun code =>
    (c.explicit.val.find? (fun r => oct r.code == code)).map (fun r => spanOf c.values.val r.value)
  recognizesHostParameter := codesHas c.recognized
  hostContext := ctxOf c.host
  perClient := fun k code =>
    match k with
    | .scoped s key =>
      (c.clients.val.find? (fun r => networkOf c.pools.val r.pool == some s &&
          keySpanOf c.values.val r.key == key && oct r.code == code)).map
        (fun r => spanOf c.values.val r.value)
    | _ => none
  perClass := fun cls code =>
    (c.classes.val.find? (fun r => spanOf c.values.val r.class == cls && oct r.code == code)).map
      (fun r => spanOf c.values.val r.value)
  perSubnet := fun s code =>
    (c.subnets.val.find? (fun r => networkOf c.pools.val r.pool == some s && oct r.code == code)).map
      (fun r => spanOf c.values.val r.value) <|>
    if code == 1 then
      (c.pools.val.find? (fun p => ip p.network == s)).map
        (fun p => DhcpHostDefaults.wordBytes (ip p.mask))
    else none
  pool := fun net a => ∃ p ∈ c.pools.val, ip p.network = net ∧ p.first.val ≤ a.toNat ∧
    a.toNat ≤ p.last.val
  subnetOf := subnetOf c.pools.val
  subnetMask := fun n =>
    match c.pools.val.find? (fun p => ip p.network == n) with
    | some p => ip p.mask
    | none => 0xFFFFFFFF
  reachable := fun net a => ∃ p ∈ c.pools.val, ip p.network = net ∧ ip p.server_address = a
  understandsClass := fun cls => c.classes.val.any (fun r => spanOf c.values.val r.class == cls)
  understandsVendor := fun _ => false
  canUnicast := fun _ hw =>
    match c.unicast with
    | .Possible => hw.length == 6
    | .Impossible => false
  defaultLease := durOf c.default_lease
  authority := fun a => ∃ p, poolAt c.pools.val a = some p ∧ p.authority = .Extends
  declineProbation := c.decline_probation_s.map (·.val)

/-- The server's own addresses (`self`, RFC 2131 section 4.1). -/
def selfOf (c : server.config.Config) (a : Dhcp.IPv4) : Prop :=
  ∃ p ∈ c.pools.val, ip p.server_address = a

/-! ## State -/

/-- The slice an arena shows, through its `AsRef` view. -/
def viewOf {X T : Type} (r : core.convert.AsRef X (Slice T)) (x : X) : List T :=
  match (core.convert.AsRef.as_ref r x).match with
  | .ok s => s.val
  | _ => []

/-- A translated client identity as the spec's (`Message.key`). -/
def keyOf (k : server.Key) : Dhcp.ClientKey :=
  match k.kind with
  | .ClientId => .clientId (octs (k.octets.val.take k.length.val))
  | .Hardware => .hw (oct k.htype) (octs (k.octets.val.take k.length.val))

/-- The scoped key of a client of pool row `pool`. -/
def scopedOf (pools : List server.config.Pool) (pool : Usize) (k : server.Key) : Dhcp.ClientKey :=
  .scoped ((networkOf pools pool).getD 0) (keyOf k)

/-- The parameters a binding records, by code (`Binding.params`). -/
def paramsOf (p : server.Params) (code : UInt8) : Option Dhcp.Bytes :=
  ((p.entries.val.take p.count.val).find? (fun e => oct e.code == code)).map
    (fun e => octs ((p.octets.val.drop e.start.val).take e.length.val))

/-- A binding row as the spec's `Dhcp.Binding`: its address, its expiry in
seconds (`none` infinite), its parameters, and whether it was released.
The server keeps no absolute T1 and T2 (`t1`, `t2`): the timers it gave
are among the parameters (options 58 and 59). -/
def bindingOf (b : server.Binding) : Dhcp.Binding where
  addr := ip (num b.address)
  expiry := b.expires_s.map (·.val)
  t1 := none
  t2 := none
  params := paramsOf b.params
  released := match b.state with
    | .Released => true
    | .Live => false

/-- The server's tables as the spec's `Dhcp.ServerDb`. -/
def dbOf (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) :
    Dhcp.ServerDb where
  binding := fun k =>
    (((viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings).take
        s.bindings_len.val).find? (fun b => scopedOf s.config.pools.val b.pool b.key == k)).map
      bindingOf
  unavailable := fun a =>
    ∃ d ∈ (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).take
        s.declined_len.val, ip (num d.address) = a
  offered := fun a =>
    (((viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).take
        s.offers_len.val).find? (fun o => ip (num o.address) == a)).map
      (fun o => scopedOf s.config.pools.val o.pool o.key)
  declinedAt := fun a =>
    (((viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).take
        s.declined_len.val).find? (fun d => ip (num d.address) == a)).map (fun d => d.at_s.val)

/-- The clock in whole seconds. -/
def nowOf (s : server.Server M B O D Pl J) : Nat := s.now_ms.val / 1000

/-! ## Messages -/

/-- The spec's reading of a datagram (an arbitrary message when it has
none). -/
def msgOf (b : Dhcp.Bytes) : Dhcp.Message :=
  match Dhcp.decode b with
  | .ok rd => rd.msg
  | .error _ => Dhcp.Examples.discoverMessage

/-- The reply a server sends to `req`, by the two messages' types: a
DHCPOFFER to a DHCPDISCOVER, a DHCPACK to a DHCPINFORM, and to a
DHCPREQUEST a DHCPNAK or a DHCPACK. -/
def sendOf (req m : Dhcp.Message) : Dhcp.ServerSend :=
  match req.msgType, m.msgType with
  | some .discover, _ => .offer req
  | some .inform, _ => .ackInform req
  | _, some .nak => .nak req
  | _, _ => .ackRequest req

/-- A translated destination as the spec's (a 20-octet IP header). -/
def destOf (d : server.Dest) : Dhcp.Dest where
  srcIp := some (ip (num d.source))
  dstIp := ip (num d.destination)
  dstPort := d.port.val
  linkBroadcast := match d.link with
    | .Broadcast => true
    | _ => false
  linkDst := match d.link with
    | .Hardware n a => some (octs (a.val.take n.val))
    | _ => none

/-- The reply a `receive` outcome sends, read from the reply buffer `out`. -/
def replyOf (req : Dhcp.Message) (o : server.Outcome) (out : Slice U8) :
    Option (Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest) :=
  let send := fun (n : Usize) (d : server.Dest) =>
    let b := octs (out.val.take n.val)
    some (sendOf req (msgOf b), msgOf b, b, destOf d)
  match o with
  | .Reply n d => send n d
  | .Commit _ n d => send n d
  | _ => none

/-! ## Refusals -/

/-- Pool `p` leases `a`: `first` to `last` (`config::leased`). -/
abbrev leasedBy (p : server.config.Pool) (a : Dhcp.IPv4) : Prop :=
  p.first.val ≤ a.toNat ∧ a.toNat ≤ p.last.val

/-- No pool of `pools` leases `a`. -/
def outside (pools : List server.config.Pool) (a : Dhcp.IPv4) : Bool :=
  !pools.any (fun p => decide (leasedBy p a))

/-- How many addresses the pools lease, pool by pool, at most 2^32
(`config::pool_addresses`). -/
def poolCount (pools : List server.config.Pool) : Nat :=
  min (pools.map (fun p => p.last.val + 1 - p.first.val)).sum (2 ^ 32)

/-- The number of place rows `pools` takes (`places::find`, `places::reset`). -/
def poolSum (pools : List server.config.Pool) : Nat :=
  (pools.map (fun p => if p.first.val ≤ p.last.val then p.last.val + 1 - p.first.val else 0)).sum

/-- Why a method of `receive` may refuse the message `m` in state `s` of a
server on `config`: a DHCPINFORM whose client identifier is longer than
`client_id_bytes_max` (the reply budget counts no longer a one); or a
DHCPDECLINE naming this server of an address no pool leases and not yet
marked, when the declined arena has no more rows than one per pool
address and one per declined address outside the pools (RFC 2131 section
4.3.3: "the client
has discovered through some other means that the suggested network
address is already in use"; this server never suggested it). -/
def MsgRefusal (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (m : Dhcp.Message) : Prop :=
  (m.op = .bootRequest ∧ m.msgType = some .inform ∧
    ∃ id, m.opts 61 = some id ∧ config.client_id_bytes_max.val < id.length) ∨
  (m.op = .bootRequest ∧ m.msgType = some .decline ∧
    (∃ sid, m.serverId = some sid ∧ selfOf config sid) ∧
    ∃ a, m.requestedIp = some a ∧ outside config.pools.val a = true ∧
      ¬ (dbOf inst s).unavailable a ∧
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).length ≤
        poolCount config.pools.val +
          ((viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).take
            s.declined_len.val).countP (fun d => outside config.pools.val (ip (num d.address))))

/-- Why `receive` may refuse `payload` with reply buffer `out` in state `s`
of a server on `config`: the buffer is under 548 octets; the spec reads no
DHCP message in the payload, or reads one whose 'op' is against its type
(RFC 2131 section 3); or a method refuses the message (`MsgRefusal`). -/
def Refusal (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (payload out : Slice U8) : Prop :=
  out.val.length < 548 ∨
  (∃ e, Dhcp.decode (octs payload.val) = .error e) ∨
  (∃ rd, Dhcp.decode (octs payload.val) = .ok rd ∧ Dhcp.Deviation.opMismatch ∈ rd.deviations) ∨
  MsgRefusal inst config s (msgOf (octs payload.val))

/-! ## Runs -/

/-- One call of a server run: `tick` with the milliseconds passed, or
`receive` of a payload on an interface with a reply buffer. -/
inductive Call where
  | tick (ms : U64)
  | recv (payload : Slice U8) (iface : core.net.ip_addr.Ipv4Addr) (out : Slice U8)

/-- What a call returned: `tick`'s answer, or `receive`'s outcome and reply
buffer. -/
inductive Returned where
  | ticked (done : Bool)
  | received (o : server.Outcome) (out : Slice U8)

/-- Call `c` on state `s` returns `a` and state `s'`. -/
def Called (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (c : Call) (a : Returned) (s' : server.Server M B O D Pl J) : Prop :=
  match c, a with
  | .tick ms, .ticked done => server.Server.tick inst s ms = ok (done, s')
  | .recv payload iface out, .received o out' =>
    server.Server.receive inst s payload iface out = ok (o, s', out')
  | _, _ => False

/-- The spec step a call makes, none for a call that changed nothing (a
refused tick or datagram). -/
def stepOf (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (c : Call) (a : Returned) (s' : server.Server M B O D Pl J) : Option Dhcp.ServerRunStep :=
  match c, a with
  | .tick _, .ticked true => some ⟨nowOf s', dbOf inst s, .tick, dbOf inst s'⟩
  | .recv payload iface _, .received o out' =>
    match o with
    | .Refused => none
    | _ =>
      let req := msgOf (octs payload.val)
      some ⟨nowOf s, dbOf inst s, .recv (ip (num iface)) req (replyOf req o out'), dbOf inst s'⟩
  | _, _ => none

/-- The spec trace of the first `n` calls of a run. -/
def traceOf (inst : server.Memory M B O D Pl J) (st : Nat → server.Server M B O D Pl J)
    (call : Nat → Call) (ans : Nat → Returned) (n : Nat) : List Dhcp.ServerRunStep :=
  (List.range n).filterMap (fun i => stepOf inst (st i) (call i) (ans i) (st (i + 1)))

/-- The top theorem's statement: every run of the translated server from
its constructor, every configuration, makes a trace `Dhcp.ServerRunOk`
allows, and refuses a datagram only for a `Refusal`. -/
def MeetsRfc (inst : server.Memory M B O D Pl J) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      inst.coreconvertAsMutSelf_BindingsSliceBindingInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
      inst.coreconvertAsMutSelf_OffersSliceOfferInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_JoinedSliceU8Inst
      inst.coreconvertAsMutSelf_JoinedSliceU8Inst →
  ∀ (config : server.config.Config) (arenas : server.Arenas M B O D Pl J) (now : U64)
    (restored : server.Restored) (s0 : server.Server M B O D Pl J),
    server.Server.new inst config arenas now restored = ok (some s0) →
    ∀ (n : Nat) (st : Nat → server.Server M B O D Pl J) (call : Nat → Call) (ans : Nat → Returned),
      st 0 = s0 → (∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) →
      Dhcp.ServerRunOk (selfOf config) (specCfg config) (traceOf inst st call ans n) ∧
      ∀ i < n, ∀ payload iface out out', call i = .recv payload iface out →
        ans i = .received .Refused out' → Refusal inst config (st i) payload out

/-- Panic freedom: from every state a run of the translated server from its
constructor reaches, on every configuration and every lawful memory, every
`tick` and every `receive` returns (`ok`; the translation's `fail` is a Rust
panic). -/
def NeverPanics (inst : server.Memory M B O D Pl J) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      inst.coreconvertAsMutSelf_BindingsSliceBindingInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
      inst.coreconvertAsMutSelf_OffersSliceOfferInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_JoinedSliceU8Inst
      inst.coreconvertAsMutSelf_JoinedSliceU8Inst →
  ∀ (config : server.config.Config) (arenas : server.Arenas M B O D Pl J) (now : U64)
    (restored : server.Restored) (s0 : server.Server M B O D Pl J),
    server.Server.new inst config arenas now restored = ok (some s0) →
    ∀ (n : Nat) (st : Nat → server.Server M B O D Pl J) (call : Nat → Call) (ans : Nat → Returned),
      st 0 = s0 → (∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) →
      (∀ ms, ∃ r, server.Server.tick inst (st n) ms = ok r) ∧
      (∀ payload iface out, ∃ r, server.Server.receive inst (st n) payload iface out = ok r)

end DhcpServerView
