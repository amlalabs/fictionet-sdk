import DhcpClientTimer
import DhcpEngineSpec.Capacity
import DhcpEngineSpec.ServerProgress
import DhcpEngineSpec.ServerExpiries

/-! # The translated DHCP server as the spec's server state

What a state of the Aeneas translation of `engines/dhcp/src/server.rs`
(`fictionet_engine_dhcp.server.Server`) stands for in `DhcpEngineSpec`:
its configuration as a `ServerConfig` (`Corresponds`), and its state, with
the output queue's contents, as a `ServerState` (`view`).

Every view is a projection: numbers as numbers, octet vectors as octet
lists, enumerations as the spec's booleans and phases, and a stored
request through `msg`, the spec's reading of its payload (the client's
`msgOf`). A reply is the spec `Message` with the fields a reply never
carries left at their defaults. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpClient (w8 w16 w32 octs dur parameter has HostCorresponds limit)

namespace DhcpServer

/-! ## Values -/

def key : server.ClientKey → DhcpEngineSpec.ClientKey
  | .ClientId id => .clientId (octs id)
  | .Hw h a => .hw (w8 h) (octs a)

def active : server.Activity → Bool
  | .Active => true
  | .Inactive => false

def binding (b : server.Binding) : DhcpEngineSpec.Binding where
  key := key b.key
  address := w32 b.address
  pool := b.pool.val
  committedAt := b.committed_at.val
  expires := b.expires.map (·.val)
  renewalTime := b.renewal_time.map dur
  rebindingTime := b.rebinding_time.map dur
  active := active b.activity
  parameters := b.parameters.val.map parameter

def replyType : server.ReplyType → Dhcp.MessageType
  | .Offer => .offer
  | .Ack => .ack
  | .Nak => .nak

/-- A reply: its own fields; the request-only fields (a requested
address, a request list, a maximum size, a vendor class) and 'secs' are
absent, and the server identifier is always present (RFC 2131 Table 3). -/
def reply (m : server.Reply) : DhcpEngineSpec.Message where
  msgType := replyType m.kind
  htype := w8 m.htype
  hwAddr := octs m.hw_addr
  xid := w32 m.xid
  broadcast := m.broadcast
  ciaddr := w32 m.ciaddr
  yiaddr := w32 m.yiaddr
  siaddr := w32 m.siaddr
  giaddr := w32 m.giaddr
  serverId := some (w32 m.server_id)
  leaseTime := m.lease_time.map dur
  renewalTime := m.renewal_time.map dur
  rebindingTime := m.rebinding_time.map dur
  clientId := m.client_id.map octs
  parameters := m.parameters.val.map parameter
  serverName := octs m.server_name
  bootFile := octs m.boot_file
  diagnostic := m.diagnostic.map octs

/-- A destination: a server reply always names its own address as the
source (`serverDestination` uses the reply's server identifier). -/
def dest (d : server.Dest) : DhcpEngineSpec.Dest where
  srcIp := some (w32 d.src_ip)
  dstIp := w32 d.dst_ip
  dstPort := d.dst_port.val
  linkBroadcast := d.link_broadcast
  linkDst := d.link_dst.map octs

def output : server.ServerOutput → DhcpEngineSpec.ServerOutput
  | .Send s => .send ⟨reply s.reply, dest s.dest⟩
  | .Persist bs u => .persist (bs.val.map binding) (u.val.map w32)
  | .CheckAddress a => .checkAddress (w32 a)
  | .Conflict a => .conflict (w32 a)
  | .NoAddress k => .noAddress (key k)
  | .Released k a => .released (key k) (w32 a)

def hold : server.Hold → Bool
  | .Reserves => true
  | .Shares => false

def offer (o : server.HeldOffer) : DhcpEngineSpec.Offer where
  key := key o.key
  address := w32 o.address
  pool := o.pool.val
  heldUntil := o.held_until.val
  message := reply o.message
  reserves := hold o.hold

def unicast : server.Unicast → Bool
  | .Possible => true
  | .Impossible => false

def pending {B : Type} (msg : Received B → DhcpEngineSpec.Message)
    (p : server.PendingOffer B) : DhcpEngineSpec.PendingOffer where
  request := msg p.request
  interfaceAddress := w32 p.interface_address
  directUnicastPossible := unicast p.unicast
  pool := p.pool.val
  address := w32 p.address

def storage : server.Storage → DhcpEngineSpec.StoragePhase
  | .Ready => .ready
  | .Queued => .queued
  | .Waiting => .waiting

/-! ## Configuration -/

def pool (p : server.Pool) : DhcpEngineSpec.Pool where
  network := w32 p.network
  mask := w32 p.mask
  addresses := p.addresses.val.map w32
  defaultLease := dur p.default_lease
  maximumLease := dur p.maximum_lease
  renewalTime := p.renewal_time.map dur
  rebindingTime := p.rebinding_time.map dur

def honors : server.LeaseRequests → Bool
  | .Honored => true
  | .Ignored => false

/-- The Rust configuration `cfg` with `OUT` outputs is the spec
configuration `c`, field by field. -/
structure Corresponds (OUT : Usize) (cfg : server.ServerConfig)
    (c : DhcpEngineSpec.ServerConfig) : Prop where
  addresses : c.addresses = cfg.addresses.val.map w32
  pools : c.pools = cfg.pools.val.map pool
  interfacePools : c.interfacePools = cfg.interface_pools.val.map fun e => (w32 e.1, e.2.val)
  relayPools : c.relayPools = cfg.relay_pools.val.map fun e => (w32 e.1, e.2.val)
  reachableIdentifiers :
    c.reachableIdentifiers = cfg.reachable_identifiers.val.map fun e => (e.1.val, e.2.val.map w32)
  registeredClients : c.registeredClients = cfg.registered_clients.map (·.val.map key)
  addressOverrides : c.addressOverrides = cfg.address_overrides.val.map fun e => (key e.1, w32 e.2)
  probesDisabled : c.probesDisabled = cfg.probes_disabled.val.map (·.val)
  renewalAuthority : c.renewalAuthority = cfg.renewal_authority.val.map (·.val)
  offerMilliseconds : c.offerMilliseconds = cfg.offer_milliseconds.val
  holdOffers : c.holdOffers = hold cfg.hold
  honorRequestedLease : c.honorRequestedLease = honors cfg.lease_requests
  clientLeaseDurations :
    c.clientLeaseDurations = cfg.client_lease_durations.val.map fun e => (key e.1, dur e.2)
  explicitDefaults : c.explicitDefaults = cfg.explicit_defaults.val.map parameter
  recognizes : c.recognizesHostParameter = has cfg.recognized
  host : HostCorresponds cfg.host c.hostContext
  clientParameters :
    c.clientParameters = cfg.client_parameters.val.map fun e => (key e.1, e.2.val.map parameter)
  classParameters :
    c.classParameters = cfg.class_parameters.val.map fun e => (octs e.1, e.2.val.map parameter)
  subnetParameters :
    c.subnetParameters = cfg.subnet_parameters.val.map fun e => (e.1.val, e.2.val.map parameter)
  bootServer : c.bootServer = w32 cfg.boot_server
  serverName : c.serverName = octs cfg.server_name
  bootFile : c.bootFile = octs cfg.boot_file
  outputCapacity : c.outputCapacity = OUT.val
  offerCapacity : c.offerCapacity = cfg.offer_capacity.val

/-! ## State -/

section View

variable {B : Type} (msg : Received B → DhcpEngineSpec.Message)

/-- The spec state a translated server stands for, with `xs` the outputs
its queue holds, oldest first. -/
def view {OUT : Usize} (s : server.Server B OUT) (xs : List server.ServerOutput) :
    DhcpEngineSpec.ServerState where
  now := s.now.val
  entropyIndex := s.entropy_index.val
  bindings := s.bindings.val.map binding
  unavailable := s.unavailable.val.map w32
  offers := s.offers.val.map offer
  checks := s.checks.val.map (pending msg)
  outputs := xs.map output
  storage := storage s.storage
  afterStored := (s.after_stored.map output).toList

/-- The translated state `s` stands for the spec state `a` under the spec
configuration `c`: its configuration is `c`, and its queue holds the
outputs `a` lists, and each address check keeps its request's client key
(`PendingOffer.key`, read once when the DISCOVER arrived). Nothing else
is pinned. -/
structure Related {OUT : Usize} (c : DhcpEngineSpec.ServerConfig)
    (s : server.Server B OUT) (a : DhcpEngineSpec.ServerState) : Prop where
  config : Corresponds OUT s.config c
  queue : ∃ xs, QueueProofs.Holds s.outputs xs ∧ a = view msg s xs
  keys : ∀ p ∈ s.checks.val, key p.key = DhcpEngineSpec.clientKey (msg p.request)

end View

/-- The spec state a translated server stands for is unique. -/
theorem related_unique {B : Type} {OUT : Usize} {c : DhcpEngineSpec.ServerConfig}
    {msg : Received B → DhcpEngineSpec.Message} {s : server.Server B OUT}
    {a a' : DhcpEngineSpec.ServerState} (h : Related msg c s a) (h' : Related msg c s a') :
    a = a' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨ys, hq', rfl⟩ := h'.queue
  rw [QueueProofs.holds_unique s.outputs xs ys hq hq']

/-- What every state a server step leaves holds, in spec terms: the clock
and the entropy count within `LIMIT` (the machine domain, decision 1), a
durable write queued only while storage says so
(`ServerProgress.StorageSafe`), the outputs and the reply waiting on a
write within the output capacity (`Capacity.outputSize`), a reply
waiting exactly while a write is outstanding, and every binding's seconds
left within 32 bits (`ExpiriesFit`, the width of a lease time on the
wire, RFC 2132 section 9.2), also in every durable write queued or held
back (`ServerExpiries.PersistsFit`). Every spec step keeps the last two
(`ServerExpiries.transition_fit`). -/
structure Inv (c : DhcpEngineSpec.ServerConfig) (a : DhcpEngineSpec.ServerState) : Prop where
  now : a.now ≤ limit
  entropy : a.entropyIndex ≤ limit
  safe : DhcpEngineSpec.ServerProgress.StorageSafe a
  charge : DhcpEngineSpec.Capacity.outputSize a ≤ c.outputCapacity
  waiting : a.storage = .ready ↔ a.afterStored = []
  remaining : DhcpEngineSpec.Interface.ExpiriesFit a.now a.bindings
  persists : DhcpEngineSpec.ServerExpiries.PersistsFit a

/-- A durable write at the head of the queue of a storage-safe state means
storage is `queued`. -/
theorem queued_of_head {a : DhcpEngineSpec.ServerState}
    (h : DhcpEngineSpec.ServerProgress.StorageSafe a) {bs u rest}
    (hq : a.outputs = .persist bs u :: rest) : a.storage = .queued := by
  rcases h.1 with h0 | ⟨_, hq'⟩
  · simp [hq, DhcpEngineSpec.ServerProgress.isPersist] at h0
  · exact hq'

/-- A Rust duration is 32-bit seconds or infinity. -/
theorem dur_fits (d : Duration) : DhcpEngineSpec.Interface.DurationFits (dur d) := by
  cases d with
  | Seconds n => exact n.hBounds
  | Infinity => trivial

/-- A configuration a Rust configuration stands for has 32-bit lease
durations: the Rust holds them as `u32` seconds. -/
theorem Corresponds.leaseDurationsFit {OUT : Usize} {cfg : server.ServerConfig}
    {c : DhcpEngineSpec.ServerConfig} (h : Corresponds OUT cfg c) :
    DhcpEngineSpec.ServerExpiries.LeaseDurationsFit c := by
  refine ⟨fun p hp => ?_, fun e he => ?_⟩
  · rw [h.pools, List.mem_map] at hp
    obtain ⟨q, _, rfl⟩ := hp
    exact ⟨dur_fits _, dur_fits _⟩
  · rw [h.clientLeaseDurations, List.mem_map] at he
    obtain ⟨q, _, rfl⟩ := he
    exact dur_fits _

end DhcpServer
