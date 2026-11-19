import FictionetEngineDhcp
import DhcpEngineSpec
import DhcpEngineSpec.ClientCapacity
import Queue
import DhcpRead

/-! # The translated DHCP client as the spec's client state

What a state of the Aeneas translation of `engines/dhcp/src/lib.rs`
(`fictionet_engine_dhcp.Client`) stands for in `DhcpEngineSpec`: its
configuration as a `ClientConfig` (`Corresponds`), and its state, with the
output queue's contents, as a `ClientState` (`view`).

Every view is a projection: numbers as numbers, octet vectors as octet
lists, and a received message through `msg`, the spec's reading of its
payload (`msgOf` in `DhcpClientExamples`). A configuration's parameters are the
source message's configuration parameters (vendor information only when
the Rust found the vendor recognized), then the
fallback parameters whose codes the Rust found covered, then the broadcast
address the Rust derived: the decisions are the Rust's, made by the
translated `configure`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

/-! ## Numbers, octets and enumerations -/

def w8 (x : U8) : UInt8 := DhcpRead.ofW x
def w16 (x : U16) : UInt16 := UInt16.ofNat x.val
def w32 (x : U32) : UInt32 := UInt32.ofNat x.val
def octs (v : alloc.vec.Vec U8) : List UInt8 := v.val.map w8

def dur : fictionet_engine_dhcp.Duration → Dhcp.Duration
  | .Seconds n => .seconds n.val
  | .Infinity => .infinity

def policy : XidPolicy → DhcpEngineSpec.XidPolicy
  | .Random => .random
  | .Sequential => .sequential
  | .Reuse => .reuse

def phase : fictionet_engine_dhcp.Phase → DhcpEngineSpec.Phase
  | .Init => .init
  | .InitReboot => .initReboot
  | .Selecting => .selecting
  | .Requesting => .requesting
  | .Bound => .bound
  | .Renewing => .renewing
  | .Rebinding => .rebinding
  | .Rebooting => .rebooting
  | .Informing => .informing
  | .Informed => .informed
  | .Stopped => .stopped

/-- RFC 2132 section 8.7: 1, 2, 4 and 8. Other octets have no node type;
the client never reads this value. -/
def nodeType (n : U8) : Dhcp.NodeType :=
  if n.val = 2 then .p else if n.val = 4 then .m else if n.val = 8 then .h else .b

def value : fictionet_engine_dhcp.Value → DhcpEngineSpec.Value
  | .Addr a => .addr (w32 a)
  | .Addrs l => .addrs (l.val.map w32)
  | .AddrPairs l => .addrPairs (l.val.map fun p => (w32 p.1, w32 p.2))
  | .I32 n => .i32 n.val
  | .U32 n => .u32 (w32 n)
  | .U16 n => .u16 (w16 n)
  | .U8 n => .u8 (w8 n)
  | .Flag b => .flag b
  | .Text s => .text (octs s)
  | .Opaque s => .opaque (octs s)
  | .U16s l => .u16s (l.val.map w16)
  | .NodeType n => .nodeType (nodeType n)

def parameter (p : fictionet_engine_dhcp.Parameter) : DhcpEngineSpec.Parameter :=
  ⟨w8 p.code, value p.value⟩

/-- Whether a code set has `code`: bit `code mod 64` of word `code / 64`. -/
def has (codes : Codes) (code : UInt8) : Bool :=
  (codes.val.getD (code.toNat / 64) 0#u64).val.testBit (code.toNat % 64)

/-! ## Configuration -/

/-- The parameter request list an INFORM carries before any DISCOVER
(RFC 2131 section 4.4.3). -/
def withoutLeaseCodes (l : List UInt8) : List UInt8 :=
  l.filter fun p => p != 51 && p != 58 && p != 59

/-- The Rust host capabilities are the spec's host context. -/
structure HostCorresponds (h : HostContext) (ctx : DhcpHostDefaults.Context) : Prop where
  ethernet : ctx.ethernet = h.ethernet
  tcpKeepalive : ctx.tcpKeepalive = h.tcp_keepalive
  routerDiscovery : ctx.routerDiscovery = h.router_discovery
  multicast : ctx.multicast = h.multicast
  keepalive : ctx.keepaliveInterval.val = w32 h.keepalive_interval_seconds

/-- The Rust configuration `cfg`, as a client keeps it, is the spec
configuration `c`, with `OFFERS` offers and `OUT` outputs, in every field
but the fallback parameters (the client keeps those apart, `FixedParts`).
Retransmission is the recommended backoff. -/
structure Corresponds (OFFERS OUT : Usize) (cfg : ClientConfig)
    (c : DhcpEngineSpec.ClientConfig) : Prop where
  htype : c.htype = w8 cfg.htype
  hwAddr : c.hwAddr = octs cfg.hw_addr
  clientId : c.clientId = cfg.client_id.map octs
  prl : c.prl = cfg.prl.map octs
  vendorClass : c.vendorClass = cfg.vendor_class.map octs
  requestedIp : c.requestedIp = cfg.requested_ip.map w32
  requestedLease : c.requestedLease = cfg.requested_lease.map dur
  knownServer : c.knownServer = cfg.known_server.map w32
  maximumSize : c.maximumSize = w16 cfg.maximum_size
  unicast : c.canReceiveUnconfiguredUnicast = cfg.can_receive_unconfigured_unicast
  recognizedVendors : c.recognizedVendors = cfg.recognized_vendors.val.map octs
  acceptableServers : c.acceptableServers = cfg.acceptable_servers.map (·.val.map w32)
  requiredOfferParameters : c.requiredOfferParameters = cfg.required_offer_parameters.val.map w8
  minimumOfferLease : c.minimumOfferLease = dur cfg.minimum_offer_lease
  collectMilliseconds : c.collectMilliseconds = cfg.collect_milliseconds.val
  requestAttempts : c.requestAttempts = cfg.request_attempts.val
  rebootFallback : c.rebootFallback = cfg.reboot_fallback
  transactionIdentifiers : c.transactionIdentifiers = policy cfg.transaction_identifiers
  retransmissionIdentifiers : c.retransmissionIdentifiers = policy cfg.retransmission_identifiers
  initialRetry : c.initialRetryMilliseconds = 4000
  retry : c.retry = DhcpEngineSpec.recommendedBackoff
  offerCapacity : c.offerCapacity = OFFERS.val
  outputCapacity : c.outputCapacity = OUT.val

/-- The configuration handed to `Client::new` is `c`: `Corresponds`, the
explicit defaults are `c.defaults`, and the host capabilities are
`c.hostContext`. -/
structure Configures (OFFERS OUT : Usize) (cfg : ClientConfig)
    (c : DhcpEngineSpec.ClientConfig) : Prop extends Corresponds OFFERS OUT cfg c where
  defaults : c.defaults = cfg.defaults.val.map parameter
  host : HostCorresponds cfg.host c.hostContext

/-! ## State -/

section View

variable {B : Type} (msg : Received B → DhcpEngineSpec.Message)

/-- The parameters of a source message a configuration keeps: those with a
configuration code, and vendor-specific information (option 43) only
when the vendor class in effect is recognized (RFC 2132 section 8.4). -/
def kept (vendor : Bool) (p : DhcpEngineSpec.Parameter) : Bool :=
  DhcpEngineSpec.configurationCode p.code && (p.code != 43 || vendor)

/-- A configuration: the kept parameters of its source message, the
uncovered fallback parameters, and the derived broadcast address. -/
def configuration (fallback : List DhcpEngineSpec.Parameter) (c : Configuration B) :
    DhcpEngineSpec.Configuration :=
  match c.source with
  | some m =>
    { address := w32 c.address
      parameters := ((msg m).parameters.filter (kept c.vendor)) ++
        (fallback.filter fun p => !has c.covered p.code) ++
        (c.broadcast.map fun b => (⟨28, .addr (w32 b)⟩ : DhcpEngineSpec.Parameter)).toList
      bootServer := (msg m).siaddr
      serverName := (msg m).serverName
      bootFile := (msg m).bootFile }
  | none =>
    { address := w32 c.address
      parameters := (fallback.filter fun p => !has c.covered p.code) ++
        (c.broadcast.map fun b => (⟨28, .addr (w32 b)⟩ : DhcpEngineSpec.Parameter)).toList
      bootServer := 0
      serverName := []
      bootFile := [] }

def lease (fallback : List DhcpEngineSpec.Parameter) (l : Lease B) : DhcpEngineSpec.Lease where
  configuration := configuration msg fallback l.configuration
  server := w32 l.server
  origin := l.origin.val
  t1 := l.t1.map (·.val)
  t2 := l.t2.map (·.val)
  expires := l.expires.map (·.val)

/-- The 'message' option of DECLINE and RELEASE. -/
def diagnostic : Diagnostic → Option (List UInt8)
  | .None => none
  | .InUse => some [65, 100, 100, 114, 101, 115, 115, 32, 105, 110, 32, 117, 115, 101]
  | .Released => some [82, 101, 108, 101, 97, 115, 101, 100]

def sendType : SendType → Dhcp.MessageType
  | .Discover => .discover
  | .Request => .request
  | .Decline => .decline
  | .Release => .release
  | .Inform => .inform

/-- A send: its own fields, and the interface's constant ones. -/
def send (cfg : ClientConfig) (filtered : Option (alloc.vec.Vec U8))
    (s : fictionet_engine_dhcp.Send) : DhcpEngineSpec.Send where
  message := {
    msgType := sendType s.kind
    htype := w8 cfg.htype
    hwAddr := octs cfg.hw_addr
    xid := w32 s.xid
    secs := w16 s.secs
    broadcast := s.broadcast
    ciaddr := w32 s.ciaddr
    serverId := s.server_id.map w32
    requestedIp := s.requested_ip.map w32
    leaseTime := s.lease_time.map dur
    clientId := cfg.client_id.map octs
    prl := match s.prl with
      | .Omitted => none
      | .Configured => cfg.prl.map octs
      | .Filtered => filtered.map octs
    maximumSize := if s.extras then some (w16 cfg.maximum_size) else none
    vendorClass := if s.extras then cfg.vendor_class.map octs else none
    diagnostic := diagnostic s.diagnostic }
  dest := {
    srcIp := some (w32 s.source)
    dstIp := w32 s.destination
    dstPort := 67
    linkBroadcast := s.link_broadcast }

def notice (fallback : List DhcpEngineSpec.Parameter) :
    Notice B → DhcpEngineSpec.ClientNotice
  | .Initialized c => .initialized (configuration msg fallback c)
  | .StopAddress a => .stopAddress (w32 a)
  | .FailedAndRestarting => .failedAndRestarting
  | .DefaultsForInform c => .defaultsForInform (configuration msg fallback c)
  | .AddressChanged a b => .addressChanged (w32 a) (w32 b)
  | .VendorUnavailable => .vendorUnavailable

def output (cfg : ClientConfig) (fallback : alloc.vec.Vec Parameter)
    (filtered : Option (alloc.vec.Vec U8)) :
    Output B → DhcpEngineSpec.ClientOutput
  | .Send s => .send (send cfg filtered s)
  | .CheckAddress a => .checkAddress (w32 a) 0 (octs cfg.hw_addr)
  | .AnnounceAddress a => .announceAddress (w32 a) (octs cfg.hw_addr)
  | .Notice n => .notice (notice msg (fallback.val.map parameter) n)

/-- The collected offers: the first `offer_count` rows. -/
def offers {OFFERS OUT : Usize} (s : Client B OFFERS OUT) : List (Offer B) :=
  (s.offers.val.take s.offer_count.val).filterMap id

/-- The spec state a translated state stands for, with `xs` the outputs
its queue holds, oldest first. -/
def view {OFFERS OUT : Usize} (s : Client B OFFERS OUT) (xs : List (Output B)) :
    DhcpEngineSpec.ClientState :=
  let fb := s.fallback.val.map parameter
  { now := s.now.val
    phase := phase s.phase
    xid := w32 s.xid
    lastXid := s.last_xid.map w32
    entropyIndex := s.entropy_index.val
    startedAt := s.started_at.val
    requestAt := s.request_at.val
    discoverSecs := w16 s.discover_secs
    discoverDestination := w32 s.discover_destination
    knownTried := s.known_tried
    tries := s.tries.val
    nextAt := s.next_at.map (·.val)
    chooseAt := s.choose_at.map (·.val)
    offers := (offers s).map fun o => msg o.message
    chosen := s.chosen.map fun o => msg o.message
    lease := s.lease.map (lease msg fb)
    remembered := s.remembered.map (lease msg fb)
    candidate := s.candidate.map fun l => ⟨lease msg fb l⟩
    informAddress := s.inform_address.map w32
    discoverSent := s.discover_sent
    previousAddress := s.previous_address.map w32
    rebootRejected := s.reboot_rejected
    releasing := s.releasing.map (lease msg fb)
    outputs := xs.map (output msg s.config s.fallback s.prl_filtered) }

/-- The offer table holds its first `offer_count` rows and nothing after. -/
def OfferRows {OFFERS OUT : Usize} (s : Client B OFFERS OUT) : Prop :=
  s.offer_count.val ≤ OFFERS.val ∧
    ∀ i (h : i < OFFERS.val),
      (i < s.offer_count.val → (s.offers.val[i]'(by simp [s.offers.property, h])).isSome) ∧
      (s.offer_count.val ≤ i → s.offers.val[i]'(by simp [s.offers.property, h]) = none)

/-- The subnet mask among the fallback parameters: the first with code 1,
when it is an address (the fallback half of `broadcastDefault`). -/
def fallbackMask (fallback : List DhcpEngineSpec.Parameter) : Option UInt32 :=
  match fallback.find? (fun p => p.code == 1) with
  | some ⟨_, .addr mask⟩ => some mask
  | _ => none

/-- What the constructor fixes for good, as its parts: the configuration,
the fallback parameters (`ClientConfig.fallback`), the request list
derived from the configuration, what it says about the fallback
parameters, and the buffer split option values are joined in. -/
structure FixedParts (OFFERS OUT : Usize) (c : DhcpEngineSpec.ClientConfig)
    (cfg : ClientConfig) (fallback : alloc.vec.Vec Parameter)
    (filtered : Option (alloc.vec.Vec U8))
    (scratch : alloc.vec.Vec U8) (broadcast : Bool) (mask : Option U32) : Prop where
  config : Corresponds OFFERS OUT cfg c
  fallback : c.fallback = fallback.val.map parameter
  filtered : filtered.map octs = c.prl.map withoutLeaseCodes
  scratch : scratch.val.length = 65507
  fallbackBroadcast : broadcast = c.fallback.any (fun p => p.code == 28)
  fallbackMask : mask.map w32 = fallbackMask c.fallback
  /-- `new` refuses a collection time past `LIMIT`, so the end of a
  collection window fits the clock. -/
  collect : cfg.collect_milliseconds.val ≤ 4611686018427387904

/-- What the constructor fixes for good. No call changes these fields, so
a state built from `s` by updating others has `Fixed` by `h.fixed`. -/
abbrev Fixed {OFFERS OUT : Usize} (c : DhcpEngineSpec.ClientConfig)
    (s : Client B OFFERS OUT) : Prop :=
  FixedParts OFFERS OUT c s.config s.fallback s.prl_filtered s.scratch s.fallback_broadcast
    s.fallback_mask

/-- The translated state `s` stands for the spec state `a` under the
spec configuration `c`. -/
structure Related {OFFERS OUT : Usize} (c : DhcpEngineSpec.ClientConfig)
    (s : Client B OFFERS OUT) (a : DhcpEngineSpec.ClientState) : Prop where
  fixed : Fixed c s
  rows : OfferRows s
  queue : ∃ xs, QueueProofs.Holds s.outputs xs ∧ a = view msg s xs

end View

/-- The spec state a translated client stands for is unique. -/
theorem related_unique {B : Type} {OFFERS OUT : Usize} {c : DhcpEngineSpec.ClientConfig}
    {msg : Received B → DhcpEngineSpec.Message} {s : Client B OFFERS OUT}
    {a a' : DhcpEngineSpec.ClientState} (h : Related msg c s a) (h' : Related msg c s a') :
    a = a' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨ys, hq', rfl⟩ := h'.queue
  rw [QueueProofs.holds_unique s.outputs xs ys hq hq']

end DhcpClient
