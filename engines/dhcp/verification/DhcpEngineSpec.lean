module
public import DhcpEngineSpec.Behavior
public import AddressView
public import TimersSpec.Backoff
import all Batteries.Data.Except
@[expose] public section

namespace DhcpEngineSpec

/-! # DHCP engine behavior

## MUST and MUST NOT coverage

Wire validation and serialization use imported `DhcpProtoSpec`; its table
covers the cookie, option lengths, overload and ordered concatenation.
The table here names the semantic and state obligations. Subnet-wide
identifier uniqueness is an external population obligation, stated by
`Dhcp.ClientIdentifiersMust`, rather than a local client check.

| RFC section | Mandatory requirement | Definition |
| --- | --- | --- |
| 2131 §2, 2132 §9.14 | Unique client identifiers within each subnet | `Dhcp.ClientIdentifiersMust` |
| 2131 §2, §3.1 step 6, §3.2 step 1, §4.2, §4.3.2 | Client retains the configured identifier across messages and release | `ClientConfig.clientId`, `clientMessage` |
| 2131 §2 | Reserved wire flags are zero on client sends and ignored by server behavior | `Dhcp.ClientSendMust`, `Dhcp.ServerImplOk` in the protocol layer; `Message` omits reserved bits |
| 2131 §3.1 step 3 | Selecting REQUEST uses offered server and address, original secs and destination | `chooseOffer`, `clientMessage`, `clientDestination` |
| 2131 §3.1 step 5, §3.2 step 3, §4.4.1 | Conflict sends DECLINE and restarts | `ClientOperation.conflict`, `declineClient` |
| 2131 §3.2 step 1 | Reboot REQUEST leaves ciaddr zero | `clientMessage` |
| 2131 §3.2 step 3, §4.3.2 | Direct NAK broadcasts; relayed NAK goes to relay | `serverDestination`, `ReplyRoute` |
| 2131 §3.4 | INFORM does not check existing leases | `ServerReceive.inform`, `InformReply`, `selectParameters` |
| 2131 §3.5, §4.3.2, §4.4.1 | Subsequent permitted messages retain the configured request list | `ClientConfig.prl`, `clientMessage`, `emitClient`, `ClientState.discoverSent`; the protocol rule is `Dhcp.ClientSessionMust` |
| 2131 §4.1 | Accept all own server identifiers | `selectedOther`, `mayAcknowledge` |
| 2131 §4.1 | Select a known-reachable own server identifier | `ServerConfig.Sound`, `serverIdentifiers`, `LeaseReply`, `InformReply` |
| 2131 §4.1 | Unicast client requests target the server identifier | `clientDestination`, `beginRenewal` |
| 2131 §4.1 | Randomized exponential retransmission backoff | `BackoffSound`, `scheduleRetry`, `ClientTimer.retry` |
| 2131 §4.1 | Choose transaction identifiers to minimize collisions | `Entropy`, `ClientConfig.Sound`, `newTransaction` |
| 2131 §4.2 | Prefer opaque client identifier, otherwise hardware address | `clientKey` |
| 2131 §4.3.1 Table 3 | Replies exclude requested address, request list and maximum message size | `replyBase`, `LeaseReply`, `InformReply`, `nakMessage` |
| 2131 §4.3.1 Table 3 | OFFER and request ACK include lease time and server identifier | `LeaseReply` |
| 2131 §4.3.1 Table 3 | NAK includes server identifier and excludes lease time and other parameters | `nakMessage`; overload exclusion is `Dhcp.serverOptionRule` at serialization |
| 2131 §4.3.1 | Select parameters in the stated priority order | `firstParameters`, `selectParameters` |
| 2131 §4.3.1 | Return selected address and lease expiration | `offerAddresses`, `offerDuration`, `AckDuration`, `LeaseReply` |
| 2131 §4.3.1 | Requested parameters use explicit defaults, else recognized Host Requirements defaults, else are omitted | `ServerConfig.hostDefaults`, `selectParameters` |
| 2131 §4.3.1 | Supply as many requested parameters as fit and omit unavailable ones | `Packed`, `Subselection`, `Fits` |
| 2131 §4.3.1 | Requested parameters occur once as semantic values | `firstParameters`, `Packed`; wire portions use `Dhcp.collect` |
| 2131 §4.3.1 | Return existing-binding, client, class and subnet parameters under ordered selection | `selectParameters`, `Packed` |
| 2131 §4.3.1 | Vendor class selection uses exact matching | `lookupParameters`, `selectParameters` |
| 2131 §4.3.2, Table 4 | SELECTING: zero ciaddr, offered requested address, selected server identifier | `clientMessage`, `requestKind` |
| 2131 §4.3.2, Table 4, §4.4.2 | INIT-REBOOT: zero ciaddr, remembered requested address, no server identifier | `clientMessage`, `requestKind` |
| 2131 §4.3.2 | Unknown INIT-REBOOT client on correct subnet receives silence | `mayAcknowledge`, `shouldNak`, `ServerReceive.requestSilent` |
| 2131 §4.3.2 | Relayed INIT-REBOOT NAK sets broadcast flag | `nakMessage` |
| 2131 §4.3.2, Table 4, §4.4.5 | RENEWING and REBINDING use current ciaddr, no requested address or server identifier | `clientMessage`, `requestKind` |
| 2131 §4.3.2 | REBINDING REQUEST broadcasts to the limited address | `clientDestination`, `beginRenewal` |
| 2131 §4.3.3 | Every received DECLINE marks its address unavailable | `ServerReceive.decline`, `quarantine` |
| 2131 §4.3.4 | Every received RELEASE ends the client's matching lease | `ServerReceive.release`, `serverRelease` |
| 1122 §3.2.1.3, 3021 §2.1 | Only an address a host may have is offered, requested, leased or bound | `Dhcp.hostAddress`, `usableAddress`, `actionable`, `leaseFrom`, `LeaseReply` |
| 2131 §4.3.5 | INFORM ACK excludes lease expiration | `InformReply` |
| 2131 §4.4.1, Table 5 | Client supplies hardware address for reply delivery | `clientMessage` |
| 2131 Table 5 | INFORM excludes requested address and lease time | `clientMessage` |
| 2131 Table 5 | DECLINE includes requested address; RELEASE excludes it; both identify server | `clientMessage` |
| 2131 Table 5 | DISCOVER and INFORM exclude server identifier | `clientMessage` |
| 2131 Table 5 | DECLINE and RELEASE exclude lease time, vendor class, request list, maximum size, site-specific and other parameters | `clientMessage` |
| 2131 §4.4.3 | INFORM targets server UDP port | `clientDestination` |
| 2131 §4.4.5 | T1 precedes T2, which precedes expiry | `Dhcp.ltT`, `leaseFrom`, `serverTimers` |
| 2131 §4.4.5 | Expiry immediately stops address use; replacement cannot retain old address | `timerKind`, `ClientTimer.expire`, `expireClient`, `bindClient`, `ClientState.addresses` |
| 2131 §4.4.6 | RELEASE is sent for the released address | `releaseClient`, `ClientState.releasing`, `ClientState.addresses` |
| 2132 §3.3 | Subnet mask precedes router | `optionOrder` in `Subselection`; byte obligation is `Dhcp.ServerBytesMust` |
| 2132 §8.4, §9.13 | Ignore unrecognized vendor data and class information | `selectParameters`, `configured`, `vendorNotices` |
| 2132 §9.8 | Try requested option order | `optionOrder`, `Subselection`, `Packed` |
| 6842 §3 | Echo supplied identifier unchanged in every reply; omit when absent | `replyBase`, `LeaseReply`, `InformReply`, `nakMessage` |
| 6842 §3 | Compare reply identifier to configured value and silently discard mismatch | `replyMatches`, `actionable`, `ClientInputStep.discard` |

RFC 2131 sections 2 through 4, RFC 2132 sections 2 through 9, and the
client-identifier correction in RFC 6842 section 3.

INTERFACE

The engine owns one interface's client and a server's address database.
Independent client instances are required on independent interfaces (2131
3.6). Inputs are semantic DHCP messages, elapsed milliseconds, commands,
and replies to address probes. Outputs are FIFO queues of semantic sends,
configuration changes, address probes, announcements, persistence writes,
and administrative notices. A send is an obligation to the lower layer;
draining it does not constitute another transmission or restart a timer.
Clients consume OFFER, ACK and NAK, and produce DISCOVER, REQUEST,
DECLINE, RELEASE and INFORM. Servers consume those five client message
types and produce OFFER, ACK and NAK. Inputs also include durable-storage
completion. Blocked client or server input remains with the caller for
retry; it has not been consumed. Output pressure stops pulling UDP input;
trusted client commands return busy before growing output. Client time
still advances and lease expiry still withdraws use immediately.

`Message` is the projection of protocol `Dhcp.Message`: message type from
`msgType`, `serverId` from option 54, `requestedIp` from 50, `leaseTime`
from 51, `renewalTime` from 58, `rebindingTime` from 59, `clientId` from
the unaltered option 61, `prl` from 55, `maximumSize` from 57, `vendorClass`
from 60, and the remaining options from `opts`. `IPv4`, `Bytes`, `Duration`,
hardware address, transaction identifier and seconds use the protocol's
types. `parameters` contains validated, decoded configuration options, not
control options. Missing option values remain missing, not zero values.
Padding, option concatenation, overload, cookie, length/value validation,
text terminators, boot-name decoding and message serialization belong to
the protocol layer. BOOTP relay operation belongs to its lower relay layer;
the server's relay destination behavior is specified here.

The lower layer supplies the actual receiving subnet and server knowledge
of reachable local addresses. It delivers valid protocol projections,
permits source address zero before configuration, supports IP and hardware
broadcast, and can send directly to an unconfigured client's hardware
address. Probe replies name the outstanding address and report actual
results, rather than a caller-supplied acceptance switch. Client checks use
its own hardware address and sender IP zero; server checks are ICMP checks.
The entropy adapter supplies independent uniform words and exact uniform
bounded draws, using rejection sampling when necessary. The spec consumes
them through one shared index and does not invent or reduce random words.

The upper layer implements `Configuration`: RFC 2132 options retain their
defined meanings for the IP, link, transport, name-service, boot and
application consumers. Ordered address lists retain preference order.
The extensions-path option causes a TFTP fetch and interpretation of the
BOOTP extension file, ignoring an extensions-path option inside that file
(2132 3.20). Vendor data is only interpreted by matching vendor code.
Configuration removal stops all use of the removed address immediately;
an expired lease cannot remain in use while an output waits to be drained.
The address the host may use is `ClientState.addresses`, a projection of
the state, not an entry in the output queue. After each call the IP and
transport consumers take that view as `AddressView` says: before any later
send, queued sends included, and for a drain after the drained output
reaches the transmission boundary. The `stopAddress` notice is a report
for local users only. Expiry, NAK and a
network change withdraw the address in their own call. Release keeps the
address while its DHCPRELEASE waits in the queue, so the RELEASE leaves
from it (2131 4.4.6), and never past the lease's expiry.
Server persistence writes are committed before the corresponding ACK is
sent. Restart imports committed bindings, never uncommitted offers.
The storage consumer sends `stored` only after the entire issued snapshot
is durable; issuing or draining `persist` is insufficient. Clock origins
for persisted expirations survive server restarts. `HostDefaults` catalogs
every Appendix A parameter and the other RFC 2132 configuration options.
Server Host Requirements defaults and client fallback are derived from
that catalog and actual fixed capabilities. Explicit local settings may
override defaults; missing universal values are not fabricated. A TCP
keepalive interval sets the interval, not permission to enable probes:
the TCP consumer defaults keepalives off until the application enables
them (RFC 1122 section 4.2.3.6). Mask discovery, when enabled, uses its
temporary classful mask while awaiting the first ICMP reply (RFC 1122
section 3.2.2.9). Learning a mask does not confer mask-supplier authority;
that requires explicit configuration, represented by option 30.

SHOULD recommendations are the ordinary transitions: startup jitter,
exponential retry, renewal schedule, conflict checks, announcements,
offer preference, offer holding and notifications. The backoff may be
adapted to the internetwork through a strategy with `BackoffSound`.
Administrative alternatives are explicit configuration data: registered
clients, subnet assignments, address overrides, probe disabling, lease
policy, and renewal authority. They do not suppress mandatory silence,
conflict handling, lease expiry, identifier matching, or commit ordering.
Permitted MAY choices are relation constructors with concrete premises.
-/

/-! Octets, addresses, durations (RFC 2131 section 3.3, ordered by `durLe`),
NetBIOS node types, message types and strict deadline order (`ltT`) are
the protocol's. -/
open Dhcp (Bytes IPv4 Duration NodeType MessageType durLe ltT hostAddress)

/-- RFC 2131 section 3.3 and RFC 2132 section 9.2: finite wire durations
fit below the four-octet infinity sentinel, which has its own constructor. -/
def wireDuration : Duration → Bool
  | .seconds n => n < 4294967295
  | .infinity => true

/-- RFC 2131 section 3.3: `none` denotes an infinite local deadline. -/
def deadline (origin : Nat) : Duration → Option Nat
  | .seconds n => some (origin + 1000 * n)
  | .infinity => none

/-- RFC 2131 sections 3.3 and 4.4.5, using a millisecond clock. -/
def reached (now : Nat) (target : Option Nat) : Bool :=
  target.any (fun t => t ≤ now)

/-- RFC 2132 sections 3 through 9: decoded configuration data. Constructors
match the corresponding protocol `Value` projections. -/
inductive Value where
  | addr (a : IPv4)
  | addrs («as» : List IPv4)
  | addrPairs (pairs : List (IPv4 × IPv4))
  | i32 (n : Int)
  | u32 (n : UInt32)
  | u16 (n : UInt16)
  | u8 (n : UInt8)
  | flag (on : Bool)
  | text (s : Bytes)
  | opaque (s : Bytes)
  | u16s (ns : List UInt16)
  | nodeType (n : NodeType)
  deriving DecidableEq, Repr

/-- RFC 2132 sections 3 through 9: the corresponding protocol value.
The option's code still determines whether this value is valid. -/
def Value.toWire : Value → Dhcp.Value
  | .addr a => .addr a
  | .addrs addresses => .addrs addresses
  | .addrPairs pairs => .addrPairs pairs
  | .i32 n => .i32 n
  | .u32 n => .u32 n
  | .u16 n => .u16 n
  | .u8 n => .u8 n
  | .flag b => .flag b
  | .text bytes => .text bytes
  | .opaque bytes => .opaque bytes
  | .u16s numbers => .u16s numbers
  | .nodeType kind => .nodeType kind

/-- RFC 2132 sections 3 through 9: a validated decoded option and its code. -/
structure Parameter where
  code : UInt8
  value : Value
  deriving DecidableEq, Repr

/-- The shared RFC catalog's values project directly to protocol option
values. No selection rule or configurable replacement table lives here. -/
def defaultParameter (code : UInt8) : DhcpHostDefaults.Value → Parameter
  | .flag b => ⟨code, .flag b⟩
  | .seconds n => ⟨code, .u32 n⟩
  | .address a => ⟨code, .addr a⟩

/-- RFC 2131 sections 3.5 and 4.3.1: enumerate exactly the catalog's
defined option defaults; control options have no entries. -/
def catalogParameters (lookup : Nat → Option DhcpHostDefaults.Value) : List Parameter :=
  (List.range 256).filterMap (fun n => (lookup n).map (defaultParameter (UInt8.ofNat n)))

/-- RFC 2132 sections 3 through 9: control options are separate fields. -/
def configurationCode (c : UInt8) : Bool :=
  c != 0 && c != 255 &&
  !(List.range 12 |>.map (fun n => UInt8.ofNat (50 + n))).contains c

/-- A configured option obeys its actual RFC 2132 length and value rules,
using the protocol decoder rather than a second table of engine rules.
This imposes no limit on the number of trusted configuration entries. -/
def Parameter.Valid (p : Parameter) : Prop :=
  ∃ kind bytes, Dhcp.kindOf p.code = some kind ∧ kind.decode bytes = some p.value.toWire

/-- RFC 2132 sections 2, 3.14 through 3.20, 8.1, 8.8, 8.11, 9.4 and 9.5:
text has already had trailing NUL octets removed by the protocol layer. -/
structure Configuration where
  address : IPv4
  parameters : List Parameter
  bootServer : IPv4
  serverName : Bytes
  bootFile : Bytes
  deriving DecidableEq, Repr

/-- RFC 2131 Tables 1, 3, 4, 5 and RFC 2132 sections 9.1 through 9.14.
The codec supplies or constructs omitted constant wire fields. -/
structure Message where
  msgType : MessageType
  htype : UInt8
  hwAddr : Bytes
  xid : UInt32
  secs : UInt16 := 0
  broadcast : Bool := false
  ciaddr : IPv4 := 0
  yiaddr : IPv4 := 0
  siaddr : IPv4 := 0
  giaddr : IPv4 := 0
  serverId : Option IPv4 := none
  requestedIp : Option IPv4 := none
  leaseTime : Option Duration := none
  renewalTime : Option Duration := none
  rebindingTime : Option Duration := none
  clientId : Option Bytes := none
  prl : Option (List UInt8) := none
  maximumSize : Option UInt16 := none
  vendorClass : Option Bytes := none
  parameters : List Parameter := []
  serverName : Bytes := []
  bootFile : Bytes := []
  diagnostic : Option Bytes := none
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.1; names match the protocol `Dest` projection.
The omitted protocol `ipHeaderLength` is 20 for these option-free IP sends.
`linkDst` allows delivery to an as-yet unconfigured host without ARP. -/
structure Dest where
  srcIp : Option IPv4
  dstIp : IPv4
  dstPort : Nat
  linkBroadcast : Bool := false
  linkDst : Option Bytes := none
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.1: a semantic message and its transport instruction. -/
structure Send where
  message : Message
  dest : Dest
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.2 and RFC 2132 section 9.14: identifiers are opaque. -/
inductive ClientKey where
  | clientId (id : Bytes)
  | hw (htype : UInt8) (address : Bytes)
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.2: option 61 takes precedence over hardware identity. -/
def clientKey (m : Message) : ClientKey :=
  match m.clientId with
  | some id => .clientId id
  | none => .hw m.htype m.hwAddr

/-- RFC 2131 section 4.1: configurable randomized exponential strategy.
Input is an exact uniform bounded draw, not an arbitrary delay instruction. -/
abbrev Backoff := Nat → Fin 2001 → Nat

/-- RFC 2131 section 4.1: an exponential center, optionally capped.
The cap recommendation is independent of the exponential-backoff MUST. -/
def backoffTarget (base numerator denominator : Nat) (cap : Option Nat) (attempt : Nat) : Nat :=
  let center := base * numerator ^ attempt / denominator ^ attempt
  cap.map (min center) |>.getD center

/-- RFC 2131 section 4.1: the numerator of a strategy's mean delay for
uniform bounded draws. Keeping the finite sum avoids floating point and
does not require executing the enumeration in an implementation. -/
def backoffMass (strategy : Backoff) (attempt : Nat) : Nat :=
  ((List.finRange 2001).map (strategy attempt)).sum

/-- RFC 2131 section 4.1 MUST: growth to a cap, positive jittered delays,
with genuine dependence on independent random input at every retry. -/
def BackoffSound (strategy : Backoff) : Prop :=
  ∃ (base : Nat) (cap : Option Nat) (numerator denominator radius : Nat),
    0 < base ∧ (∀ limit, cap = some limit → base < limit) ∧
    0 < denominator ∧ denominator < numerator ∧ radius < base ∧
    (∀ k w, 0 < strategy k w ∧
      let center := backoffTarget base numerator denominator cap k
      center ≤ strategy k w + radius ∧ strategy k w ≤ center + radius) ∧
    (∀ k, backoffTarget base numerator denominator cap k <
      backoffTarget base numerator denominator cap (k + 1) →
      backoffMass strategy k < backoffMass strategy (k + 1)) ∧
    (∀ k, ∃ a b, strategy k a ≠ strategy k b)

/-- RFC 2131 section 4.1 recommended 4, 8, 16, 32, 64 second delays with
uniform millisecond jitter between minus and plus one second. -/
def retryCenter (attempt : Nat) : Nat :=
  if attempt < 4 then 4000 * 2 ^ attempt else 64000

/-- Stop exponentiation once the RFC's recommended interval is reached.
This preserves every interval without constructing an ever larger power. -/
@[simp] theorem retryCenter_eq (attempt : Nat) :
    retryCenter attempt = min (4000 * 2 ^ attempt) 64000 := by
  unfold retryCenter
  split
  · rename_i h
    have cases : attempt = 0 ∨ attempt = 1 ∨ attempt = 2 ∨ attempt = 3 := by omega
    rcases cases with h | h | h | h <;> subst attempt <;> decide
  · rename_i h
    have hp : 2 ^ 4 ≤ 2 ^ attempt := Nat.pow_le_pow_right (by decide) (by omega)
    have lower : 64000 ≤ 4000 * 2 ^ attempt := by omega
    exact (Nat.min_eq_right lower).symm

/-- RFC 2131 section 4.1: the recommended schedule is the shared
`TimersSpec.Dhcp.retransmitDelay` with the 4 s first delay of the RFC's
10 Mb/s Ethernet example, on the millisecond clock. -/
def recommendedBackoff (attempt : Nat) (draw : Fin 2001) : Nat :=
  TimersSpec.Dhcp.retransmitDelay TimersSpec.TickRate.millisecond
    TimersSpec.Dhcp.ethernetFirstDelayMs attempt draw

/-- The recommended delay is the center less one second plus the draw. -/
theorem recommendedBackoff_eq (attempt : Nat) (draw : Fin 2001) :
    recommendedBackoff attempt draw = retryCenter attempt - 1000 + draw.val := by
  simp only [recommendedBackoff, TimersSpec.Dhcp.retransmitDelay, TimersSpec.Dhcp.cappedBase_eq,
    TimersSpec.TickRate.ms, TimersSpec.TickRate.millisecond, TimersSpec.Dhcp.ethernetFirstDelayMs,
    retryCenter_eq, Nat.mul_one]

/-- RFC 2131 section 4.1 SHOULD: double the selected internetwork interval
up to 64 seconds, with at most one second of jitter. The initial four-second
Ethernet example is the configuration default, not a universal network fact. -/
def BackoffRecommended (initial : Nat) (strategy : Backoff) : Prop :=
  0 < initial ∧ initial < 64000 ∧
  ∀ attempt word,
    let center := min (initial * 2 ^ attempt) 64000
    center ≤ strategy attempt word + 1000 ∧ strategy attempt word ≤ center + 1000

/-- RFC 2131 section 4.1: retransmissions MAY reuse or replace the xid;
fresh transactions MAY use sequential identifiers after the random first. -/
inductive XidPolicy where
  | random | sequential | reuse
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.5, 4.1, 4.2, 4.4.1: fixed interface configuration. -/
structure ClientConfig where
  htype : UInt8
  hwAddr : Bytes
  clientId : Option Bytes
  prl : Option (List UInt8)
  vendorClass : Option Bytes
  requestedIp : Option IPv4
  requestedLease : Option Duration
  knownServer : Option IPv4
  maximumSize : UInt16
  canReceiveUnconfiguredUnicast : Bool
  /-- Explicit local fallback settings, overriding the RFC defaults. -/
  defaults : List Parameter
  hostContext : DhcpHostDefaults.Context := {}
  recognizedVendors : List Bytes
  acceptableServers : Option (List IPv4)
  requiredOfferParameters : List UInt8
  minimumOfferLease : Duration
  collectMilliseconds : Nat
  requestAttempts : Nat
  rebootFallback : Bool
  transactionIdentifiers : XidPolicy := .random
  retransmissionIdentifiers : XidPolicy := .reuse
  initialRetryMilliseconds : Nat := 4000
  retry : Backoff := recommendedBackoff
  /-- RFC 2131 sections 4.1, 4.2 and 4.4.1: finite local collection
  storage. The former receive rule retained arbitrarily many copies of
  one offer while time stood still. When full, leave input with UDP until
  the collection timer runs; an admitted offer is still processed. -/
  offerCapacity : Nat := 64
  /-- RFC 2131 sections 4.1 and 4.4: finite local output storage. The
  former contract retained unlimited retransmissions without a drain.
  Reserve slots for T1, T2 and immediate lease expiry; ordinary work stops
  before it consumes those slots. UDP input stays below, and trusted commands can
  return busy. -/
  outputCapacity : Nat := 64
/-- RFC 2131 section 3.5 and Appendix A: missing server values fall back
to explicit local settings, then the actual prescribed host defaults. -/
def ClientConfig.fallback (c : ClientConfig) : List Parameter :=
  c.defaults ++ (catalogParameters (DhcpHostDefaults.clientDefault c.hostContext)).filter
    (fun p => !(c.defaults.any (fun q => q.code == p.code)))

/-- RFC 2131 sections 4.1 and 4.4.1; RFC 2132 sections 9.10 and 9.14.
Retry count and offer collection time are implementation policy; immediate
first-offer selection and hardware-less identifier clients remain possible. -/
def ClientConfig.Sound (c : ClientConfig) : Prop :=
  c.hwAddr.length ≤ 16 ∧ (c.hwAddr = [] → c.clientId.isSome = true) ∧
  (c.hwAddr = [] → c.canReceiveUnconfiguredUnicast = false) ∧
  576 ≤ c.maximumSize.toNat ∧ 0 < c.requestAttempts ∧ BackoffSound c.retry ∧
  BackoffRecommended c.initialRetryMilliseconds c.retry ∧
  c.transactionIdentifiers ≠ .reuse ∧
  (∀ id, c.clientId = some id → 2 ≤ id.length) ∧
  (∀ p ∈ c.defaults, configurationCode p.code = true) ∧ 0 < c.offerCapacity ∧
  6 ≤ c.outputCapacity ∧ c.requestedLease.all wireDuration = true

/-- RFC 2131 section 4.4 and Figure 5; checking is represented separately. -/
inductive Phase where
  | init | initReboot | selecting | requesting | bound | renewing | rebinding
  | rebooting | informing | informed | stopped
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.3 and 4.4.5: absolute local lease bookkeeping. -/
structure Lease where
  configuration : Configuration
  server : IPv4
  origin : Nat
  t1 : Option Nat
  t2 : Option Nat
  expires : Option Nat
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.4.5: finite default T1 and T2 use millisecond
precision; an infinite lease without explicit timers has infinite timers. -/
def relativeTimer (lease : Duration) (explicit : Option Duration)
    (numerator denominator : Nat) : Option Nat :=
  match explicit, lease with
  | some (.seconds n), _ => some (1000 * n)
  | some .infinity, _ => none
  | none, .seconds n => some (1000 * n * numerator / denominator)
  | none, .infinity => none

/-- RFC 2132 section 3.3: the subnet mask among a message's parameters. -/
def subnetMask (ps : List Parameter) : Option IPv4 :=
  match ps.find? (fun p => p.code == 1) with
  | some ⟨_, .addr mask⟩ => some mask
  | _ => none

/-- RFC 1122 section 3.2.1.3: an address a server may lease, by the
protocol's rule (`Dhcp.usableAddress`) under the message's own subnet
mask. -/
def usableAddress (a : IPv4) (ps : List Parameter) : Bool :=
  Dhcp.usableAddress a (subnetMask ps)

/-- RFC 2131 sections 3.3, 4.4.1, 4.4.2, 4.4.5: build only coherent leases
of an address a host may use (RFC 1122 section 3.2.1.3). `origin` is when
the outstanding DHCPREQUEST was sent, not ACK receipt. -/
def leaseFrom (origin : Nat) (m : Message) : Option Lease := do
  let duration ← m.leaseTime
  let server ← m.serverId
  let rel1 := relativeTimer duration m.renewalTime 1 2
  let rel2 := relativeTimer duration m.rebindingTime 7 8
  let relEnd := deadline 0 duration
  let ordered := ltT rel1 rel2 && ltT rel2 relEnd
  let infinite := duration == .infinity && rel1.isNone && rel2.isNone
  if !usableAddress m.yiaddr m.parameters || !(ordered || infinite) then none
  else return {
    configuration := ⟨m.yiaddr, m.parameters, m.siaddr, m.serverName, m.bootFile⟩
    server, origin, t1 := rel1.map (origin + ·), t2 := rel2.map (origin + ·)
    expires := relEnd.map (origin + ·) }

/-- RFC 2131 sections 3.1, 4.4.1: pending final configuration check. -/
structure Candidate where
  lease : Lease
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.1, 3.2, 4.4.3, 4.4.5, and 4.4.6. -/
inductive ClientNotice where
  | initialized (configuration : Configuration)
  | stopAddress (address : IPv4)
  | failedAndRestarting
  | defaultsForInform (configuration : Configuration)
  | addressChanged (oldAddress newAddress : IPv4)
  | vendorUnavailable
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.1 and 4.4.1: address probes explicitly request the
ARP sender IP zero and client's own hardware address; announcement is ARP. -/
inductive ClientOutput where
  | send (s : Send)
  | checkAddress (address : IPv4) (senderIp : IPv4) (senderHardware : Bytes)
  | announceAddress (address : IPv4) (senderHardware : Bytes)
  | notice (n : ClientNotice)
  deriving DecidableEq, Repr

/-- RFC 2131 Figure 5, sections 3.3, 4.1 and 4.4: one interface's state.
`entropyIndex` is advanced for every draw, not controlled by the caller. -/
structure ClientState where
  now : Nat := 0
  phase : Phase := .stopped
  xid : UInt32 := 0
  lastXid : Option UInt32 := none
  entropyIndex : Nat := 0
  startedAt : Nat := 0
  requestAt : Nat := 0
  discoverSecs : UInt16 := 0
  discoverDestination : IPv4 := 0xffffffff
  knownTried : Bool := false
  tries : Nat := 0
  nextAt : Option Nat := none
  chooseAt : Option Nat := none
  offers : List Message := []
  chosen : Option Message := none
  lease : Option Lease := none
  remembered : Option Lease := none
  candidate : Option Candidate := none
  informAddress : Option IPv4 := none
  /-- RFC 2131 sections 4.3.2 and 4.4.1: a DHCPDISCOVER has been sent, so
  every later message carries the configured request list unchanged. -/
  discoverSent : Bool := false
  previousAddress : Option IPv4 := none
  /-- RFC 2131 section 3.2: after a reboot NAK, use full discovery rather
  than fall back to the rejected saved lease. A fresh checked lease ends
  this restriction. The former address history incorrectly prohibited
  reusing a later lease of the same address and retained past rejections. -/
  rebootRejected : Bool := false
  /-- RFC 2131 section 4.4.6: the lease last released. Its address stays
  in `addresses` only while its DHCPRELEASE is queued and the lease is
  unexpired. -/
  releasing : Option Lease := none
  outputs : List ClientOutput := []
  deriving DecidableEq, Repr

/-- RFC 2131 sections 4.1 and 4.4.1: the environment supplies independent
uniform words and exact uniform draws from inclusive bounded ranges. The
adapter performs rejection sampling without exposing bias to the engine.
Both kinds of draw consume the same monotonically advancing index. -/
structure Entropy where
  word : Nat → UInt32
  bounded : (index upperBound : Nat) → Fin (upperBound + 1)

/-- RFC 2131 section 4.1: transaction and server entropy remains a word draw. -/
instance : CoeFun Entropy (fun _ => Nat → UInt32) where
  coe := Entropy.word

/-- RFC 2131 section 2 Table 1 and Table 5: send elapsed process seconds
when representable, otherwise use the permitted zero value. -/
def elapsedSeconds (s : ClientState) : UInt16 :=
  let seconds := (s.now - s.startedAt) / 1000
  if seconds ≤ 65535 then UInt16.ofNat seconds else 0

/-- RFC 2131 sections 3.5 and 4.4.4, Tables 4 and 5. Internal send kinds
project to protocol ClientSend: discover → discover destination;
select → requestSelecting offer discoverSecs discoverDestination (tries > 1);
reboot → requestInitReboot address; renew → requestRenewing address server;
rebind → requestRebinding address; inform → inform address;
decline → decline address server; release → release address server. -/
inductive ClientSend where
  | discover
  | select (offer : Message)
  | reboot (address : IPv4)
  | renew (lease : Lease)
  | rebind (lease : Lease)
  | inform (address : IPv4)
  | decline (lease : Lease)
  | release (lease : Lease)
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.1, 3.2, 4.1, 4.4, Tables 4 and 5: exact semantic
messages. INFORM leaves lease time codes 51, 58 and 59 out of the
configured PRL (section 4.4.3, SHOULD NOT) only before any DISCOVER; after
one it sends the list unchanged (sections 4.3.2 and 4.4.1, MUST). -/
def clientMessage (c : ClientConfig) (s : ClientState) (kind : ClientSend) : Message :=
  let base : Message := {
    msgType := .request, htype := c.htype, hwAddr := c.hwAddr, xid := s.xid
    secs := elapsedSeconds s, broadcast := !c.canReceiveUnconfiguredUnicast || c.hwAddr.isEmpty
    clientId := c.clientId, prl := c.prl, maximumSize := some c.maximumSize
    vendorClass := c.vendorClass }
  match kind with
  | .discover => { base with msgType := .discover, requestedIp := c.requestedIp, leaseTime := c.requestedLease }
  | .select o => { base with xid := if s.tries == 1 then o.xid else s.xid, secs := s.discoverSecs, serverId := o.serverId, requestedIp := some o.yiaddr, leaseTime := c.requestedLease }
  | .reboot a => { base with requestedIp := some a, leaseTime := c.requestedLease }
  | .renew l | .rebind l =>
      { base with ciaddr := l.configuration.address, broadcast := false, leaseTime := c.requestedLease }
  | .inform a => { base with msgType := .inform, ciaddr := a, broadcast := false, prl := if s.discoverSent then c.prl else c.prl.map (fun ps => ps.filter (fun p => p != 51 && p != 58 && p != 59)) }
  | .decline l =>
      { base with msgType := .decline, secs := 0, broadcast := false, serverId := some l.server, requestedIp := some l.configuration.address, prl := none, maximumSize := none, vendorClass := none, diagnostic := some [65, 100, 100, 114, 101, 115, 115, 32, 105, 110, 32, 117, 115, 101] }
  | .release l =>
      { base with msgType := .release, secs := 0, broadcast := false, ciaddr := l.configuration.address, serverId := some l.server, prl := none, maximumSize := none, vendorClass := none, diagnostic := some [82, 101, 108, 101, 97, 115, 101, 100] }

/-- RFC 2131 sections 3.1, 4.1, 4.4.4: known server fallback is recorded in
state; SELECTING requests preserve the DISCOVER's destination and seconds. -/
def clientDestination (c : ClientConfig) (s : ClientState) (kind : ClientSend) : Dest :=
  let known := if s.knownTried then 0xffffffff else c.knownServer.getD 0xffffffff
  let pair : IPv4 × IPv4 := match kind with
    | .discover => (0, known)
    | .select _ => (0, if s.tries > 1 && s.knownTried then 0xffffffff else s.discoverDestination)
    | .reboot _ => (0, known)
    | .renew l | .release l => (l.configuration.address, l.server)
    | .rebind l => (l.configuration.address, 0xffffffff)
    | .inform a => (a, known)
    | .decline _ => (0, 0xffffffff)
  { srcIp := some pair.1, dstIp := pair.2, dstPort := 67, linkBroadcast := pair.2 == 0xffffffff }

/-- RFC 2131 section 4.1: sending appends one immutable transport request. -/
def emitClient (c : ClientConfig) (s : ClientState) (kind : ClientSend) : ClientState :=
  { s with discoverSent := s.discoverSent || kind == .discover, outputs := s.outputs ++
      [.send ⟨clientMessage c s kind, clientDestination c s kind⟩] }

/-- RFC 2131 section 4.1: exponential retry is sampled when scheduling. -/
def scheduleRetry (c : ClientConfig) (r : Entropy) (s : ClientState) : ClientState :=
  { s with nextAt := some (s.now + c.retry (s.tries - 1) (r.bounded s.entropyIndex 2000)), entropyIndex := s.entropyIndex + 1 }

/-- RFC 2131 section 4.4.5: retry halfway to T2 or expiry, at least 60s. -/
def scheduleRenewal (s : ClientState) (target : Option Nat) : ClientState :=
  { s with nextAt := target.map (fun t => s.now + max ((t - s.now) / 2) 60000) }

/-- RFC 2131 sections 4.1, 4.4.1 and RFC 6842 section 3: a missing reply
identifier permits legacy servers; a present different identifier is dropped. -/
def replyMatches (c : ClientConfig) (s : ClientState) (m : Message) : Bool :=
  m.xid == s.xid &&
  (match m.clientId with
   | none => m.htype == c.htype && m.hwAddr == c.hwAddr
   | some id => c.clientId == some id)

/-- RFC 1122 section 3.3.6 and RFC 2132 section 5.3: derive the ordinary
broadcast default from the effective address and mask. An explicit
broadcast value wins; no address is invented when the mask is unknown. -/
def broadcastDefault (address : IPv4) (ps : List Parameter) : List Parameter :=
  if ps.any (fun p => p.code == 28) then ps else
  match ps.find? (fun p => p.code == 1) with
  | some ⟨_, .addr mask⟩ => ps ++ [⟨28, .addr (DhcpHostDefaults.broadcastAddress address mask)⟩]
  | _ => ps

/-- RFC 2131 sections 3.5, 4.4.1; RFC 2132 sections 8.4 and 9.13:
defaults fill absent parameters, unknown vendor information is ignored.
Received settings win over both explicit local and catalog defaults. -/
def configured (c : ClientConfig) (m : Message) : Configuration :=
  let vendor := m.vendorClass.orElse (fun _ => c.vendorClass)
  let ps := m.parameters.filter (fun p =>
    configurationCode p.code &&
    (p.code != 43 || (vendor.any (c.recognizedVendors.contains ·))))
  let defaults := c.fallback.filter (fun p => !(ps.any (fun q => q.code == p.code)))
  ⟨m.yiaddr, broadcastDefault m.yiaddr (ps ++ defaults), m.siaddr, m.serverName, m.bootFile⟩

/-- RFC 2131 section 4.4.3: unanswered INFORM uses the same real defaults
as successful configuration, while retaining the externally set address. -/
def informDefaults (c : ClientConfig) (address : IPv4) : Configuration :=
  configured c { msgType := .ack, htype := c.htype, hwAddr := c.hwAddr, xid := 0, yiaddr := address }

/-- RFC 1122 section 3.3.6: a configured subnet gets its own broadcast,
while the absent forwarding parameter still receives the host default. -/
example (c : ClientConfig) :
    let cfg := configured { c with defaults := [], hostContext := {} }
      { msgType := .ack, htype := 1, hwAddr := [], xid := 0, yiaddr := 0xc0000201,
        parameters := [⟨1, .addr 0xffffff00⟩] }
    cfg.parameters.find? (fun p => p.code == 28) = some ⟨28, .addr 0xc00002ff⟩ ∧
    cfg.parameters.find? (fun p => p.code == 19) = some ⟨19, .flag false⟩ := by
  constructor <;> rfl

/-- RFC 2132 sections 8.4 and 9.13: missing or unrecognized vendor-specific
data does not prevent ordinary network configuration. -/
def vendorNotices (c : ClientConfig) (m : Message) : List ClientOutput :=
  let vendor := m.vendorClass.orElse (fun _ => c.vendorClass)
  if c.vendorClass.isSome &&
      !(m.parameters.any (fun p => p.code == 43) &&
        vendor.any c.recognizedVendors.contains) then [.notice .vendorUnavailable]
  else []

/-- RFC 2131 sections 3.1, 3.2, 3.7, 4.4.5: stop use and restart, retaining
the previous address solely for notification, never as usable configuration. -/
def restartClient (r : Entropy) (s : ClientState) (delay : Nat := 0) : ClientState :=
  { s with phase := .init, nextAt := some (s.now + delay + 1000 +
      (r.bounded s.entropyIndex 9000).val), entropyIndex := s.entropyIndex + 1, lease := none, candidate := none, remembered := none, chosen := none, offers := [], chooseAt := none, tries := 0, knownTried := false, startedAt := s.now, informAddress := none }

/-- RFC 2131 Figure 5 and section 4.4.5: expiration wins over all retries,
and T2 wins over T1 if a tick spans both. Candidate leases also expire. -/
inductive TimerKind where
  | expire | candidateExpire | rebind | renew | choose | start | retry | giveUp
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.1, 3.2 and 4.4: enabled timer with explicit priority. -/
def timerKind (c : ClientConfig) (s : ClientState) : Option TimerKind :=
  if s.lease.any (fun l => reached s.now l.expires) then some .expire
  else if s.candidate.any (fun x => reached s.now x.lease.expires) then some .candidateExpire
  else if (s.phase == .bound || s.phase == .renewing) &&
      s.lease.any (fun l => reached s.now l.t2) then some .rebind
  else if s.phase == .bound && s.lease.any (fun l => reached s.now l.t1) then some .renew
  else if s.phase == .informing && s.startedAt + 60000 ≤ s.now then some .giveUp
  else if s.candidate.isSome then none
  else if s.phase == .selecting && !s.offers.isEmpty && reached s.now s.chooseAt then some .choose
  else if reached s.now s.nextAt then
    if s.phase == .init || s.phase == .initReboot then some .start
    else if (s.phase == .requesting || s.phase == .rebooting) &&
        c.requestAttempts ≤ s.tries then some .giveUp
    else if s.phase == .informing && (4 ≤ s.tries || s.startedAt + 60000 ≤ s.now)
      then some .giveUp
    else if s.phase == .selecting || s.phase == .requesting || s.phase == .rebooting ||
        s.phase == .renewing || s.phase == .rebinding || s.phase == .informing then some .retry
    else none
  else none

/-- RFC 2131 sections 4.1 and 4.4.1: new transaction consumes entropy. -/
def newTransaction (c : ClientConfig) (r : Entropy) (s : ClientState) : ClientState :=
  let xid := if c.transactionIdentifiers == .sequential then
      s.lastXid.map (· + 1) |>.getD (r s.entropyIndex) else r s.entropyIndex
  { s with xid, lastXid := some xid, entropyIndex := s.entropyIndex + 1, requestAt := s.now, tries := 1 }

/-- RFC 2131 sections 3.1, 3.2 and 4.4.5: restart on lease expiry. -/
def expireClient (r : Entropy) (s : ClientState) (l : Lease) : ClientState :=
  restartClient r { s with previousAddress := some l.configuration.address, outputs := s.outputs ++ [.notice (.stopAddress l.configuration.address)] }

/-- RFC 2131 sections 4.4.1 and 4.4.2: initial message, including known-server
MAY; the first unanswered unicast retry changes to limited broadcast. -/
def startClient (c : ClientConfig) (r : Entropy) (s : ClientState) : ClientState :=
  let n := newTransaction c r { s with startedAt := s.now, offers := [], chooseAt := none }
  match s.phase, s.remembered with
  | .initReboot, some l =>
      scheduleRetry c r (emitClient c { n with phase := .rebooting } (.reboot l.configuration.address))
  | _, _ =>
      let n := { n with phase := .selecting, remembered := none, discoverSecs := 0, discoverDestination := c.knownServer.getD 0xffffffff }
      scheduleRetry c r (emitClient c n .discover)

/-- RFC 2131 sections 3.1 and 4.4.1: choose only an offer actually received.
The offer-selection strategy is intentionally a MAY choice. The DHCPREQUEST
sent here is the request the lease is timed from: "the sum of the time at
which the original request was sent and the duration of the lease" (section
4.4.1), "the time at which the client sent the DHCPREQUEST message" (sections
4.4.2 and 4.4.5). So `requestAt` is now, not the DHCPDISCOVER's moment. -/
def chooseOffer (c : ClientConfig) (r : Entropy) (s : ClientState) (o : Message) : ClientState :=
  scheduleRetry c r (emitClient c
    { s with phase := .requesting, chosen := some o, xid := o.xid, tries := 1, chooseAt := none,
             requestAt := s.now } (.select o))

/-- RFC 2131 sections 4.2 and 4.4.1: offer acceptance reflects concrete
server, lease-duration and required-parameter preferences. -/
def acceptableOffer (c : ClientConfig) (m : Message) : Bool :=
  (match c.acceptableServers with
   | none => true
   | some servers => m.serverId.any servers.contains) &&
  (m.leaseTime.any (fun d => durLe c.minimumOfferLease d)) &&
  c.requiredOfferParameters.all (fun code => m.parameters.any (fun p => p.code == code))

/-- RFC 2131 section 4.4.5: renew/rebind records the first send of the new
transaction; section 2 Table 1 starts elapsed seconds at renewal, while
rebinding continues the renewal process. Retransmissions retain its origin. -/
def beginRenewal (c : ClientConfig) (r : Entropy) (s : ClientState)
    (l : Lease) (rebinding : Bool) : ClientState :=
  let n := newTransaction c r { s with
    phase := if rebinding then .rebinding else .renewing
    startedAt := if rebinding && s.phase == .renewing then s.startedAt else s.now }
  scheduleRenewal (emitClient c n (if rebinding then .rebind l else .renew l))
    (if rebinding then l.expires else l.t2)

/-- RFC 2131 sections 4.1, 4.4.4 and 4.4.5: retry preserves identity and
selection. A changed DISCOVER updates its matching xid/seconds. The lease
origin: in REQUESTING and REBOOTING it stays the first DHCPREQUEST's,
whatever identifier the retransmission carries, "the time at which the
original request was sent" (section 4.4.1). In RENEWING and REBINDING it
is "the time at which the client sent the DHCPREQUEST message" (section
4.4.5): a DHCPACK with a new identifier answers the retransmission, so the
origin moves to it; with the identifier kept the DHCPACK may answer the
first, so the origin stays. -/
def retryClient (c : ClientConfig) (r : Entropy) (s : ClientState) : ClientState :=
  let xid := match c.retransmissionIdentifiers with
    | .reuse => s.xid
    | .random => r s.entropyIndex
    | .sequential => s.xid + 1
  let n := { s with
    xid, lastXid := some xid, tries := s.tries + 1, knownTried := true
    requestAt := if (s.phase == .renewing || s.phase == .rebinding) && xid != s.xid
      then s.now else s.requestAt
    entropyIndex := s.entropyIndex + if c.retransmissionIdentifiers == .random then 1 else 0 }
  match s.phase, s.chosen, s.remembered, s.lease, s.informAddress with
  | .selecting, _, _, _, _ =>
      let n := { n with
        discoverSecs := if n.xid == s.xid then s.discoverSecs else elapsedSeconds n
        discoverDestination := 0xffffffff }
      scheduleRetry c r (emitClient c n .discover)
  | .requesting, some o, _, _, _ => scheduleRetry c r (emitClient c n (.select o))
  | .rebooting, _, some l, _, _ =>
      scheduleRetry c r (emitClient c n (.reboot l.configuration.address))
  | .renewing, _, _, some l, _ => scheduleRenewal (emitClient c n (.renew l)) l.t2
  | .rebinding, _, _, some l, _ => scheduleRenewal (emitClient c n (.rebind l)) l.expires
  | .informing, _, _, _, some a => scheduleRetry c r (emitClient c n (.inform a))
  | _, _, _, _, _ => { n with nextAt := none }

/-- RFC 2131 sections 3.1, 3.2 and 4.4.3: failure is bounded; the remembered
lease MAY be used only for its original unexpired lifetime, never after NAK. -/
def giveUpClient (c : ClientConfig) (r : Entropy) (s : ClientState) : ClientState :=
  if s.phase == .informing then
    { s with phase := .informed, nextAt := none, outputs := s.outputs ++ [.notice (.defaultsForInform
        (informDefaults c (s.informAddress.getD 0)))] }
  else match s.phase, s.remembered with
  | .rebooting, some l =>
      if c.rebootFallback && !(reached s.now l.expires) &&
          !s.rebootRejected then
        { s with phase := .bound, lease := some l, nextAt := none, outputs := s.outputs ++ [.notice (.initialized l.configuration)] }
      else restartClient r { s with outputs := s.outputs ++ [.notice .failedAndRestarting] }
  | _, _ => restartClient r { s with outputs := s.outputs ++ [.notice .failedAndRestarting] }

/-- RFC 2131 sections 3.1 and 4.4.5: an ordinary action can produce up to
three outputs and create a lease. Reserve three further slots for its T1
request, T2 request and expiry notice, so deadlines do not depend on a
consumer draining ordinary output. Retries cannot consume those slots. -/
abbrev ClientOutputRoom (c : ClientConfig) (s : ClientState) : Prop :=
  s.outputs.length + 6 ≤ c.outputCapacity

/-- RFC 2131 Figure 5: the only internal transitions at a due timer.
Expiry and conflict obligations cannot be declined by a policy argument. -/
inductive ClientTimer (c : ClientConfig) (r : Entropy) : ClientState → ClientState → Prop where
  | expire (s : ClientState) (l : Lease) :
      timerKind c s = some .expire → s.lease = some l →
      ClientTimer c r s (expireClient r s l)
  | candidateExpire (s : ClientState) : timerKind c s = some .candidateExpire →
      ClientTimer c r s (restartClient r s)
  | renew (s : ClientState) (l : Lease) :
      timerKind c s = some .renew → s.lease = some l →
      ClientTimer c r s (beginRenewal c r s l false)
  | rebind (s : ClientState) (l : Lease) :
      timerKind c s = some .rebind → s.lease = some l →
      ClientTimer c r s (beginRenewal c r s l true)
  | choose (s : ClientState) (o : Message) : timerKind c s = some .choose →
      o ∈ s.offers → o.serverId.isSome = true → acceptableOffer c o = true →
      ClientOutputRoom c s →
      ClientTimer c r s (chooseOffer c r s o)
  | rejectOffers (s : ClientState) : timerKind c s = some .choose →
      (∀ o ∈ s.offers, acceptableOffer c o = false) →
      ClientOutputRoom c s →
      ClientTimer c r s (retryClient c r { s with offers := [], chooseAt := none })
  | start (s : ClientState) : timerKind c s = some .start → ClientOutputRoom c s →
      ClientTimer c r s (startClient c r s)
  | retry (s : ClientState) : timerKind c s = some .retry → ClientOutputRoom c s →
      ClientTimer c r s (retryClient c r s)
  | giveUp (s : ClientState) : timerKind c s = some .giveUp → ClientOutputRoom c s →
      ClientTimer c r s (giveUpClient c r s)

/-- RFC 2131 sections 4.1 and 4.4.5: ordinary timers use ordinary room;
T1, T2 and expiry consume their reserved slots regardless of queue pressure.
The former full rule postponed mandatory renewal and rebinding. -/
inductive ClientPump (c : ClientConfig) (r : Entropy) : ClientState → ClientState → Prop where
  | done (s : ClientState) : timerKind c s = none → ClientPump c r s s
  | full (s : ClientState) : ¬ ClientOutputRoom c s →
      timerKind c s ≠ some .expire → timerKind c s ≠ some .candidateExpire →
      timerKind c s ≠ some .renew → timerKind c s ≠ some .rebind →
      ClientPump c r s s
  | step {s t u : ClientState} : ClientTimer c r s t → ClientPump c r t u → ClientPump c r s u

/-- RFC 2131 sections 4.1 and 4.4.5: observe the current clock before
processing due timers, with expiry taking priority. The former replay of
every elapsed millisecond required arbitrarily many historical sends in
one tick. Retransmission delays are sampled from the current send time;
elapsed time never stops when ordinary output is full. -/
inductive ClientAdvance (c : ClientConfig) (r : Entropy) : Nat → ClientState → ClientState → Prop where
  | current {ms : Nat} {s t : ClientState} : ClientPump c r { s with now := s.now + ms } t →
      ClientAdvance c r ms s t

/-- RFC 2131 sections 3.1, 3.2 and 4.4.5: a DHCPACK answers the outstanding
DHCPREQUEST when it gives the address the request named (section 3.1 step
4: "The 'yiaddr' field in the DHCPACK messages is filled in with the
selected network address"). Its server identifier is not compared with
the offer's or the lease's: "A server with multiple network address (e.g.,
a multi-homed host) MAY use any of its network addresses in outgoing DHCP
messages" (section 4.1). The protocol's rule is `Dhcp.ClientState.LeaseOf`. -/
def ackFor (s : ClientState) (m : Message) : Bool :=
  m.msgType == .ack &&
  (match s.phase with
   | .requesting => s.chosen.any (fun o => o.yiaddr == m.yiaddr)
   | .rebooting => s.remembered.any (fun l => l.configuration.address == m.yiaddr)
   | .renewing => s.lease.any (fun l => l.configuration.address == m.yiaddr)
   | .rebinding => s.lease.any (fun l => l.configuration.address == m.yiaddr)
   | _ => false)

/-- RFC 2131 Figure 5 and RFC 6842 section 3: only matching ACK/NAK replies
can affect a transaction; BOUND ignores all three server message types. -/
def actionable (c : ClientConfig) (s : ClientState) (m : Message) : Bool :=
  replyMatches c s m &&
  (if s.phase == .selecting then m.msgType == .offer && m.serverId.isSome && hostAddress m.yiaddr
   else if s.phase == .informing then m.msgType == .ack
   else if s.candidate.isSome then m.msgType == .nak
   else if s.phase == .requesting || s.phase == .rebooting ||
       s.phase == .renewing || s.phase == .rebinding then
     m.msgType == .nak || (ackFor s m && (leaseFrom s.requestAt m).isSome)
   else false)

/-- RFC 2131 section 4.4.1: store valid offers and start the configured
collection window at the first offer. Arrival never postpones the window. -/
def collectOffer (c : ClientConfig) (s : ClientState) (m : Message) : ClientState :=
  { s with offers := s.offers ++ [m], chooseAt := some (s.chooseAt.getD (s.now + c.collectMilliseconds)) }

/-- RFC 2131 sections 3.1, 3.2 and 4.4.5: NAK immediately withdraws use.
A reboot NAK invalidates saved-lease fallback until a fresh lease is
accepted through discovery. It does not permanently blacklist an address. -/
def nakClient (r : Entropy) (s : ClientState) : ClientState :=
  let stopped := s.lease.toList.map (fun l => ClientOutput.notice (.stopAddress l.configuration.address))
  restartClient r { s with
    rebootRejected := s.rebootRejected || s.phase == .rebooting
    previousAddress := s.lease.map (·.configuration.address)
    outputs := s.outputs ++ stopped }

/-- RFC 2131 section 4.4.5: fuzz missing default timer values using fresh
entropy, with a radius bounded by the strict timer gaps. Explicit server
timer values are already choices of the server and remain unchanged. -/
def fuzzLease (m : Message) (r : Entropy) (index : Nat) (l : Lease) : Lease :=
  match l.t1, l.t2, l.expires with
  | some t1, some t2, some ends =>
      let radius := min (t2 - t1) (ends - t2) / 4
      let fuzz := if radius == 0 then 0 else (r.bounded index (radius - 1)).val
      { l with
        t1 := some (t1 + if m.renewalTime.isNone then fuzz else 0)
        t2 := some (t2 + if m.rebindingTime.isNone then fuzz else 0) }
  | _, _, _ => l

/-- RFC 2131 sections 3.1 and 4.4.1: initial ACK waits for a final probe;
renewals retain the existing address and apply the ACK parameters immediately. -/
def acceptAck (c : ClientConfig) (r : Entropy) (s : ClientState) (m : Message) (l : Lease) : ClientState :=
  if reached s.now l.expires then
    match s.lease with
    | some old => expireClient r s old
    | none => restartClient r s
  else
    let l := fuzzLease m r s.entropyIndex { l with configuration := configured c m }
    let s := { s with
      entropyIndex := s.entropyIndex + 1
      outputs := s.outputs ++ vendorNotices c m }
    if s.phase == .requesting || s.phase == .rebooting then
      { s with candidate := some ⟨l⟩, nextAt := none, outputs := s.outputs ++ [.checkAddress l.configuration.address 0 c.hwAddr] }
    else { s with
      phase := .bound, lease := some l, candidate := none, nextAt := none
      rebootRejected := false, outputs := s.outputs ++ [.notice (.initialized l.configuration)] }

/-- RFC 2131 section 4.4.3: INFORM applies configuration to the existing
external address and never manufactures a lease from the ACK. -/
def informAck (c : ClientConfig) (s : ClientState) (m : Message) : ClientState :=
  { s with phase := .informed, nextAt := none, outputs := s.outputs ++ vendorNotices c m ++ [.notice (.initialized
      (configured c { m with yiaddr := s.informAddress.getD 0 }))] }

/-- RFC 2131 sections 3.1 and 4.4.1: actual probe outcomes. -/
inductive ProbeResult where
  | clear | inUse
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.1, 3.2 and 4.4.1: a clear checked address becomes
usable; announce it and report replacement of a previously expired address. -/
def bindClient (c : ClientConfig) (s : ClientState) (l : Lease) : ClientState :=
  let changed := match s.previousAddress with
    | some old => if old != l.configuration.address then
        [ClientOutput.notice (.addressChanged old l.configuration.address)] else []
    | none => []
  { s with phase := .bound, lease := some l, remembered := none, candidate := none, nextAt := none, chosen := none, offers := [], chooseAt := none, rebootRejected := false, outputs := s.outputs ++ [.notice (.initialized l.configuration), .announceAddress l.configuration.address c.hwAddr] ++ changed }

/-- RFC 2131 sections 3.1 and 4.4.1: DECLINE is mandatory after conflict,
then at least ten seconds plus startup jitter precede another DISCOVER. -/
def declineClient (c : ClientConfig) (r : Entropy) (s : ClientState) (l : Lease) : ClientState :=
  restartClient r (emitClient c s (.decline l)) 10000

/-- RFC 2131 sections 3.1, 3.2, 3.7, 4.4.3, 4.4.6: upper-layer commands. -/
inductive ClientCommand where
  | boot (remembered : Option Lease)
  | networkChanged
  | inform (address : IPv4)
  | renewEarly
  | release
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.2, 3.7: reboot verification reuses only the supplied
saved lease, with the same client identity configured for the interface. -/
def bootClient (r : Entropy) (s : ClientState) (saved : Option Lease) : ClientState :=
  let s := restartClient r { s with lastXid := none }
  match saved with
  | some l => if s.rebootRejected then s
      else { s with phase := .initReboot, remembered := some l, nextAt := some s.now }
  | none => s

/-- RFC 2131 section 4.4.3: start an INFORM transaction for an external
address, with the same randomized retransmission strategy as discovery. -/
def startInform (c : ClientConfig) (r : Entropy) (s : ClientState) (a : IPv4) : ClientState :=
  let n := newTransaction c r { s with phase := .informing, informAddress := some a, startedAt := s.now, knownTried := false }
  scheduleRetry c r (emitClient c n (.inform a))

/-- RFC 2131 sections 3.1 and 4.4.6: release ends the lease and is unicast
to the server identifier from the released address. The address stays in
`addresses` until that DHCPRELEASE is drained (or the lease expires). -/
def releaseClient (c : ClientConfig) (s : ClientState) (l : Lease) : ClientState :=
  let n := emitClient c s (.release l)
  { n with phase := .stopped, lease := none, remembered := none, candidate := none, nextAt := none, releasing := some l, outputs := n.outputs ++ [.notice (.stopAddress l.configuration.address)] }

/-- RFC 2131 section 4.4.6: a DHCPRELEASE for `a` waits in the queue. -/
def releaseQueued (s : ClientState) (a : IPv4) : Bool :=
  s.outputs.any fun o => match o with
    | .send x => x.message.msgType == .release && x.message.ciaddr == a
    | _ => false

/-- RFC 2131 sections 4.4.5 and 4.4.6, RFC 1122 section 3.2.1.3: the
addresses this client lets the host use now. The bound lease's address,
and a released address whose DHCPRELEASE is still queued and whose lease
has not expired. Candidates, remembered leases and INFORM addresses are
not in it: they are unchecked, unverified or not the client's to give. -/
def ClientState.addresses (s : ClientState) : List IPv4 :=
  (s.lease.toList ++ (s.releasing.filter fun l =>
      releaseQueued s l.configuration.address && !reached s.now l.expires).toList).map
    (·.configuration.address)

/-- RFC 2131 sections 4.1 and 4.4: accepted inputs after due timers run.
Every output in these transitions is constructed by the preceding functions. -/
inductive ClientInputStep (c : ClientConfig) (r : Entropy) :
    ClientState → Message → ClientState → Prop where
  | discard (s : ClientState) (m : Message) : actionable c s m = false → ClientInputStep c r s m s
  | offer (s : ClientState) (m : Message) : actionable c s m = true →
      s.phase = .selecting → ClientInputStep c r s m (collectOffer c s m)
  | inform (s : ClientState) (m : Message) : actionable c s m = true →
      s.phase = .informing → ClientInputStep c r s m (informAck c s m)
  | nak (s : ClientState) (m : Message) : actionable c s m = true →
      s.phase ≠ .selecting → s.phase ≠ .informing → m.msgType = .nak →
      ClientInputStep c r s m (nakClient r s)
  | ack (s : ClientState) (m : Message) (l : Lease) : actionable c s m = true →
      s.phase ≠ .selecting → s.phase ≠ .informing → m.msgType = .ack →
      leaseFrom s.requestAt m = some l → ClientInputStep c r s m (acceptAck c r s m l)

/-- RFC 2131 sections 4.1 and 4.4: queues are drained independently. -/
inductive ClientAction where
  | tick (elapsedMilliseconds : Nat)
  | receive (m : Message)
  | probe (address : IPv4) (result : ProbeResult)
  | command (command : ClientCommand)
  | drain
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.4: each drain returns the oldest output or none. -/
inductive ClientObservation where
  | consumed
  | blocked
  | busy
  | output (o : Option ClientOutput)
  deriving DecidableEq, Repr

/-- RFC 2131 sections 4.1 and 4.4.1: stop pulling UDP input before offer
or output storage fills. Due timers run first and can end collection;
input is then admitted in the resulting phase. The old output-unchecked
admission retained unlimited mandatory effects. This is not a wire refusal. -/
abbrev ClientRoom (c : ClientConfig) (s : ClientState) : Prop :=
  ClientOutputRoom c s ∧ (s.phase ≠ .selecting ∨ s.offers.length < c.offerCapacity)

/-- RFC 2131 sections 3.1 through 3.7 and 4.4: complete client transition.
An input at a deadline first processes that deadline, so expired leases
cannot be revived by receiving an ACK in front of a delayed tick. -/
inductive ClientOperation (c : ClientConfig) (r : Entropy) :
    ClientState → ClientAction → ClientObservation → ClientState → Prop where
  | tick {s t : ClientState} {ms : Nat} : ClientAdvance c r ms s t →
      ClientOperation c r s (.tick ms) .consumed t
  | receive {s t u : ClientState} {m : Message} : ClientPump c r s t →
      ClientRoom c t → ClientInputStep c r t m u →
      ClientOperation c r s (.receive m) .consumed u
  | fullReceive {s t : ClientState} {m : Message} : ClientPump c r s t →
      ¬ ClientRoom c t → ClientOperation c r s (.receive m) .blocked t
  | clear {s t : ClientState} {a : IPv4} {x : Candidate} : ClientPump c r s t →
      t.candidate = some x → x.lease.configuration.address = a → ClientOutputRoom c t →
      ClientOperation c r s (.probe a .clear) .consumed (bindClient c t x.lease)
  | conflict {s t : ClientState} {a : IPv4} {x : Candidate} : ClientPump c r s t →
      t.candidate = some x → x.lease.configuration.address = a → ClientOutputRoom c t →
      ClientOperation c r s (.probe a .inUse) .consumed (declineClient c r t x.lease)
  | fullProbe {s t : ClientState} {a : IPv4} {result : ProbeResult} {x : Candidate} :
      ClientPump c r s t → t.candidate = some x → x.lease.configuration.address = a →
      ¬ ClientOutputRoom c t → ClientOperation c r s (.probe a result) .blocked t
  | staleProbe {s t : ClientState} {a : IPv4} {result : ProbeResult} : ClientPump c r s t →
      (∀ x, t.candidate = some x → x.lease.configuration.address ≠ a) →
      ClientOperation c r s (.probe a result) .consumed t
  | boot {s t : ClientState} {saved : Option Lease} : ClientPump c r s t →
      t.phase = .stopped → ClientOutputRoom c t →
      ClientOperation c r s (.command (.boot saved)) .consumed (bootClient r t saved)
  | changed {s t : ClientState} : ClientPump c r s t →
      ClientOutputRoom c t →
      ClientOperation c r s (.command .networkChanged) .consumed
        (bootClient r { t with lease := none, outputs := t.outputs ++ (t.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) }
          t.lease)
  | inform {s t : ClientState} {a : IPv4} : ClientPump c r s t →
      t.phase = .stopped → a ≠ 0 → ClientOutputRoom c t →
      ClientOperation c r s (.command (.inform a)) .consumed (startInform c r t a)
  | early {s t : ClientState} {l : Lease} : ClientPump c r s t →
      t.phase = .bound → t.lease = some l → ClientOutputRoom c t →
      ClientOperation c r s (.command .renewEarly) .consumed (beginRenewal c r t l false)
  | release {s t : ClientState} {l : Lease} : ClientPump c r s t → t.lease = some l →
      ClientOutputRoom c t →
      ClientOperation c r s (.command .release) .consumed (releaseClient c t l)
  | busy {s t : ClientState} {command : ClientCommand} : ClientPump c r s t →
      ¬ ClientOutputRoom c t → ClientOperation c r s (.command command) .busy t
  | drainEmpty (s : ClientState) : s.outputs = [] →
      ClientOperation c r s .drain (.output none) s
  | drain (s : ClientState) (o : ClientOutput) (rest : List ClientOutput) : s.outputs = o :: rest →
      ClientOperation c r s .drain (.output (some o)) { s with outputs := rest }

/-- RFC 2131 sections 3.3, 4.1 and 4.4.5: each public operation runs newly
enabled timers while output has room; expiry is unconditional. The former
requirement to finish all historical sends before returning had no bounded
storage model. Delayed ACKs cannot revive expired leases. -/
inductive ClientTransition (c : ClientConfig) (r : Entropy) :
    ClientState → ClientAction → ClientObservation → ClientState → Prop where
  | step {s t u : ClientState} {action : ClientAction} {observation : ClientObservation} :
      ClientOperation c r s action observation t → ClientPump c r t u →
      ClientTransition c r s action observation u

/-- RFC 2131 sections 3 and 4: accepted finite executions begin empty,
use valid interface configuration, and follow every timer and input rule.
The entropy source is fixed for the whole execution. -/
inductive ClientRun (c : ClientConfig) (r : Entropy) :
    List ClientAction → List ClientObservation → ClientState → Prop where
  | nil : c.Sound → ClientRun c r [] [] {}
  | append {actions : List ClientAction} {observations : List ClientObservation}
      {s t : ClientState} {a : ClientAction} {o : ClientObservation} :
      ClientRun c r actions observations s → ClientTransition c r s a o t →
      ClientRun c r (actions ++ [a]) (observations ++ [o]) t

/-- RFC 2131 sections 4.1 and 4.4: a total implementation must take an
allowed transition for every enabled action at every reachable state, for
every entropy source. It cannot satisfy correctness by supplying an empty
set of possible executions. An action with no allowed transition (an
invalid command) is refused: it leaves the state unchanged. -/
def ClientCorrect (c : ClientConfig)
    (step : Entropy → ClientState → ClientAction → ClientObservation × ClientState) : Prop :=
  c.Sound ∧
  (∀ r actions observations state,
    ClientRun c r actions observations state →
    ∀ action, (∃ observation nextState, ClientTransition c r state action observation nextState) →
      ClientTransition c r state action (step r state action).1 (step r state action).2) ∧
  ∀ r actions observations state,
    ClientRun c r actions observations state →
    ∀ action, (¬ ∃ observation nextState, ClientTransition c r state action observation nextState) →
      (step r state action).2 = state

/-! ## Server allocation and persistent state -/

/-- RFC 2131 sections 4.2 and 4.3.1: administrative allocation domain.
`network` and `mask` describe the subnet, not an arbitrary validity verdict. -/
structure Pool where
  network : IPv4
  mask : IPv4
  addresses : List IPv4
  defaultLease : Duration
  maximumLease : Duration
  renewalTime : Option Duration := none
  rebindingTime : Option Duration := none
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.3.1: subnet comparison uses the configured mask. -/
def onSubnet (p : Pool) (a : IPv4) : Bool := a &&& p.mask == p.network &&& p.mask

/-- RFC 2131 sections 3.1, 3.3, 4.3.1, 4.3.4: expired and released records
are retained for address and initialization-parameter preference. -/
structure Binding where
  key : ClientKey
  address : IPv4
  pool : Nat
  committedAt : Nat
  expires : Option Nat
  /-- RFC 2131 sections 3.1 and 4.4.5; RFC 2132 sections 9.11 and 9.12:
  preserve the advertised intervals, which need not follow the longer
  committed lifetime allowed for clock drift. -/
  renewalTime : Option Duration := none
  rebindingTime : Option Duration := none
  active : Bool
  parameters : List Parameter
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.3.1: offers are provisional, never committed leases. -/
structure Offer where
  key : ClientKey
  address : IPv4
  pool : Nat
  heldUntil : Nat
  message : Message
  reserves : Bool
  deriving DecidableEq, Repr

/-- RFC 2131 section 3.1: ICMP checks precede an offer of a new address. -/
structure PendingOffer where
  request : Message
  interfaceAddress : IPv4
  directUnicastPossible : Bool
  pool : Nat
  address : IPv4
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.1, 4.3.1, 4.3.3 and 4.3.4. Persistence is an
observable ordering obligation, not an unconstrained mutable database input. -/
inductive ServerOutput where
  | send (s : Send)
  | persist (bindings : List Binding) (unavailable : List IPv4)
  | checkAddress (address : IPv4)
  | conflict (address : IPv4)
  | noAddress (key : ClientKey)
  | released (key : ClientKey) (address : IPv4)
  deriving DecidableEq, Repr

/-- RFC 2131 section 3.1: ACK waits for completion of the durable write,
not merely delivery of the write request to the storage consumer. -/
inductive StoragePhase where
  | ready | queued | waiting
  deriving DecidableEq, Repr

/-- RFC 2131 sections 4 and 4.3: server state separates persistent bindings
and unavailable addresses from volatile offers and outstanding checks. -/
structure ServerState where
  now : Nat := 0
  entropyIndex : Nat := 0
  bindings : List Binding := []
  unavailable : List IPv4 := []
  offers : List Offer := []
  checks : List PendingOffer := []
  outputs : List ServerOutput := []
  storage : StoragePhase := .ready
  afterStored : List ServerOutput := []
  deriving DecidableEq, Repr

/-- RFC 2131 sections 4.1 through 4.3.1: explicit administrative inputs.
`relayPools` permits an intentionally different subnet from the relay's own
subnet. Unknown vendor classes simply have no matching class parameters. -/
structure ServerConfig where
  addresses : List IPv4
  pools : List Pool
  interfacePools : List (IPv4 × Nat)
  relayPools : List (IPv4 × Nat)
  reachableIdentifiers : List (Nat × List IPv4)
  registeredClients : Option (List ClientKey)
  addressOverrides : List (ClientKey × IPv4)
  probesDisabled : List Nat
  renewalAuthority : List Nat
  offerMilliseconds : Nat
  holdOffers : Bool := true
  honorRequestedLease : Bool := true
  clientLeaseDurations : List (ClientKey × Duration) := []
  explicitDefaults : List Parameter
  /-- Actual recognition of Host Requirements parameters, fixed for the
  run, rather than a per-reply choice to omit a known default. -/
  recognizesHostParameter : UInt8 → Bool
  hostContext : DhcpHostDefaults.Context := {}
  clientParameters : List (ClientKey × List Parameter)
  classParameters : List (Bytes × List Parameter)
  subnetParameters : List (Nat × List Parameter)
  bootServer : IPv4 := 0
  serverName : Bytes := []
  bootFile : Bytes := []
  /-- RFC 2131 sections 4.1 and 4.3: local output storage, including the
  response reserved behind a durable write. The old receive contract
  consumed unlimited datagrams without any output drain. UDP owns packet
  buffering and loss; a full engine leaves the next input with its caller.
  This does not change any reply required for a consumed datagram. -/
  outputCapacity : Nat := 64
  /-- RFC 2131 sections 3.1, 4.1 and 4.3.1: bounded provisional records,
  including offers that do not reserve their address. They consume local
  storage until their hold expires or the client chooses a server. The
  former rule retained another record for every client key until timeout
  even when every send was drained. A server may decline to answer a
  DISCOVER, so a full table consumes it without an offer; the client
  retransmits. A client that already has an offer replaces its own. -/
  offerCapacity : Nat := 64

/-- RFC 2131 section 4.3.1: server defaults come from the same catalog as
the wire contract, filtered only by the server's actual recognition. -/
def ServerConfig.hostDefaults (c : ServerConfig) (pool : Nat) : List Parameter :=
  match c.pools[pool]? with
  | some p =>
    (catalogParameters (DhcpHostDefaults.subnetDefault c.hostContext p.network p.mask)).filter
      (fun p => c.recognizesHostParameter p.code)
  | none => []

/-- RFC 2131 sections 4.1, 4.2 and 4.3.1: configured identifiers are own,
known-reachable addresses, and pool addresses really belong to their subnet. -/
def ServerConfig.Sound (c : ServerConfig) : Prop :=
  2 ≤ c.outputCapacity ∧ 0 < c.offerMilliseconds ∧ c.addresses ≠ [] ∧
  (∀ p ∈ c.pools, ∀ a ∈ p.addresses, a ≠ 0 ∧ onSubnet p a = true) ∧
  (∀ p ∈ c.pools, durLe p.defaultLease p.maximumLease ∧
    (∀ n, p.defaultLease = .seconds n → 0 < n) ∧
    (∀ n, p.maximumLease = .seconds n → 0 < n)) ∧
  (∀ entry ∈ c.clientLeaseDurations, ∀ n, entry.2 = .seconds n → 0 < n) ∧
  (∀ entry ∈ c.interfacePools ++ c.relayPools, entry.2 < c.pools.length) ∧
  (∀ entry ∈ c.reachableIdentifiers, entry.2 ≠ [] ∧
    ∀ a ∈ entry.2, a ∈ c.addresses) ∧
  (∀ i, i < c.pools.length → ∃ «as», (i, «as») ∈ c.reachableIdentifiers) ∧
  (∀ p ∈ c.explicitDefaults, configurationCode p.code = true) ∧
  (∀ p ∈ c.explicitDefaults ++ c.clientParameters.flatMap (·.2) ++
      c.classParameters.flatMap (·.2) ++ c.subnetParameters.flatMap (·.2),
    configurationCode p.code = true → p.Valid)

/-- RFC 2131 sections 4.1 and 4.3.1: lower-layer packet context. The actual
receiving interface address determines a direct client's subnet. -/
structure Received where
  message : Message
  interfaceAddress : IPv4
  /-- RFC 2131 section 4.1: actual lower-layer hardware-unicast capability. -/
  directUnicastPossible : Bool := true
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.4 and 4.3.5: an INFORM client already has its
address, so locate its configured subnet through ciaddr independently of
relay allocation configuration. No address need be available to lend.
For allocation messages, section 4.3.1 uses the interface or relay. -/
def receivePool (c : ServerConfig) (r : Received) : Option Nat :=
  if r.message.msgType == .inform && r.message.ciaddr != 0 then
    ((c.pools.zipIdx).find? (fun entry => onSubnet entry.1 r.message.ciaddr)).map (·.2)
  else
    let table := if r.message.giaddr == 0 then c.interfacePools else c.relayPools
    let address := if r.message.giaddr == 0 then r.interfaceAddress else r.message.giaddr
    (table.find? (fun x => x.1 == address)).map (·.2)

/-- RFC 2131 section 4.2 administrative filtering is explicitly configured
registration data, and only suppresses DISCOVER and REQUEST replies. -/
def registered (c : ServerConfig) (m : Message) : Bool :=
  match c.registeredClients with
  | none => true
  | some clients => clients.contains (clientKey m)

/-- RFC 2131 sections 3.3 and 4.3.1: expired leases cease allocation but
remain remembered, and timed-out provisional holds are removed. -/
def serverTick (s : ServerState) (milliseconds : Nat) : ServerState :=
  let now := s.now + milliseconds
  { s with now, bindings := s.bindings.map (fun b =>
      if reached now b.expires then { b with active := false } else b), offers := s.offers.filter (fun o => now < o.heldUntil) }

/-- RFC 2131 section 4.2: identify a client's stored binding by exact key. -/
def bindingFor (s : ServerState) (key : ClientKey) : Option Binding :=
  s.bindings.find? (fun b => b.key == key)

/-- RFC 2131 sections 4.1 and 4.3.1: a retransmission replaces its own
offer even when no new provisional record is available. -/
def OfferRoom (c : ServerConfig) (s : ServerState) (m : Message) : Prop :=
  (∃ o ∈ s.offers, o.key = clientKey m) ∨ s.offers.length < c.offerCapacity

/-- RFC 2131 sections 3.1 and 4.3.1: quarantined, committed elsewhere and
provisionally offered addresses cannot be allocated to another client. -/
def available (s : ServerState) (key : ClientKey) (a : IPv4) : Bool :=
  !s.unavailable.contains a &&
  !(s.bindings.any (fun b => b.active && b.address == a && b.key != key)) &&
  !(s.offers.any (fun o => o.reserves && s.now < o.heldUntil && o.address == a && o.key != key)) &&
  !(s.checks.any (fun o => o.address == a && clientKey o.request != key))

/-- RFC 2131 section 4.3.1: current, previous, requested, then pool address.
An administrator's explicit assignment is the documented MAY override. -/
def offerAddresses (c : ServerConfig) (s : ServerState) (m : Message) (pool : Nat) : List IPv4 :=
  match c.pools[pool]? with
  | none => []
  | some p =>
    let key := clientKey m
    let usable := fun a => p.addresses.contains a && available s key a
    let overrides := (c.addressOverrides.filter (fun x => x.1 == key)).map (·.2)
    let remembered := ((bindingFor s key).filter (fun b => b.pool == pool)).toList.map (·.address)
    let old := remembered.filter usable
    let wanted := m.requestedIp.toList.filter usable
    if !overrides.isEmpty then overrides.filter usable
    else if !old.isEmpty then old
    else if !wanted.isEmpty then wanted
    else p.addresses.filter usable

/-- RFC 2131 section 3.3: remaining advertised duration never extends an
existing expiration simply because the client sent another DISCOVER. -/
def remaining (now : Nat) (expires : Option Nat) : Duration :=
  match expires with
  | none => .infinity
  | some t => .seconds ((t - now) / 1000)

/-- RFC 2131 sections 4.2 and 4.3.1: the local lease policy may honor a
requested duration or substitute the client's configured duration/default. -/
def policyDuration (c : ServerConfig) (m : Message) (p : Pool) : Duration :=
  match (c.clientLeaseDurations.find? (fun x => x.1 == clientKey m)).map (·.2) with
  | some configured => configured
  | none => match m.leaseTime with
    | none => p.defaultLease
    | some wanted => if !c.honorRequestedLease || wanted = .seconds 0 then p.defaultLease
        else if durLe wanted p.maximumLease then wanted else p.maximumLease

/-- RFC 2131 section 4.3.1: default, current remaining, or administratively
bounded requested lease. Only DISCOVER needs an explicit extension request. -/
def offerDuration (c : ServerConfig) (s : ServerState) (m : Message) (pool : Nat) : Duration :=
  match c.pools[pool]? with
  | none => .seconds 0
  | some p => match m.leaseTime with
    | some _ => policyDuration c m p
    | none => match bindingFor s (clientKey m) with
      | some b => if b.active then remaining s.now b.expires else policyDuration c m p
      | none => policyDuration c m p

/-- RFC 2131 section 4.3.1: append new option values without overriding an
earlier rule, preserving the stipulated rule order. -/
def firstParameters (prior next : List Parameter) : List Parameter :=
  next.foldl (fun ps p => if ps.any (fun q => q.code == p.code) then ps else ps ++ [p]) prior

/-- RFC 2131 section 4.3.1: parameters from a matching administrative entry. -/
def lookupParameters {α : Type} [BEq α] (table : List (α × List Parameter))
    (key : α) : List Parameter := (table.find? (fun x => x.1 == key)).map (·.2) |>.getD []

/-- RFC 2131 section 4.3.1 and RFC 2132 sections 8.4 and 9.13:
requested defaults first, then existing nondefault values, client, exact
class, subnet. A requested option with neither explicit nor Host Requirements
default MUST NOT be supplied by a later rule. Unknown vendor input is ignored. -/
def selectParameters (c : ServerConfig) (existing : List Parameter)
    (m : Message) (pool : Nat) : List Parameter :=
  let requested := m.prl.getD []
  let requestedValues := requested.filterMap (fun code =>
    (c.explicitDefaults.find? (fun p => p.code == code)).orElse
      (fun _ => (c.hostDefaults pool).find? (fun p => p.code == code)))
  let existing := existing.filter (fun p =>
    !((c.hostDefaults pool).any (fun d => d == p)))
  let classValues := m.vendorClass.toList.flatMap (lookupParameters c.classParameters)
  let ps := [existing, lookupParameters c.clientParameters (clientKey m), classValues, lookupParameters c.subnetParameters pool].foldl firstParameters []
  let unrequested := ps.filter (fun p => !requested.contains p.code)
  (firstParameters (firstParameters [] requestedValues) unrequested).filter (fun p => configurationCode p.code)

/-- RFC 2131 section 4.3.1: a recognized requested default wins over the
old binding; a requested parameter with no default stays absent despite
the binding; a subnet-dependent default uses the client's own subnet. -/
example (c : ServerConfig) :
    selectParameters
      { c with
        explicitDefaults := []
        recognizesHostParameter := fun _ => true
        hostContext := {}
        clientParameters := []
        classParameters := []
        subnetParameters := []
        pools := [{
          network := 0xc0000200
          mask := 0xffffff00
          addresses := []
          defaultLease := .infinity
          maximumLease := .infinity }] }
      [⟨19, .flag true⟩, ⟨22, .u16 1500⟩]
      { msgType := .inform, htype := 1, hwAddr := [], xid := 0, prl := some [19, 22, 28] } 0 =
      [⟨19, .flag false⟩, ⟨28, .addr 0xc00002ff⟩] := by
  rfl

/-- RFC 2132 sections 3 through 9: encoded payload length of a validated
configuration value; framing and overload remain protocol-layer work. -/
def valueLength : Value → Nat
  | .addr _ | .i32 _ | .u32 _ => 4
  | .addrs «as» => 4 * «as».length
  | .addrPairs ps => 8 * ps.length
  | .u16 _ => 2
  | .u8 _ | .flag _ | .nodeType _ => 1
  | .text s => max 1 s.length
  | .opaque s => s.length
  | .u16s ns => 2 * ns.length

/-- RFC 2131 section 4.1 and RFC 2132 section 9: projected option lengths,
including mandatory behavioral control options, without encoding bytes. -/
def optionLengths (m : Message) : List (UInt8 × Nat) :=
  [(53, 1)] ++ m.serverId.toList.map (fun _ => (54, 4)) ++
  m.leaseTime.toList.map (fun _ => (51, 4)) ++
  m.renewalTime.toList.map (fun _ => (58, 4)) ++
  m.rebindingTime.toList.map (fun _ => (59, 4)) ++
  m.clientId.toList.map (fun b => (61, b.length)) ++
  m.vendorClass.toList.map (fun b => (60, b.length)) ++
  m.diagnostic.toList.map (fun b => (56, b.length)) ++
  m.parameters.map (fun p => (p.code, valueLength p.value))

/-- RFC 2131 section 4.1: option placement witnesses physical capacity,
including optional overloaded file and sname fields. Each pair is an option
fragment's code and payload length; protocol concatenation preserves its value. -/
structure Placement where
  options : List (UInt8 × Nat)
  file : List (UInt8 × Nat)
  sname : List (UInt8 × Nat)
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.1: TLV size, excluding one end marker per field. -/
def fieldLength (fragments : List (UInt8 × Nat)) : Nat :=
  (fragments.map (fun x => 2 + x.2)).sum

/-- RFC 2131 section 4.1 and RFC 2132 section 9.10: complete capacity test,
not a caller's free `fits` bit. A witness must place exactly all options,
respect fragment limits and overload capacities, and fit the IP-size limit.
The codec must realize such a placement with conforming byte encodings. -/
def Fits (m : Message) (maximumIpSize : Nat) : Prop :=
  ∃ p : Placement, let all := p.options ++ p.file ++ p.sname
    (∀ x ∈ all, x.2 ≤ 255 ∧ (optionLengths m).any (fun y => y.1 == x.1) = true) ∧
    (∀ o ∈ optionLengths m, ((all.filter (fun x => x.1 == o.1)).map Prod.snd).sum = o.2) ∧
    (∀ o ∈ optionLengths m, all.any (fun x => x.1 == o.1) = true) ∧
    (p.file = [] ∨ (m.bootFile = [] ∧ fieldLength p.file + 1 ≤ 128)) ∧
    (p.sname = [] ∨ (m.serverName = [] ∧ fieldLength p.sname + 1 ≤ 64)) ∧
    28 + 240 + fieldLength p.options + 1 +
      (if p.file.isEmpty && p.sname.isEmpty then 0 else 3) ≤ maximumIpSize

/-- RFC 2132 sections 3.3 and 9.8: subnet mask precedes router option;
requested parameters otherwise retain their requested order. -/
def optionOrder (ps : List Parameter) : List Parameter :=
  if ps.any (fun p => p.code == 3) then
    ps.filter (fun p => p.code == 1) ++ ps.filter (fun p => p.code != 1)
  else ps

/-- `optionOrder` only reorders. -/
theorem optionOrder_perm (ps : List Parameter) : (optionOrder ps).Perm ps := by
  unfold optionOrder
  split
  · exact List.filter_append_perm (fun p => p.code == 1) ps
  · exact .refl ps

/-- RFC 2131 section 4.3.1, RFC 2132 sections 3.3 and 9.8: a candidate
packing takes a sublist of the selected values, so no duplicates and the
client's requested order, and then puts the subnet mask first only when
the router option is among the options it took (Astra 2307 DHCP-H2).
Ordering the whole selection first would force the mask ahead of an
earlier-requested option even when the router does not fit and so is not
in the reply, where section 9.8 asks for the requested order. -/
def Subselection (wanted chosen : List Parameter) : Prop :=
  ∃ raw, raw.Sublist wanted ∧ chosen = optionOrder raw

theorem Subselection.length_le {wanted chosen : List Parameter}
    (h : Subselection wanted chosen) : chosen.length ≤ wanted.length := by
  obtain ⟨raw, hs, rfl⟩ := h
  exact (optionOrder_perm raw).length_eq ▸ hs.length_le

theorem Subselection.of_nil {chosen : List Parameter} (h : Subselection [] chosen) :
    chosen = [] := by
  obtain ⟨raw, hs, rfl⟩ := h
  rw [List.sublist_nil.mp hs]
  rfl

theorem Subselection.nil (wanted : List Parameter) : Subselection wanted [] :=
  ⟨[], List.nil_sublist _, rfl⟩

/-- A selection kept whole: the codes are those of `wanted`, ordered. -/
theorem Subselection.whole (wanted : List Parameter) :
    Subselection wanted (optionOrder wanted) :=
  ⟨wanted, .refl _, rfl⟩

section SubselectionExample

private def forwardParam : Parameter := ⟨19, .flag true⟩
private def maskParam : Parameter := ⟨1, .addr 0xffffff00⟩
private def routerParam : Parameter := ⟨3, .addrs [0xc0000201]⟩

/-- With the router in the reply, the mask goes first. -/
example : optionOrder [forwardParam, maskParam, routerParam] =
    [maskParam, forwardParam, routerParam] := by decide

/-- Without the router, the requested order stays, and it is a
subselection of the three. -/
example : Subselection [forwardParam, maskParam, routerParam] [forwardParam, maskParam] :=
  ⟨[forwardParam, maskParam], by decide, by decide⟩

/-- The mask-first order of the whole selection, which the former
definition forced, is not the only choice any more. -/
example : ¬ [forwardParam, maskParam].Sublist
    (optionOrder [forwardParam, maskParam, routerParam]) := by decide

end SubselectionExample

/-- RFC 2131 section 4.3.1 and RFC 2132 section 9.8: maximize requested
parameters, then remaining required parameters. Optional diagnostics may be
dropped rather than crowding required parameters out. -/
def Packed (wanted : List Parameter) (request base reply : Message) : Prop :=
  reply = { base with parameters := reply.parameters, diagnostic := reply.diagnostic, serverName := reply.serverName, bootFile := reply.bootFile } ∧
  (reply.serverName = base.serverName ∨ reply.serverName = []) ∧
  (reply.bootFile = base.bootFile ∨ reply.bootFile = []) ∧
  Subselection wanted reply.parameters ∧
  (reply.diagnostic = base.diagnostic ∨ reply.diagnostic = none) ∧
  Fits reply (request.maximumSize.map UInt16.toNat |>.getD 576) ∧
  ∀ other : Message, other = { base with parameters := other.parameters, diagnostic := other.diagnostic, serverName := other.serverName, bootFile := other.bootFile } →
    (other.serverName = base.serverName ∨ other.serverName = []) →
    (other.bootFile = base.bootFile ∨ other.bootFile = []) →
    Subselection wanted other.parameters →
    (other.diagnostic = base.diagnostic ∨ other.diagnostic = none) →
    Fits other (request.maximumSize.map UInt16.toNat |>.getD 576) →
    let count := fun ps => (ps.filter (fun p => (request.prl.getD []).contains p.code)).length
    count other.parameters ≤ count reply.parameters ∧
    (count other.parameters = count reply.parameters → other.parameters.length ≤ reply.parameters.length)

/-- RFC 2131 section 4.1: select only an own reachable server identifier.
The receiving interface is preferred if it is among those known reachable. -/
def serverIdentifiers (c : ServerConfig) (pool : Nat) (r : Received) : List IPv4 :=
  let «as» := (c.reachableIdentifiers.find? (fun x => x.1 == pool)).map (·.2) |>.getD []
  if «as».contains r.interfaceAddress then [r.interfaceAddress] else «as»

/-- RFC 2131 section 4.4.5: server timer defaults in seconds, with a small
entropy-driven fuzz for sufficiently long finite leases, preserving order.
An infinite lease keeps the configured timers only when `leaseFrom`
accepts them (both absent, or T1 before a finite T2), else carries none. -/
def serverTimers (duration : Duration) (configuredT1 configuredT2 : Option Duration)
    (word : UInt32) : Option Duration × Option Duration :=
  match duration with
  | .infinity =>
    let a := relativeTimer .infinity configuredT1 1 2
    let b := relativeTimer .infinity configuredT2 7 8
    if (a.isNone && b.isNone) || (ltT a b && ltT b none) then (configuredT1, configuredT2)
    else (none, none)
  | .seconds n =>
    let fuzz := if n < 16 then 0 else word.toNat % (max (n / 16) 1)
    if n < 3 then (none, none)
    else
      let preferred := (configuredT1.getD (.seconds (n / 2 + fuzz)),
        configuredT2.getD (.seconds (7 * n / 8 + fuzz)))
      let first := relativeTimer duration (some preferred.1) 1 2
      let second := relativeTimer duration (some preferred.2) 7 8
      if ltT first second && ltT second (deadline 0 duration) then
        (some preferred.1, some preferred.2)
      else (some (.seconds (n / 2 + fuzz)), some (.seconds (7 * n / 8 + fuzz)))

/-- RFC 2131 Table 3, sections 3.4, 4.3.5, RFC 6842 section 3:
reply constants, copied transaction, hardware and relay identity. -/
def replyBase (c : ServerConfig) (request : Message) (kind : MessageType)
    (server : IPv4) : Message :=
  { msgType := kind, htype := request.htype, hwAddr := request.hwAddr, xid := request.xid, broadcast := request.broadcast, giaddr := request.giaddr, ciaddr := if kind == .ack && request.msgType == .request then request.ciaddr else 0, serverId := some server, clientId := request.clientId, siaddr := if kind == .nak then 0 else c.bootServer, serverName := if kind == .nak then [] else c.serverName, bootFile := if kind == .nak then [] else c.bootFile, diagnostic := some (if kind == .nak then [78, 65, 75] else [79, 75]) }

/-- RFC 2131 sections 4.1, 4.3.2 and 4.3.5: exact relay, broadcast and
direct hardware delivery. A local NAK is always limited broadcast. The
INFORM-specific direct unicast rule in sections 3.4 and 4.3.5 overrides
the general relay rule, including when giaddr is nonzero. -/
def serverDestination (request reply : Message) : Dest :=
  if request.msgType == .inform then
    ⟨reply.serverId, request.ciaddr, 68, false, none⟩
  else if request.giaddr != 0 then ⟨reply.serverId, request.giaddr, 67, false, none⟩
  else if reply.msgType == .nak then ⟨reply.serverId, 0xffffffff, 68, true, none⟩
  else if request.ciaddr != 0 then ⟨reply.serverId, request.ciaddr, 68, false, none⟩
  else if request.broadcast then ⟨reply.serverId, 0xffffffff, 68, true, none⟩
  else ⟨reply.serverId, reply.yiaddr, 68, false, some request.hwAddr⟩

/-- RFC 2131 section 4.1: conforming server responses use a reachable own
identifier and a permitted transport route; unicast failure permits broadcast. -/
def ReplyRoute (request reply : Message) (directUnicastPossible : Bool) (dest : Dest) : Prop :=
  (dest = serverDestination request reply ∧
    (request.giaddr = 0 → request.ciaddr = 0 → request.broadcast = false →
      reply.msgType ≠ .nak → request.msgType ≠ .inform → directUnicastPossible = true)) ∨
  (directUnicastPossible = false ∧ request.giaddr = 0 ∧ request.ciaddr = 0 ∧
    request.broadcast = false ∧ reply.msgType ≠ .nak ∧ request.msgType ≠ .inform ∧
    dest = ⟨reply.serverId, 0xffffffff, 68, true, none⟩)

/-- RFC 2131 section 4.3.5: even a relayed INFORM has exactly the direct
client route, independently of the broadcast bit and unconfigured-unicast
capability. -/
theorem informRoute (request reply : Message) (capability : Bool) (dest : Dest)
    (h : request.msgType = .inform) :
    ReplyRoute request reply capability dest ↔
      dest = ⟨reply.serverId, request.ciaddr, 68, false, none⟩ := by
  simp [ReplyRoute, serverDestination, h]

/-- RFC 2131 sections 3.1 and 4.3.1: emit an offer and hold its address
without committing a lease, using the configured hold timeout. -/
def recordOffer (c : ServerConfig) (s : ServerState) (request reply : Message)
    (pool : Nat) (dest : Dest) : ServerState :=
  { s with entropyIndex := s.entropyIndex + 1, offers := { key := clientKey request, address := reply.yiaddr, pool, heldUntil := s.now + c.offerMilliseconds, message := reply, reserves := c.holdOffers } ::
      s.offers.filter (fun o => o.key != clientKey request), checks := s.checks.filter (fun x => clientKey x.request != clientKey request), outputs := s.outputs ++ [.send ⟨reply, dest⟩] }

/-- RFC 2131 sections 3.1 and 4.3.2: commit persists before ACK; local
database duration may be longer than the advertised lease to tolerate drift.
Sections 4.3.1 and 4.3.4 retain previous initialization parameters for possible
reuse, not an unlimited history after their address is assigned elsewhere.
Retain a previous record until its address or client key is reassigned. The
former key-only replacement accumulated an inactive record for every new
client of one address. Availability excludes removing another live lease.
The address pool is the only limit on allocation: records created from
the network never exceed one per configured address, so no separate record
budget refuses a client while an address is free. The binding expires at
`expires`, the absolute time the ACK rule chose (`ackExpiry`): a new
deadline, or the existing binding's own expiry when the server does not
extend it (sections 3.3 and 4.3.2), never one rounded to the advertised
seconds. -/
def commitBinding (s : ServerState) (request reply : Message) (pool : Nat)
    (expires : Option Nat) (dest : Dest) : ServerState :=
  let b : Binding := { key := clientKey request, address := reply.yiaddr, pool, committedAt := s.now, expires, renewalTime := reply.renewalTime, rebindingTime := reply.rebindingTime, active := true, parameters := reply.parameters }
  let bindings := b :: s.bindings.filter (fun old => old.key != b.key && old.address != b.address)
  { s with bindings, entropyIndex := s.entropyIndex + 1, offers := s.offers.filter (fun o => o.key != b.key), checks := s.checks.filter (fun o => clientKey o.request != b.key), storage := .queued, afterStored := [.send ⟨reply, dest⟩], outputs := s.outputs ++ [.persist bindings s.unavailable] }

/-- RFC 2131 sections 3.1 and 4.3.3: conflicts quarantine the address and
terminate offers and checks using it. A DECLINE may close only its own
matching binding; a server probe never revokes a client's committed lease.
Restored off-pool bindings also name addresses whose mark must persist. -/
def quarantine (s : ServerState) (address : IPv4)
    (catalog : List IPv4 := [address]) (client : Option ClientKey := none) : ServerState :=
  let unavailable := if (catalog.contains address || s.bindings.any (fun b => b.address == address)) && !s.unavailable.contains address then address :: s.unavailable
    else s.unavailable
  let bindings := match client with
    | none => s.bindings
    | some key => s.bindings.map (fun b =>
        if b.address == address && b.key == key then { b with active := false } else b)
  { s with unavailable, bindings, offers := s.offers.filter (fun o => o.address != address), checks := s.checks.filter (fun o => o.address != address), storage := .queued, afterStored := [.conflict address], outputs := s.outputs ++ [.persist bindings unavailable] }

/-- RFC 2131 section 4.3.4: release changes only the matching lease; keep
initialization parameters for later address preference. -/
def serverRelease (s : ServerState) (m : Message) : ServerState :=
  let bindings := s.bindings.map (fun b =>
    if b.key == clientKey m && b.address == m.ciaddr then { b with active := false } else b)
  { s with bindings, offers := s.offers.filter (fun o => o.key != clientKey m), checks := s.checks.filter (fun o => clientKey o.request != clientKey m), storage := .queued, afterStored := [.released (clientKey m) m.ciaddr], outputs := s.outputs ++ [.persist bindings s.unavailable] }

/-- RFC 2131 section 4.3.2, Table 4: classify valid REQUEST behavior using
the semantic fields, never a caller-provided phase label. -/
inductive RequestKind where
  | selecting (server : IPv4) (address : IPv4)
  | rebooting (address : IPv4)
  | extending (address : IPv4)
  deriving DecidableEq, Repr

/-- RFC 2131 section 4.3.2: invalid combinations cannot modify a lease. -/
def requestKind (m : Message) : Option RequestKind :=
  if m.msgType != .request then none else
  match m.serverId, m.requestedIp with
  | some server, some a => if m.ciaddr == 0 then some (.selecting server a) else none
  | none, some a => if m.ciaddr == 0 then some (.rebooting a) else none
  | none, none => if m.ciaddr != 0 then some (.extending m.ciaddr) else none
  | _, _ => none

/-- RFC 2131 section 4.3.2: own address aliases all identify the server;
selection of a different server withdraws this server's provisional offer. -/
def selectedOther (c : ServerConfig) (m : Message) : Bool :=
  match requestKind m with
  | some (.selecting server _) => !c.addresses.contains server
  | _ => false

/-- RFC 2131 sections 3.1, 3.2 and 4.3.2: positive ACK eligibility.
Unknown correct-network INIT-REBOOT is not eligible, and no administrative
registration or lease policy can turn it into an allocation request. -/
def mayAcknowledge (c : ServerConfig) (s : ServerState) (m : Message) (pool : Nat) : Bool :=
  match c.pools[pool]?, requestKind m with
  | some p, some (.selecting server a) =>
      c.addresses.contains server && p.addresses.contains a && available s (clientKey m) a
  | some p, some (.rebooting a) =>
      onSubnet p a && available s (clientKey m) a &&
      (bindingFor s (clientKey m)).any (fun b => b.pool == pool && b.address == a)
  | some p, some (.extending a) =>
      let existing := (bindingFor s (clientKey m)).any (fun b =>
        b.active && b.address == a && b.pool == pool)
      onSubnet p a && available s (clientKey m) a &&
        ((c.renewalAuthority.contains pool && p.addresses.contains a) || existing)
  | _, _ => false

/-- RFC 2131 sections 3.2 and 4.3.2: negative response requires coherent
information; a client unknown on its correct subnet MUST remain silent. -/
def shouldNak (c : ServerConfig) (s : ServerState) (m : Message) (pool : Nat) : Bool :=
  match c.pools[pool]?, requestKind m with
  | some _, some (.selecting server _) => c.addresses.contains server && !mayAcknowledge c s m pool
  | some p, some (.rebooting a) =>
      !onSubnet p a || ((bindingFor s (clientKey m)).any (fun b =>
        (b.active || c.renewalAuthority.contains b.pool) && !mayAcknowledge c s m pool))
  | some p, some (.extending a) =>
      c.renewalAuthority.contains pool && (!onSubnet p a ||
        (bindingFor s (clientKey m)).any (fun b => b.address != a))
  | _, _ => false

/-- RFC 2131 section 3.1: the configuration parameters of a DHCPACK
should not conflict with those of the DHCPOFFER the client accepts. `p`
agrees with every held offer of `offers` the request selects (the offer
for its client key, from the server it names, of the address it
requests): no parameter of that offer has `p`'s code and another value.
The selection alone can differ from the offer, since a DHCPREQUEST may
carry another parameter request list or vendor class than its DISCOVER;
a parameter that would contradict the offer is left out. -/
def offerAgrees (offers : List Offer) (request : Message) (p : Parameter) : Bool :=
  offers.all (fun o =>
    !(request.serverId == o.message.serverId && request.requestedIp == some o.address &&
      o.key == clientKey request) ||
    o.message.parameters.all (fun prior => prior.code != p.code || prior.value == p.value))

/-- RFC 2131 sections 3.1, 4.3.1 and 4.4.5: a lease reply advertises
coherent timers, selected parameters that agree with the offer the request
accepts, and an offered or requested address. -/
def LeaseReply (c : ServerConfig) (s : ServerState) (r : Received) (pool : Nat)
    (address : IPv4) (kind : MessageType) (duration : Duration)
    (word : UInt32) (reply : Message) : Prop :=
  ∃ server ∈ serverIdentifiers c pool r,
    let times := serverTimers duration ((c.pools[pool]?).bind (·.renewalTime))
      ((c.pools[pool]?).bind (·.rebindingTime)) word
    let base := { replyBase c r.message kind server with yiaddr := address, leaseTime := some duration, renewalTime := times.1, rebindingTime := times.2 }
    let existing := (bindingFor s (clientKey r.message)).map (·.parameters) |>.getD []
    let wanted := (selectParameters c existing r.message pool).filter
      (offerAgrees s.offers r.message)
    Packed wanted r.message base reply ∧ (leaseFrom s.now reply).isSome = true

/-- RFC 2131 sections 4.3.1 and 4.3.2: address requested by each state. -/
def requestAddress (m : Message) : IPv4 :=
  match requestKind m with
  | some (.selecting _ a) | some (.rebooting a) | some (.extending a) => a
  | none => 0

/-- RFC 2131 sections 3.3, 4.3.1 and 4.3.2: extension lease choice obeys
configured policy; no-extension MAY retains the existing expiration. -/
def AckDuration (c : ServerConfig) (s : ServerState) (m : Message) (pool : Nat)
    (advertised committed : Duration) : Prop :=
  durLe advertised committed ∧
  (∀ a, requestKind m = some (.extending a) → pool ∉ c.renewalAuthority →
    ∃ b, bindingFor s (clientKey m) = some b ∧ b.active = true ∧
      b.address = a ∧ committed = remaining s.now b.expires) ∧
  ((match c.pools[pool]? with
    | some p => committed = policyDuration c m p
    | none => False) ∨
    (∃ b, bindingFor s (clientKey m) = some b ∧ b.active = true ∧
      committed = remaining s.now b.expires))

/-- RFC 2131 sections 3.3 and 4.3.2: the absolute expiry an ACK commits.
A renewal the server has no authority for keeps the existing binding's
own expiry, to the millisecond: the seconds an ACK advertises are rounded
down (`remaining`), and a database rounded the same way would end the
lease early, before the client's last granted lease ends if the ACK is
lost. Every other ACK commits `committed` from now. -/
def ackExpiry (c : ServerConfig) (s : ServerState) (m : Message) (pool : Nat)
    (committed : Duration) : Option Nat :=
  match requestKind m with
  | some (.extending _) =>
    if pool ∈ c.renewalAuthority then deadline s.now committed else
      match bindingFor s (clientKey m) with
      | some b => b.expires
      | none => deadline s.now committed
  | _ => deadline s.now committed

/-- The kept expiry is the binding's own, not its rounded remainder. -/
theorem ackExpiry_kept (c : ServerConfig) (s : ServerState) (m : Message) (pool : Nat)
    (committed : Duration) (b : Binding) (kind : requestKind m = some (.extending b.address))
    (authority : pool ∉ c.renewalAuthority) (found : bindingFor s (clientKey m) = some b) :
    ackExpiry c s m pool committed = b.expires := by
  simp [ackExpiry, kind, authority, found]

/-- Astra 2307 DHCP-H1's case: 120.5 s left advertises 120 s, and the
binding keeps 1,120,500, where the rounded deadline would be 1,120,000. -/
example : remaining 1000000 (some 1120500) = .seconds 120 ∧
    deadline 1000000 (.seconds 120) = some 1120000 := by decide

/-- RFC 2131 section 4.3.2: a NAK has no configuration/lease options;
reboot NAKs through a relay explicitly set the broadcast bit. -/
def nakMessage (c : ServerConfig) (request : Message) (server : IPv4) : Message :=
  let m := replyBase c request .nak server
  match requestKind request with
  | some (.rebooting _) => { m with broadcast := if request.giaddr != 0 then true else request.broadcast }
  | _ => m

/-- RFC 2131 sections 3.4, 4.3.5: INFORM selection intentionally has no
database argument. Consistency uses subnet data, never a lease lookup. -/
def InformReply (c : ServerConfig) (r : Received) (pool : Nat) (reply : Message) : Prop :=
  ∃ server ∈ serverIdentifiers c pool r, let base := replyBase c r.message .ack server
    Packed (selectParameters c [] r.message pool) r.message base reply

/-- RFC 2131 sections 3.1 and 4.3.2: a selected ACK cannot contradict
configuration in the offer it accepts. Timers and lease duration are
renegotiated control options, rather than ordinary configuration values. -/
def ConsistentOffer (s : ServerState) (request reply : Message) : Prop :=
  ∀ o ∈ s.offers, o.key = clientKey request →
    request.serverId = o.message.serverId → request.requestedIp = some o.address →
    ∀ p ∈ reply.parameters, ∀ prior ∈ o.message.parameters,   p.code = prior.code → p.value = prior.value

/-- Every lease reply is consistent with the offer its request accepts:
its parameters come from the selection less those `offerAgrees` rejects.
So an ACK the `acknowledge` rule allows always meets `ConsistentOffer`,
and no consistent request is left without a rule. -/
theorem leaseReply_consistent {c : ServerConfig} {s : ServerState} {r : Received} {pool : Nat}
    {address : IPv4} {kind : MessageType} {duration : Duration} {word : UInt32}
    {reply : Message} (h : LeaseReply c s r pool address kind duration word reply) :
    ConsistentOffer s r.message reply := by
  obtain ⟨_, _, packed, _⟩ := h
  obtain ⟨raw, hsub, heq⟩ := packed.2.2.2.1
  intro o ho hkey hserver hip p hp prior hprior hcode
  rw [heq] at hp
  have hraw := (optionOrder_perm raw).mem_iff.mp hp
  have hagree := (List.mem_filter.mp (hsub.subset hraw)).2
  have hall := List.all_eq_true.mp hagree o ho
  simp only [hserver, hip, hkey, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_or, List.all_eq_true] at hall
  have := hall prior hprior
  simp only [hcode, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  exact this.symm

/-- RFC 2131 sections 4.2 through 4.3.5: every inbound message has one of
these responses. DECLINE and RELEASE do not wait for another packet/ACK. -/
inductive ServerReceive (c : ServerConfig) (entropy : Entropy) : ServerState → Received → ServerState → Prop where
  /-- RFC 2131 section 3.1 step 2 lets each server choose whether to answer
  a DISCOVER, and section 4.1 has the client retransmit. This refusal
  bounds provisional records created from the network. REQUEST has no
  such refusal: the address pool already bounds committed records. -/
  | allocationFull (s : ServerState) (r : Received) :
      r.message.msgType = .discover → ¬ OfferRoom c s r.message →
      ServerReceive c entropy s r s
  | administrative (s : ServerState) (r : Received) :
      (r.message.msgType = .discover ∨ r.message.msgType = .request) →
      registered c r.message = false → ServerReceive c entropy s r s
  | unknownSubnet (s : ServerState) (r : Received) : receivePool c r = none →
      (r.message.msgType = .discover ∨ r.message.msgType = .request ∨ r.message.msgType = .inform) →
      ServerReceive c entropy s r s
  | discoverEmpty (s : ServerState) (r : Received) (pool : Nat) :
      r.message.msgType = .discover → registered c r.message = true →
      receivePool c r = some pool → offerAddresses c s r.message pool = [] →
      ServerReceive c entropy s r { s with outputs := s.outputs ++ [.noAddress (clientKey r.message)] }
  | discoverShortLease (s : ServerState) (r : Received) (pool : Nat) :
      r.message.msgType = .discover → receivePool c r = some pool →
      offerDuration c s r.message pool = .seconds 0 → ServerReceive c entropy s r s
  /-- RFC 2131 sections 3.1 and 4.3.1: a repeated DISCOVER refreshes the
  pending request for its address. The old prepend-only rule retained
  unlimited duplicate checks even when every output was drained. Keeping
  the latest request preserves the actual probe and reply obligations. -/
  | discoverProbe (s : ServerState) (r : Received) (pool : Nat) (a : IPv4) :
      r.message.msgType = .discover → registered c r.message = true → receivePool c r = some pool →
      a ∈ offerAddresses c s r.message pool → pool ∉ c.probesDisabled →
      ¬ ((bindingFor s (clientKey r.message)).any (fun b => b.active && b.address == a) = true) →
      ServerReceive c entropy s r { s with checks := ⟨r.message, r.interfaceAddress, r.directUnicastPossible, pool, a⟩ :: s.checks.filter (fun old => old.address != a), outputs := s.outputs ++ [.checkAddress a] }
  | discoverOffer (s : ServerState) (r : Received) (pool : Nat) (a : IPv4)
      (word : UInt32) (reply : Message) (dest : Dest) :
      word = entropy s.entropyIndex →
      r.message.msgType = .discover → registered c r.message = true → receivePool c r = some pool →
      a ∈ offerAddresses c s r.message pool →
      (pool ∈ c.probesDisabled ∨
        (bindingFor s (clientKey r.message)).any (fun b => b.active && b.address == a) = true) →
      LeaseReply c s r pool a .offer (offerDuration c s r.message pool) word reply →
      ReplyRoute r.message reply r.directUnicastPossible dest → OfferRoom c s r.message →
      ServerReceive c entropy s r (recordOffer c s r.message reply pool dest)
  | otherServer (s : ServerState) (r : Received) : selectedOther c r.message = true →
      ServerReceive c entropy s r { s with offers := s.offers.filter (fun o => o.key != clientKey r.message), checks := s.checks.filter (fun x => clientKey x.request != clientKey r.message) }
  | acknowledge (s : ServerState) (r : Received) (pool : Nat)
      (advertised committed : Duration) (word : UInt32) (reply : Message) (dest : Dest) :
      word = entropy s.entropyIndex →
      r.message.msgType = .request → registered c r.message = true → receivePool c r = some pool →
      mayAcknowledge c s r.message pool = true → AckDuration c s r.message pool advertised committed →
      LeaseReply c s r pool (requestAddress r.message) .ack advertised word reply →
      ConsistentOffer s r.message reply →
      ReplyRoute r.message reply r.directUnicastPossible dest →
      ServerReceive c entropy s r
        (commitBinding s r.message reply pool (ackExpiry c s r.message pool committed) dest)
  | negative (s : ServerState) (r : Received) (pool : Nat) (server : IPv4) :
      r.message.msgType = .request → registered c r.message = true → receivePool c r = some pool →
      shouldNak c s r.message pool = true → server ∈ serverIdentifiers c pool r →
      Fits (nakMessage c r.message server) (r.message.maximumSize.map UInt16.toNat |>.getD 576) →
      ServerReceive c entropy s r { s with outputs := s.outputs ++ [.send
        ⟨nakMessage c r.message server, serverDestination r.message (nakMessage c r.message server)⟩] }
  | requestSilent (s : ServerState) (r : Received) (pool : Nat) :
      r.message.msgType = .request → receivePool c r = some pool →
      mayAcknowledge c s r.message pool = false → shouldNak c s r.message pool = false →
      selectedOther c r.message = false → ServerReceive c entropy s r s
  | requestShortLease (s : ServerState) (r : Received) (pool : Nat) (b : Binding) :
      r.message.msgType = .request → receivePool c r = some pool →
      requestKind r.message = some (.extending b.address) → pool ∉ c.renewalAuthority →
      bindingFor s (clientKey r.message) = some b → remaining s.now b.expires = .seconds 0 →
      ServerReceive c entropy s r s
  /-- RFC 2131 section 4.3.3: "If the server receives a DHCPDECLINE
  message, the client has discovered through some other means that the
  suggested network address is already in use. The server MUST mark the
  network address as not available". The rule has no condition on the
  'server identifier': "the client broadcasts DHCPDECLINE messages"
  (section 4.4.4), every server on the subnet receives one, and each marks
  the address. -/
  | decline (s : ServerState) (r : Received) (a : IPv4) :
      r.message.msgType = .decline → r.message.requestedIp = some a →
      ServerReceive c entropy s r (quarantine s a (c.pools.flatMap (·.addresses)) (some (clientKey r.message)))
  /-- A DHCPDECLINE that names no address (Table 5: 'requested IP address'
  MUST) gives nothing to mark. -/
  | declineUnnamed (s : ServerState) (r : Received) :
      r.message.msgType = .decline → r.message.requestedIp = none →
      ServerReceive c entropy s r s
  /-- RFC 2131 section 4.3.4: "Upon receipt of a DHCPRELEASE message, the
  server marks the network address as not allocated", again with no
  condition on the 'server identifier'. The lease is the client's own
  binding of 'ciaddr' (section 3.1 step 6), so a message that matches no
  binding here changes none. -/
  | release (s : ServerState) (r : Received) :
      r.message.msgType = .release →
      ServerReceive c entropy s r (serverRelease s r.message)
  | inform (s : ServerState) (r : Received) (pool : Nat) (p : Pool) (reply : Message) (dest : Dest) :
      r.message.msgType = .inform → receivePool c r = some pool → c.pools[pool]? = some p →
      r.message.ciaddr ≠ 0 → onSubnet p r.message.ciaddr = true →
      InformReply c r pool reply → ReplyRoute r.message reply r.directUnicastPossible dest →
      ServerReceive c entropy s r { s with outputs := s.outputs ++ [.send ⟨reply, dest⟩] }
  /-- RFC 2131 sections 3.5 and 4.2, RFC 2132 section 9.10 and RFC 6842
  section 3: an identifier echo can exceed the client's reply limit.
  Refuse only when no required reply can be constructed; an ordinary
  representable INFORM still requires the preceding response. This
  feasibility test does not inspect the binding database. -/
  | informUnrepresentable (s : ServerState) (r : Received) (pool : Nat) (p : Pool) :
      r.message.msgType = .inform → receivePool c r = some pool → c.pools[pool]? = some p →
      r.message.ciaddr ≠ 0 → onSubnet p r.message.ciaddr = true →
      (¬ ∃ reply, InformReply c r pool reply) → ServerReceive c entropy s r s
  | inconsistentInform (s : ServerState) (r : Received) (pool : Nat) (p : Pool) :
      r.message.msgType = .inform → receivePool c r = some pool → c.pools[pool]? = some p →
      (r.message.ciaddr = 0 ∨ onSubnet p r.message.ciaddr = false) → ServerReceive c entropy s r s
  | serverMessage (s : ServerState) (r : Received) :
      (r.message.msgType = .offer ∨ r.message.msgType = .ack ∨ r.message.msgType = .nak) →
      ServerReceive c entropy s r s

/-- RFC 2131 section 3.1: a successful server probe may produce an offer
only if its candidate remains available. An in-use result marks it
unavailable; a subsequent DISCOVER chooses among the remaining addresses. -/
inductive ServerProbe (c : ServerConfig) (entropy : Entropy) :
    ServerState → IPv4 → ProbeResult → ServerState → Prop where
  | allocationFull (s : ServerState) (a : IPv4) (pending : PendingOffer) :
      pending ∈ s.checks → pending.address = a → ¬ OfferRoom c s pending.request →
      ServerProbe c entropy s a .clear
        { s with checks := s.checks.filter (fun x => x.address != a) }
  | conflict (s : ServerState) (a : IPv4) :
      (∃ pending ∈ s.checks, pending.address = a) →
      ServerProbe c entropy s a .inUse (quarantine s a (c.pools.flatMap (·.addresses)))
  | clear (s : ServerState) (a : IPv4) (pending : PendingOffer)
      (word : UInt32) (reply : Message) (dest : Dest) :
      word = entropy s.entropyIndex →
      pending ∈ s.checks → pending.address = a → available s (clientKey pending.request) a = true →
      receivePool c ⟨pending.request, pending.interfaceAddress, pending.directUnicastPossible⟩ = some pending.pool →
      LeaseReply c s ⟨pending.request, pending.interfaceAddress, pending.directUnicastPossible⟩ pending.pool a .offer
        (offerDuration c s pending.request pending.pool) word reply →
      ReplyRoute pending.request reply pending.directUnicastPossible dest →
      OfferRoom c s pending.request →
      ServerProbe c entropy s a .clear (recordOffer c s pending.request reply pending.pool dest)
  | stale (s : ServerState) (a : IPv4) (result : ProbeResult) :
      (∀ pending ∈ s.checks, pending.address ≠ a) → ServerProbe c entropy s a result s
  | allocated (s : ServerState) (a : IPv4) (pending : PendingOffer) :
      pending ∈ s.checks → pending.address = a → available s (clientKey pending.request) a = false →
      ServerProbe c entropy s a .clear { s with checks := s.checks.filter (fun x => x.address != a) }

/-- RFC 2131 sections 3.1, 3.3 and 4: server inputs and independent drain. -/
inductive ServerAction where
  | tick (elapsedMilliseconds : Nat)
  | receive (r : Received)
  | probe (address : IPv4) (result : ProbeResult)
  | stored
  | drain
  deriving DecidableEq, Repr

/-- RFC 2131 section 4: no output may appear except the queue's oldest item. -/
inductive ServerObservation where
  | consumed
  | blocked
  | output (o : Option ServerOutput)
  deriving DecidableEq, Repr

/-- RFC 2131 sections 3.1 and 4.1: reserve the largest effect of one
consumed input: a persistence request and its response after completion.
Deferred outputs count before storage completes, so completion never
depends on making room. This is local admission, not a wire refusal.
The offer table has its own refusal in `ServerReceive`: a full table never
holds input below the engine, so a REQUEST, RELEASE or DECLINE queued
behind a DISCOVER still arrives and can free its record. -/
abbrev ServerRoom (c : ServerConfig) (s : ServerState) : Prop :=
  s.outputs.length + s.afterStored.length + 2 ≤ c.outputCapacity

/-- RFC 2131 section 4: lifetime normalization precedes each message; queued
ACKs commit their bindings before they reach the network send consumer.
RFC 2131 section 4.1 uses UDP: when output is full the datagram remains
below this engine, where the UDP receive-buffer policy applies. The old
unconditional receive admitted an unbounded FIFO even with no addresses. -/
inductive ServerTransition (c : ServerConfig) (entropy : Entropy) :
    ServerState → ServerAction → ServerObservation → ServerState → Prop where
  | tick (s : ServerState) (ms : Nat) :
      ServerTransition c entropy s (.tick ms) .consumed (serverTick s ms)
  | receive {s t : ServerState} {r : Received} : ServerReceive c entropy (serverTick s 0) r t →
      s.storage = .ready → ServerRoom c s →
      ServerTransition c entropy s (.receive r) .consumed t
  | probe {s t : ServerState} {a : IPv4} {result : ProbeResult} :
      s.storage = .ready → ServerRoom c s → ServerProbe c entropy (serverTick s 0) a result t →
      ServerTransition c entropy s (.probe a result) .consumed t
  | busyReceive (s : ServerState) (r : Received) : s.storage ≠ .ready →
      ServerTransition c entropy s (.receive r) .blocked s
  | busyProbe (s : ServerState) (a : IPv4) (result : ProbeResult) : s.storage ≠ .ready →
      ServerTransition c entropy s (.probe a result) .blocked s
  | fullReceive (s : ServerState) (r : Received) : ¬ ServerRoom c s →
      ServerTransition c entropy s (.receive r) .blocked s
  | fullProbe (s : ServerState) (a : IPv4) (result : ProbeResult) : ¬ ServerRoom c s →
      ServerTransition c entropy s (.probe a result) .blocked s
  | stored (s : ServerState) : s.storage = .waiting →
      ServerTransition c entropy s .stored .consumed
        { s with storage := .ready, outputs := s.outputs ++ s.afterStored, afterStored := [] }
  | drainEmpty (s : ServerState) : s.outputs = [] → ServerTransition c entropy s .drain (.output none) s
  | drain (s : ServerState) (o : ServerOutput) (rest : List ServerOutput) : s.outputs = o :: rest →
      (∀ bs unavailable, o ≠ .persist bs unavailable) →
      ServerTransition c entropy s .drain (.output (some o)) { s with outputs := rest }
  | drainStore (s : ServerState) (bs : List Binding) (unavailable : List IPv4)
      (rest : List ServerOutput) : s.outputs = .persist bs unavailable :: rest →
      s.storage = .queued → ServerTransition c entropy s .drain
        (.output (some (.persist bs unavailable))) { s with outputs := rest, storage := .waiting }

/-- RFC 2131 sections 3.3 and 4: storage restores absolute expiration
times on the same persistent clock. A restart never resets lease age. -/
def serverInitial (now : Nat) (committed : List Binding) (unavailable : List IPv4) : ServerState :=
  serverTick { now, bindings := committed, unavailable } 0

/-- RFC 2131 sections 3.1 and 4.2: restored records have unique opaque
client keys and do not allocate one live address to different clients.
Section 4.3.3 quarantine prevents new allocation; it need not revoke a
different client's unexpired lease. Such a marked binding is restorable. -/
def DatabaseSound (now : Nat) (committed : List Binding) (_unavailable : List IPv4) : Prop :=
  (committed.map (·.key)).Nodup ∧
  (∀ b ∈ committed, b.active = true → reached now b.expires = false →
    ∀ other ∈ committed, other.active = true →
      reached now other.expires = false → other.address = b.address → other.key = b.key) ∧
  (∀ b ∈ committed, ∀ p ∈ b.parameters, configurationCode p.code = true → p.Valid)

/-- RFC 2131 sections 3 and 4: accepted executions start with an actual
committed database, retain the clock epoch, and consume one entropy source. -/
inductive ServerRun (c : ServerConfig) (entropy : Entropy) (now : Nat)
    (committed : List Binding) (unavailable : List IPv4) :
    List ServerAction → List ServerObservation → ServerState → Prop where
  | nil : c.Sound → DatabaseSound now committed unavailable →
      ServerRun c entropy now committed unavailable [] [] (serverInitial now committed unavailable)
  | append {actions : List ServerAction} {observations : List ServerObservation}
      {s t : ServerState} {a : ServerAction} {o : ServerObservation} :
      ServerRun c entropy now committed unavailable actions observations s →
      ServerTransition c entropy s a o t →
      ServerRun c entropy now committed unavailable (actions ++ [a]) (observations ++ [o]) t

/-- RFC 2131 section 4: an implementation responds to every enabled input
at every reachable state, for every entropy source. It cannot satisfy the
contract by selecting no traces or declining an enabled call. An action
with no allowed transition (a storage completion with no write
outstanding) is refused: it leaves the state unchanged. -/
def ServerCorrect (c : ServerConfig) (now : Nat) (committed : List Binding)
    (unavailable : List IPv4)
    (step : Entropy → ServerState → ServerAction → ServerObservation × ServerState) : Prop :=
  c.Sound ∧ DatabaseSound now committed unavailable ∧
  (∀ entropy actions observations s a,
    ServerRun c entropy now committed unavailable actions observations s →
    (∃ o t, ServerTransition c entropy s a o t) →
    ServerTransition c entropy s a (step entropy s a).1 (step entropy s a).2) ∧
  ∀ entropy actions observations s a,
    ServerRun c entropy now committed unavailable actions observations s →
    (¬ ∃ o t, ServerTransition c entropy s a o t) →
    (step entropy s a).2 = s

/-! ## RFC examples and rejected executions

The retry values instantiate RFC 2131 section 4.1's Ethernet example in
milliseconds. The conflict execution instantiates sections 3.1 and 4.3.3:
an address reported in use is quarantined, its mark is persisted, and the
notice follows durable completion. The rejected execution tries to emit
that notice without receiving any conflict or completing any write.
-/

namespace Examples

-- RFC 2131 section 4.4.3: before any DISCOVER, INFORM requests no lease
-- time parameters.
example (c : ClientConfig) :
    (clientMessage { c with prl := some [1, 51, 58, 59] } {} (.inform 0xc000020a)).prl =
      some [1] := by
  change (some ([1, 51, 58, 59].filter (fun p => p != 51 && p != 58 && p != 59)) : Option Bytes) =
    some [1]
  decide

-- RFC 2131 sections 4.3.2 and 4.4.1: after a DISCOVER carrying [1, 51],
-- the next INFORM carries the same list.
example (c : ClientConfig) :
    let c' := { c with prl := some [1, 51] }
    let s := emitClient c' {} .discover
    s.discoverSent = true ∧
    (clientMessage c' {} .discover).prl = some [1, 51] ∧
    (clientMessage c' s (.inform 0xc000020a)).prl = some [1, 51] := by
  exact ⟨rfl, rfl, rfl⟩

example : ([0, 1, 2, 3, 4, 5] : List Nat).map
    (fun k => recommendedBackoff k ⟨1000, by decide⟩) =
    [4000, 8000, 16000, 32000, 64000, 64000] := by decide
example : recommendedBackoff 0 ⟨0, by decide⟩ = 3000 ∧
    recommendedBackoff 0 ⟨2000, by decide⟩ = 5000 := by decide
example : recommendedBackoff 1 ⟨0, by decide⟩ = 7000 ∧
    recommendedBackoff 1 ⟨2000, by decide⟩ = 9000 := by decide

private def server : ServerConfig := {
  addresses := [0xc0000201]
  pools := [{
    network := 0xc0000200
    mask := 0xffffff00
    addresses := [0xc000020a]
    defaultLease := .seconds 3600
    maximumLease := .seconds 7200 }]
  interfacePools := [(0xc0000201, 0)]
  relayPools := []
  reachableIdentifiers := [(0, [0xc0000201])]
  registeredClients := none
  addressOverrides := []
  probesDisabled := []
  renewalAuthority := [0]
  offerMilliseconds := 60000
  explicitDefaults := []
  recognizesHostParameter := fun _ => true
  clientParameters := []
  classParameters := []
  subnetParameters := [] }

private def entropy : Entropy := {
  word := fun _ => 0x12345678
  bounded := fun _ n => ⟨0, Nat.zero_lt_succ n⟩ }

private def decline : Received := {
  message := {
    msgType := .decline
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 0x12345678
    serverId := some 0xc0000201
    requestedIp := some 0xc000020a }
  interfaceAddress := 0xc0000201 }

private theorem serverSound : server.Sound := by
  simp [ServerConfig.Sound, server, durLe, onSubnet]

private def conflictActions : List ServerAction :=
  [.receive decline, .drain, .stored, .drain]

private def conflictObservations : List ServerObservation :=
  [.consumed, .output (some (.persist [] [0xc000020a])),
   .consumed, .output (some (.conflict 0xc000020a))]

private def quarantined : ServerState := quarantine {} 0xc000020a

private def waiting : ServerState := { quarantined with outputs := [], storage := .waiting }

private def completed : ServerState :=
  { waiting with
    outputs := waiting.outputs ++ waiting.afterStored
    storage := .ready
    afterStored := [] }

-- A complete nonempty run includes the packet, storage handshake and FIFO drain.
example : ServerRun server entropy 0 [] [] conflictActions conflictObservations
    { completed with outputs := [] } := by
  have initial : ServerRun server entropy 0 [] [] [] [] {} :=
    .nil serverSound (by simp [DatabaseSound])
  have received : ServerTransition server entropy {} (.receive decline) .consumed quarantined := by
    apply ServerTransition.receive
    · exact ServerReceive.decline {} decline 0xc000020a rfl rfl
    · rfl
    · decide
  have drained : ServerTransition server entropy quarantined .drain
      (.output (some (.persist [] [0xc000020a]))) waiting :=
    .drainStore quarantined [] [0xc000020a] [] rfl rfl
  have stored : ServerTransition server entropy waiting .stored .consumed completed :=
    .stored waiting rfl
  have notice : ServerTransition server entropy completed .drain
      (.output (some (.conflict 0xc000020a))) { completed with outputs := [] } :=
    .drain completed (.conflict 0xc000020a) [] rfl (by intro bs unavailable h; cases h)
  exact .append (.append (.append (.append initial received) drained) stored) notice

private def prematureActions : List ServerAction := [.drain]
private def prematureObservations : List ServerObservation :=
  [.output (some (.conflict 0xc000020a))]

private theorem emptyRun {actions observations state}
    (run : ServerRun server entropy 0 [] [] actions observations state) :
    actions = [] → observations = [] ∧ state = {} := by
  cases run with
  | nil => intro; exact ⟨rfl, rfl⟩
  | append => simp

example : ¬ ServerRun server entropy 0 [] [] prematureActions prematureObservations {} := by
  intro run
  generalize ha : prematureActions = actions at run
  generalize ho : prematureObservations = observations at run
  cases run with
  | nil => simp [prematureActions] at ha
  | append before transition =>
    have shape := List.append_eq_singleton_iff.mp ha.symm
    rcases shape with ⟨left, right⟩ | ⟨_, right⟩
    · obtain ⟨empty, initial⟩ := emptyRun before left
      simp only [List.singleton_inj] at right
      subst_vars
      cases transition <;> simp_all [prematureObservations]
    · cases right

-- RFC 2131 section 4.3.2: relayed reboot NAK must set the broadcast bit.
example : (nakMessage server
    { decline.message with
      msgType := .request
      serverId := none
      giaddr := 0xc00002fe
      broadcast := false } 0xc0000201).broadcast = true := by decide

-- RFC 6842 section 3: NAK echoes a supplied identifier, including with no hardware address.
example : (nakMessage server
    { decline.message with msgType := .request, hwAddr := [], clientId := some [0, 102, 111, 111] }
    0xc0000201).clientId = some [0, 102, 111, 111] := by decide
example : (nakMessage server decline.message 0xc0000201).clientId = none := by decide

-- RFC 6842 section 3: a mismatching identifier is silently discarded even
-- when the transaction identifier matches and no hardware address is available.
example (c : ClientConfig) :
    ClientInputStep { c with clientId := some [0, 1] } entropy
      { phase := .selecting, xid := 0x12345678 }
      { decline.message with msgType := .offer, hwAddr := [], clientId := some [0, 2] }
      { phase := .selecting, xid := 0x12345678 } := by
  apply ClientInputStep.discard
  rfl

-- RFC 2131 section 4.1: random initial identifier followed by sequential identifiers.
example (c : ClientConfig) :
    (newTransaction { c with transactionIdentifiers := .sequential } entropy {}).xid =
      0x12345678 := by rfl
example (c : ClientConfig) :
    (newTransaction { c with transactionIdentifiers := .sequential } entropy
      { lastXid := some 0x12345678 }).xid = 0x12345679 := by rfl

-- RFC 2131 section 4.4.5: lease ordering cannot collapse or run backwards.
example : ltT (some 4000) (some 7000) = true := by decide
example : ltT (some 7000) (some 7000) = false := by decide
example : ltT (some 8000) (some 7000) = false := by decide

end Examples

/-! ## INTERFACE in Lean

The prose INTERFACE section at the top of this file, as definitions. The
engine API is the client and the server transition systems above:

* Configuration: `ClientConfig` (one interface) and `ServerConfig`, fixed
  for the run. The caller supplies sound ones (`ClientConfig.Sound`,
  `ServerConfig.Sound`) and, for a server restart, the committed database
  (`DatabaseSound`).
* Inputs: `ClientAction` and `ServerAction`: elapsed milliseconds, a
  received message, a probe result, an upper-layer command (client), a
  storage completion (server), and a drain of the output queue. Entropy
  comes from one `Entropy` source per run.
* Outputs: `ClientObservation` and `ServerObservation`; a drain returns
  the oldest `ClientOutput` or `ServerOutput`.

Between the codec (`Dhcp.Interface` in the protocol spec) and the engine
sits an adapter, part of the engine implementation:

* Receive: a payload's reading becomes the engine `Message` by `ofWire`,
  the projection the prose section describes. A conforming payload (no
  `Dhcp.Deviation`) is always delivered. A payload with deviations the
  protocol lets a decoder accept (Part 1 of the protocol spec) may be
  delivered too, with a missing or invalid value left out by `ofWire`
  (`Deliverable`). The one exception is `Dhcp.Deviation.opMismatch`: the
  engine `Message` has no 'op', so the adapter is where a message whose
  'op' does not match its type (RFC 2131 §3) is dropped, as
  `Dhcp.ServerStep` and `Dhcp.ClientState.matches`
  (`DhcpEngineSpec/Behavior.lean`) require. A server also gets the address
  of the interface the datagram arrived on and the lower layer's direct
  unicast capability (`Inbound`).
* Send: a `Send` becomes a wire message that means the engine message and
  reads back the same up to the order of `parameters` (`Means`,
  `ClientWire`, `ReplyWire`) and adds no trailing NUL to text
  (`Dhcp.Interface.TextNulFree`), which the codec encodes; its `Dest` becomes
  the protocol's (`Dest.toWire`). A wire message keeps no option order.
  The order on the wire is the encoding's, and for a reply the codec puts
  the requested options in the client's order and the subnet mask before
  the router when it can (`Dhcp.ServerOrderMust`, `Dhcp.ServerBytesMust`). A reply
  copies 'chaddr', 'hlen' and the reserved flags from the wire request it
  answers (RFC 2131 Table 3), fields the engine `Message` does not carry,
  so the adapter keeps the wire request until the reply is sent.

`ClientObligations` and `ServerObligations`, at the end, are what a client
and a server implementation prove. They are two structures because the
client and the server are separate implementations, proved apart.
-/

namespace Interface

/-- RFC 2132 §3 to §8: a configuration option's protocol value as the
engine's. Control-option values (§9) have no engine `Value`. -/
def valueOfWire : Dhcp.Value → Option Value
  | .addr a => some (.addr a)
  | .addrs l => some (.addrs l)
  | .addrPairs l => some (.addrPairs l)
  | .i32 n => some (.i32 n)
  | .u32 n => some (.u32 n)
  | .u16 n => some (.u16 n)
  | .u8 n => some (.u8 n)
  | .flag b => some (.flag b)
  | .text s => some (.text s)
  | .opaque s => some (.opaque s)
  | .u16s l => some (.u16s l)
  | .nodeType t => some (.nodeType t)
  | .duration _ | .messageType _ | .overload _ | .clientId _ _ | .codes _ => none

/-- The validated, decoded configuration options of a wire message, in
code order. A missing or invalid value is left out, never zero. -/
def parametersOfWire (m : Dhcp.Message) : List Parameter :=
  (List.range 256).filterMap fun n =>
    let c := UInt8.ofNat n
    if configurationCode c then ((m.value c).bind valueOfWire).map (Parameter.mk c) else none

theorem valueOfWire_toWire {wire : Dhcp.Value} {value : Value}
    (parsed : valueOfWire wire = some value) : value.toWire = wire := by
  cases wire <;> simp only [valueOfWire] at parsed <;> cases parsed <;> rfl

/-- The new configuration validity condition is the same value rule
already enforced on received parameters by the protocol projection. -/
theorem parametersOfWire_valid {m : Dhcp.Message} {p : Parameter}
    (member : p ∈ parametersOfWire m) : p.Valid := by
  simp only [parametersOfWire, List.mem_filterMap] at member
  obtain ⟨n, _, projected⟩ := member
  split at projected
  · obtain ⟨value, parsed, equal⟩ := Option.map_eq_some_iff.mp projected
    obtain ⟨wire, decoded, projectedValue⟩ := Option.bind_eq_some_iff.mp parsed
    cases equal
    have inverse := valueOfWire_toWire projectedValue
    unfold Dhcp.Message.value at decoded
    cases bytes : m.opts (UInt8.ofNat n) with
    | none => simp [bytes] at decoded
    | some payload =>
      cases kind : Dhcp.kindOf (UInt8.ofNat n) with
      | none => simp [bytes, kind] at decoded
      | some k =>
        refine ⟨k, payload, kind, ?_⟩
        simpa only [bytes, kind, inverse] using decoded
  · cases projected

/-- An address option's value is its address. -/
theorem value_addr (w : Dhcp.Message) (c : UInt8) (hk : Dhcp.kindOf c = some .addr) :
    w.value c = (w.addrOpt c).map Dhcp.Value.addr := by
  unfold Dhcp.Message.addrOpt Dhcp.Message.value
  cases ho : w.opts c with
  | none => simp
  | some v =>
    simp only [hk, Dhcp.Kind.decode, Dhcp.Kind.lengthOk]
    by_cases h4 : v.length = 4 <;> simp [h4]

/-- The subnet mask parameter of a message: the one row with code 1. -/
theorem parametersOfWire_find_mask (w : Dhcp.Message) :
    (parametersOfWire w).find? (fun p => p.code == 1) =
      (w.addrOpt 1).map (fun x => ⟨1, .addr x⟩) := by
  unfold parametersOfWire
  rw [List.range_eq_range', List.range'_succ, List.range'_succ]
  have h0 : configurationCode (UInt8.ofNat 0) = false := by decide
  have h1 : configurationCode (UInt8.ofNat 1) = true := by decide
  have hrest : ∀ x ∈ (List.range' 2 254).filterMap (fun n =>
      let c := UInt8.ofNat n
      if configurationCode c = true then
        ((w.value c).bind valueOfWire).map (Parameter.mk c)
      else none), ¬ (x.code == 1) = true := by
    intro x hx
    obtain ⟨n, hn, hf⟩ := List.mem_filterMap.mp hx
    rw [List.mem_range'_1] at hn
    simp only at hf
    split at hf
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hf
      simp only [beq_iff_eq]
      intro e
      have := congrArg UInt8.toNat e
      simp [UInt8.toNat_ofNat] at this
      omega
    · cases hf
  simp only [List.filterMap_cons, Nat.reduceAdd, h0, Bool.false_eq_true, ↓reduceIte, h1]
  have hv1 : w.value (UInt8.ofNat 1) = (w.addrOpt 1).map Dhcp.Value.addr := value_addr w 1 (by decide)
  rw [hv1]
  cases hm : w.addrOpt 1 with
  | none =>
    simp only [Option.map_none, Option.bind_none]
    exact List.find?_eq_none.mpr hrest
  | some x =>
    simp [valueOfWire]

/-- The subnet mask among a message's parameters (`subnetMask`) is its
option 1 when that is an address. -/
theorem subnetMask_parametersOfWire (w : Dhcp.Message) :
    subnetMask (parametersOfWire w) = w.addrOpt 1 := by
  unfold subnetMask
  rw [parametersOfWire_find_mask]
  cases w.addrOpt 1 <;> rfl

/-- RFC 2131 Table 1: 'sname' and 'file' text, already cut at its NUL by
the protocol; empty when the field holds options (RFC 2132 §9.3). -/
def fieldText : Dhcp.FieldContent → Bytes
  | .text s => s
  | .options => []

/-- The engine message a wire message means (the prose INTERFACE section):
`none` without a valid 'DHCP message type'. The 'message' text (option
56, RFC 2132 §9.9) is the protocol's value, with trailing NULs removed
like all text (RFC 2132 §2). -/
def ofWire (m : Dhcp.Message) : Option Message :=
  m.msgType.map fun t => {
    msgType := t
    htype := m.htype
    hwAddr := m.hwAddr
    xid := m.xid
    secs := m.secs
    broadcast := m.broadcast
    ciaddr := m.ciaddr
    yiaddr := m.yiaddr
    siaddr := m.siaddr
    giaddr := m.giaddr
    serverId := m.serverId
    requestedIp := m.requestedIp
    leaseTime := m.durationOpt 51
    renewalTime := m.durationOpt 58
    rebindingTime := m.durationOpt 59
    clientId := m.opts 61
    prl := m.prl
    maximumSize := m.u16Opt 57
    vendorClass := m.opts 60
    parameters := parametersOfWire m
    serverName := fieldText m.sname
    bootFile := fieldText m.file
    diagnostic := match m.value 56 with
      | some (.text s) => some s
      | _ => none }

/-- The wire message `w` means the engine message `m`: `ofWire` reads `m`
from `w` up to the order of `parameters`. `Dhcp.Message` keeps no option
order, so `ofWire` lists parameters by code. The engine orders a reply's
parameters on purpose (`optionOrder` in `Subselection`, RFC 2132 §3.3 and
§9.8); on the wire that order is the encoding's (`Dhcp.ServerOrderMust`,
`Dhcp.ServerBytesMust`). -/
def Means (w : Dhcp.Message) (m : Message) : Prop :=
  ∃ ps, ofWire w = some { m with parameters := ps } ∧ ps.Perm m.parameters

theorem Means.of_ofWire {w : Dhcp.Message} {m : Message} (h : ofWire w = some m) :
    Means w m :=
  ⟨m.parameters, h, .refl _⟩

/-- Every option a wire message carries is one `ofWire` reads: the
message type, option overload, the three read as octets (55, 60, 61),
or a valid typed value. A wire message built for a send carries nothing
the engine message does not say. -/
def ReadsAll (m : Dhcp.Message) : Prop :=
  ∀ c, m.has c = true →
    c = 52 ∨ c = 53 ∨ c = 55 ∨ c = 60 ∨ c = 61 ∨ (m.value c).isSome

/-- The wire message for a client send `m`: it means `m`, carries nothing
more, adds no trailing NUL to NVT ASCII text (RFC 2132 §2; `Means`
compares text after the NULs are removed, so this makes the wire text the
engine's), and has the constant fields of RFC 2131 Table 5 and §2. -/
def ClientWire (m : Message) (w : Dhcp.Message) : Prop :=
  Means w m ∧ ReadsAll w ∧ Dhcp.Interface.TextNulFree w ∧ w.op = .bootRequest ∧
    w.hops = 0 ∧ w.reservedFlags = 0 ∧ w.hlen.toNat = m.hwAddr.length

/-- The wire message for a server reply `m` to the wire request `req`: it
means `m`, carries nothing more, adds no trailing NUL to NVT ASCII text
(RFC 2132 §2), and copies 'hlen', 'chaddr' and the reserved flags from
`req` (RFC 2131 Table 3). -/
def ReplyWire (req : Dhcp.Message) (m : Message) (w : Dhcp.Message) : Prop :=
  Means w m ∧ ReadsAll w ∧ Dhcp.Interface.TextNulFree w ∧ w.op = .bootReply ∧
    w.hops = 0 ∧ w.hlen = req.hlen ∧ w.chaddr = req.chaddr ∧
    w.reservedFlags = req.reservedFlags

/-- The protocol's kind of a reply `m` to `req` (RFC 2131 Table 3,
§4.3.5). -/
def serverSendOf (req : Dhcp.Message) (m : Message) : Option Dhcp.ServerSend :=
  match m.msgType with
  | .offer => some (.offer req)
  | .ack => some (if req.msgType == some .inform then .ackInform req else .ackRequest req)
  | .nak => some (.nak req)
  | _ => none

/-- The engine's `Dest` as the protocol's: a 20-octet IP header, since the
engine sends no IP options. -/
def _root_.DhcpEngineSpec.Dest.toWire (d : Dest) : Dhcp.Dest where
  srcIp := d.srcIp
  dstIp := d.dstIp
  dstPort := d.dstPort
  linkBroadcast := d.linkBroadcast
  linkDst := d.linkDst

/-- A datagram as the UDP/IPv4 layer hands it to a server: the payload,
the address of the interface it arrived on (RFC 2131 §4.1, §4.3.1), and
whether the lower layer can send directly to a client's hardware address
(RFC 2131 §4.1). -/
structure Inbound where
  payload : Bytes
  interfaceAddress : IPv4
  directUnicastPossible : Bool

/-- A correct datagram for the client send `m` to `d`. -/
def ClientDatagram (m : Message) (d : Dest) (o : Dhcp.Interface.Outgoing) : Prop :=
  ∃ w, ClientWire m w ∧ Dhcp.Conforms o.payload w ∧ o.dest = d.toWire

/-- A correct datagram for the server reply `m` to the wire request `req`,
sent to `d`: the payload meets the byte MUSTs of the reply
(`Dhcp.ServerBytesMust`, `Dhcp.ServerOrderMust`), and option overload,
the one option `ofWire` leaves to the encoding, obeys Table 3 (a DHCPNAK
MUST NOT carry it). -/
def ServerDatagram (req : Dhcp.Message) (m : Message) (d : Dest)
    (o : Dhcp.Interface.Outgoing) : Prop :=
  ∃ w s, ReplyWire req m w ∧ serverSendOf req m = some s ∧
    (Dhcp.serverOptionRule s 52).mustHold (w.has 52) ∧ Dhcp.Conforms o.payload w ∧
    Dhcp.ServerBytesMust s o.payload ∧ Dhcp.ServerOrderMust s w o.payload ∧ o.dest = d.toWire

/-- A correct client datagram fits its IPv4 datagram. -/
theorem ClientDatagram.size {m : Message} {d : Dest} {o : Dhcp.Interface.Outgoing}
    (h : ClientDatagram m d o) : Dhcp.DatagramSizeOk o.payload o.dest := by
  obtain ⟨w, _, hc, hd⟩ := h
  exact Dhcp.Interface.datagramSize_of_conforms o.dest (by rw [hd]; rfl) hc

/-- A correct server datagram fits its IPv4 datagram. -/
theorem ServerDatagram.size {req : Dhcp.Message} {m : Message} {d : Dest}
    {o : Dhcp.Interface.Outgoing} (h : ServerDatagram req m d o) :
    Dhcp.DatagramSizeOk o.payload o.dest := by
  obtain ⟨w, _, _, _, _, hc, _, _, hd⟩ := h
  exact Dhcp.Interface.datagramSize_of_conforms o.dest (by rw [hd]; rfl) hc

/-- A codec that meets `Dhcp.Interface.CodecObligations` writes a correct
client datagram for any wire message built for the send. -/
theorem clientDatagram_of_codec {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (h : Dhcp.Interface.CodecObligations dec enc) {m : Message} {w : Dhcp.Message} {d : Dest}
    {limit : Nat} {peer : Bool} {b : Bytes} (hw : ClientWire m w)
    (he : enc.encode limit peer w = some b) : ClientDatagram m d ⟨b, d.toWire⟩ :=
  ⟨w, hw, (h.encodeSound _ _ _ _ he).1, rfl⟩

/-- A codec that meets `Dhcp.Interface.CodecObligations` writes a correct
server datagram for any wire message built for the reply. -/
theorem serverDatagram_of_codec {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (h : Dhcp.Interface.CodecObligations dec enc) {req : Dhcp.Message} {m : Message}
    {w : Dhcp.Message} {s : Dhcp.ServerSend} {d : Dest} {peer : Bool} {b : Bytes}
    (hw : ReplyWire req m w) (hs : serverSendOf req m = some s)
    (h52 : (Dhcp.serverOptionRule s 52).mustHold (w.has 52))
    (he : enc.reply s peer w = some b) : ServerDatagram req m d ⟨b, d.toWire⟩ :=
  have hr := h.replySound _ _ _ _ he
  ⟨w, s, hw, hs, h52, hr.1, hr.2.1, hr.2.2, rfl⟩

/-- A decoder that meets `Dhcp.DecoderCorrect` accepts a conforming
payload with its meaning. -/
theorem decoder_conforming {dec : Dhcp.Interface.Decoder} (h : Dhcp.DecoderCorrect dec)
    {b : Bytes} {w : Dhcp.Message} (hc : Dhcp.Conforms b w) : dec b = .ok w := by
  obtain ⟨rd, hdec, hmsg, hdev⟩ := hc
  have hb := h b
  revert hb
  cases hd : dec b with
  | ok m =>
    intro ⟨rd', hdec', hmsg'⟩
    rw [hdec] at hdec'
    cases hdec'
    rw [← hmsg', hmsg]
  | error e =>
    cases e with
    | reject r => intro ⟨hno, _⟩; exact absurd hdec (hno rd)
    | deviation x =>
      intro ⟨rd', hdec', hin⟩
      rw [hdec] at hdec'
      cases hdec'
      rw [hdev] at hin
      cases hin

/-- The payload `b` may reach the engine as the wire message `w`: `w` is
its reading (protocol spec Part 1), and the reading has no 'op' that
disagrees with the message type (`Dhcp.Deviation.opMismatch`, RFC 2131
§3), which the engine `Message` cannot show. Other deviations are allowed:
the protocol lets a decoder accept them with their RFC meaning, and
`ofWire` leaves an invalid value out. -/
def Deliverable (b : Bytes) (w : Dhcp.Message) : Prop :=
  ∃ rd, Dhcp.decode b = .ok rd ∧ rd.msg = w ∧ Dhcp.Deviation.opMismatch ∉ rd.deviations

/-- A conforming payload is deliverable. -/
theorem Deliverable.of_conforms {b : Bytes} {w : Dhcp.Message} (h : Dhcp.Conforms b w) :
    Deliverable b w := by
  obtain ⟨rd, hd, hm, hdev⟩ := h
  exact ⟨rd, hd, hm, by rw [hdev]; exact List.not_mem_nil⟩

/-! ### The supported domain (owner decision 1, 2026-11-18)

An implementation runs on a machine: its clock and counters are machine
integers and its inputs are values it can hold. The protocol spec above
stays unbounded, as RFC 2131 states it. The Interface lets a client
implementation name the configurations it takes (`Client.supports`) and
the actions it takes from a state (`Client.admits`), and the obligations
hold under them. Outside them the implementation refuses (fail closed),
which its own step theorem states. Only machine and representation
limits may be left out. `ClientObligations.supportsRealistic` makes every
implementation take every sound configuration a machine can hold
(`ClientConfig.Fits`), and `ClientObligations.admitsRealistic` every
action of a realistic run whose data fits (`ClientRealistic`,
`ClientAction.Fits`). The domain leaves out the clock and counters past
the machine's, data larger than a machine holds, and a saved lease that
was not made under the same configuration (`LeaseFits`). -/

/-- The milliseconds a client action moves the clock. -/
def tickOf : ClientAction → Nat
  | .tick ms => ms
  | _ => 0

/-- The milliseconds a list of client actions moves the clock. -/
def ticks (acts : List ClientAction) : Nat :=
  (acts.map tickOf).sum

/-- A run of realistic length (decision 1): at most 2^58 actions (about
9100 years at one action per microsecond), and a clock that ends within
2^61 milliseconds (about 73 million years). -/
def ClientRealistic (acts : List ClientAction) : Prop :=
  acts.length ≤ 2 ^ 58 ∧ ticks acts ≤ 2 ^ 61

/-- A lease a client can hold (decision 1): its configuration is what an
ACK it can receive configures under `c` (`configured`, RFC 2131 section
4.4.1, RFC 2132), for some address, and its times are 64-bit millisecond
values. A saved lease handed to `boot` (RFC 2131 sections 3.2 and 3.7)
that was made under another configuration (other explicit defaults,
host context or recognized vendors) is outside the domain: an
implementation keeps a lease's configuration in the form it builds from
an ACK, not as an arbitrary parameter list. -/
def LeaseFits (c : ClientConfig) (l : Lease) : Prop :=
  (∃ b w m a, Deliverable b w ∧ ofWire w = some m ∧
    l.configuration = configured c { m with yiaddr := a }) ∧
  l.origin < 2 ^ 64 ∧ (∀ t ∈ l.t1, t < 2 ^ 64) ∧ (∀ t ∈ l.t2, t < 2 ^ 64) ∧
  (∀ t ∈ l.expires, t < 2 ^ 64)

/-- An action's own data fits the machine (decision 1): a received message
is the engine message of a deliverable payload's reading (a payload the
protocol decodes is at most 65507 octets, `Dhcp.decode_length`), and a
saved lease has `LeaseFits`. Every other action carries only an IPv4
address, a probe result or nothing. -/
def _root_.DhcpEngineSpec.ClientAction.Fits (c : ClientConfig) : ClientAction → Prop
  | .receive m => ∃ b w, Deliverable b w ∧ ofWire w = some m
  | .command (.boot (some l)) => LeaseFits c l
  | _ => True

/-- A list a machine count holds: fewer than 2^32 elements, so its
length is a `usize` on every platform. -/
def ListFits {α : Type} (l : List α) : Prop := l.length < 2 ^ 32

/-- A configured option value a machine holds (decision 1): its lists fit
and a 32-bit signed value (RFC 2132 section 3.4) is within 32 bits. -/
def _root_.DhcpEngineSpec.Value.Fits : Value → Prop
  | .addrs l => ListFits l
  | .addrPairs l => ListFits l
  | .i32 n => -2 ^ 31 ≤ n ∧ n < 2 ^ 31
  | .text s => ListFits s
  | .opaque s => ListFits s
  | .u16s l => ListFits l
  | _ => True

/-- A configured duration a machine holds: seconds in 32 bits, the width
of the wire field (RFC 2132 section 9.2). -/
def DurationFits : Duration → Prop
  | .seconds n => n < 2 ^ 32
  | .infinity => True

/-- A configuration a machine holds (decision 1). Every list and value
fits (`ListFits`, `Value.Fits`, `DurationFits`), the explicit defaults
leave room for the catalog's eight rows, the collection window is at
most 2^62 ms (about 146 million years), the request attempts are a 64-bit
count, and the capacities are 32-bit counts. The retransmission schedule
is the recommended one (RFC 2131 section 4.1, `recommendedBackoff` from
4 s): a schedule is a
function, which an implementation holds as code, not as configuration
data. -/
def _root_.DhcpEngineSpec.ClientConfig.Fits (c : ClientConfig) : Prop :=
  (∀ id ∈ c.clientId, ListFits id) ∧ (∀ l ∈ c.prl, ListFits l) ∧
  (∀ v ∈ c.vendorClass, ListFits v) ∧ (∀ d ∈ c.requestedLease, DurationFits d) ∧
  (∀ p ∈ c.defaults, p.value.Fits) ∧ c.defaults.length + 8 < 2 ^ 32 ∧
  ListFits c.recognizedVendors ∧ (∀ v ∈ c.recognizedVendors, ListFits v) ∧
  (∀ l ∈ c.acceptableServers, ListFits l) ∧ ListFits c.requiredOfferParameters ∧
  DurationFits c.minimumOfferLease ∧ c.collectMilliseconds ≤ 2 ^ 62 ∧
  c.requestAttempts < 2 ^ 64 ∧ c.initialRetryMilliseconds = 4000 ∧
  c.retry = recommendedBackoff ∧ c.offerCapacity < 2 ^ 32 ∧ c.outputCapacity < 2 ^ 32

/-! The server's domain is the same kind (decision 1): the clock and the
entropy count past the machine's, and data larger than a machine holds,
are left out; nothing else. A restart (`Server.restores`) takes a
restored database whose clock is within the horizon of a realistic run,
whose lists fit and whose times are 64-bit millisecond values. -/

/-- The milliseconds a server action moves the clock. -/
def serverTickOf : ServerAction → Nat
  | .tick ms => ms
  | _ => 0

/-- The milliseconds a list of server actions moves the clock. -/
def serverTicks (acts : List ServerAction) : Nat :=
  (acts.map serverTickOf).sum

/-- A server run of realistic length from a restart at `now` (decision
1): at most 2^58 actions, and a clock that ends within 2^61 milliseconds.
The restored clock counts: a restart keeps the persistent clock and its
absolute expiration times (RFC 2131 section 3.3, `serverInitial`). -/
def ServerRealistic (now : Nat) (acts : List ServerAction) : Prop :=
  acts.length ≤ 2 ^ 58 ∧ now + serverTicks acts ≤ 2 ^ 61

/-- A server action's own data fits the machine (decision 1): a received
message is the engine message of a deliverable payload's reading, as for
the client. A probe carries an IPv4 address and a result; the other
actions carry a count of milliseconds or nothing. -/
def _root_.DhcpEngineSpec.ServerAction.Fits : ServerAction → Prop
  | .receive r => ∃ b w, Deliverable b w ∧ ofWire w = some r.message
  | _ => True

/-- A client key a machine holds: its octets fit. -/
def _root_.DhcpEngineSpec.ClientKey.Fits : ClientKey → Prop
  | .clientId id => ListFits id
  | .hw _ address => ListFits address

/-- Configuration parameters a machine holds: the list and every value fit. -/
def ParametersFit (ps : List Parameter) : Prop :=
  ListFits ps ∧ ∀ p ∈ ps, p.value.Fits

/-- A committed binding a machine holds: its key and parameters fit, its
times are 64-bit millisecond values, its timers 32-bit seconds. -/
def _root_.DhcpEngineSpec.Binding.Fits (b : Binding) : Prop :=
  b.key.Fits ∧ b.pool < 2 ^ 32 ∧ b.committedAt < 2 ^ 64 ∧ (∀ t ∈ b.expires, t < 2 ^ 64) ∧
  (∀ d ∈ b.renewalTime, DurationFits d) ∧ (∀ d ∈ b.rebindingTime, DurationFits d) ∧
  ParametersFit b.parameters

/-- Every binding expires less than 2^32 seconds after `now`, so its whole
seconds left (`remaining`) fit the 32-bit lease time field (RFC 2132
section 9.2). A server's own bindings are of this kind: each expiry is a
commit time plus a lease time of 32-bit seconds, and the clock only
grows: every spec step keeps the bound and every database a run persists
meets it (`ServerExpiries.transition_fit`, `ServerExpiries.run_fit_of_fits`). -/
def ExpiriesFit (now : Nat) (bindings : List Binding) : Prop :=
  ∀ b ∈ bindings, ∀ t ∈ b.expires, t < now + 2 ^ 32 * 1000

/-- A restored database a machine holds (decision 1): the clock is within
the realistic horizon (`ServerRealistic`), the lists fit, every binding
fits, and every expiry is less than 2^32 seconds ahead (`ExpiriesFit`). -/
def DatabaseFits (now : Nat) (committed : List Binding) (unavailable : List IPv4) : Prop :=
  now ≤ 2 ^ 61 ∧ ListFits committed ∧ ListFits unavailable ∧ (∀ b ∈ committed, b.Fits) ∧
    ExpiriesFit now committed

/-- An address pool a machine holds. -/
def _root_.DhcpEngineSpec.Pool.Fits (p : Pool) : Prop :=
  ListFits p.addresses ∧ DurationFits p.defaultLease ∧ DurationFits p.maximumLease ∧
  (∀ d ∈ p.renewalTime, DurationFits d) ∧ (∀ d ∈ p.rebindingTime, DurationFits d)

/-- A server configuration a machine holds (decision 1). Every list,
octet string, key, value and duration fits, and the pool indices are
32-bit counts. The hold time is at most 2^62 ms and the capacities are
32-bit counts. The recognition of Host Requirements parameters is a
function of one octet, which an implementation holds as a 256-entry
table. -/
def _root_.DhcpEngineSpec.ServerConfig.Fits (c : ServerConfig) : Prop :=
  ListFits c.addresses ∧ ListFits c.pools ∧ (∀ p ∈ c.pools, p.Fits) ∧
  ListFits c.interfacePools ∧ ListFits c.relayPools ∧
  ListFits c.reachableIdentifiers ∧
  (∀ e ∈ c.reachableIdentifiers, e.1 < 2 ^ 32 ∧ ListFits e.2) ∧
  (∀ l ∈ c.registeredClients, ListFits l ∧ ∀ k ∈ l, k.Fits) ∧
  ListFits c.addressOverrides ∧ (∀ e ∈ c.addressOverrides, e.1.Fits) ∧
  ListFits c.probesDisabled ∧ (∀ i ∈ c.probesDisabled, i < 2 ^ 32) ∧
  ListFits c.renewalAuthority ∧ (∀ i ∈ c.renewalAuthority, i < 2 ^ 32) ∧
  c.offerMilliseconds ≤ 2 ^ 62 ∧
  ListFits c.clientLeaseDurations ∧
  (∀ e ∈ c.clientLeaseDurations, e.1.Fits ∧ DurationFits e.2) ∧
  ParametersFit c.explicitDefaults ∧
  ListFits c.clientParameters ∧ (∀ e ∈ c.clientParameters, e.1.Fits ∧ ParametersFit e.2) ∧
  ListFits c.classParameters ∧ (∀ e ∈ c.classParameters, ListFits e.1 ∧ ParametersFit e.2) ∧
  ListFits c.subnetParameters ∧
  (∀ e ∈ c.subnetParameters, e.1 < 2 ^ 32 ∧ ParametersFit e.2) ∧
  ListFits c.serverName ∧ ListFits c.bootFile ∧
  c.outputCapacity < 2 ^ 32 ∧ c.offerCapacity < 2 ^ 32

/-- A client implementation over its own state `σ`. `view` is the spec
state it stands for. Rust: the client engine with its `step` over the
actions, and the adapter's `receive` (a UDP payload from port 68) and
`send` (a drained send, as a datagram). `supports` and `admits` are its
supported domain (decision 1); a model over the spec state takes
everything. A step's observation is `none` when the implementation
refuses the action (fail closed); `ClientObligations.refuse` says when. -/
structure Client (σ : Type) where
  start : σ
  step : Entropy → σ → ClientAction → Option ClientObservation × σ
  view : σ → ClientState
  receive : Bytes → Option Message
  send : Send → Option Dhcp.Interface.Outgoing
  /-- The configurations the implementation takes. -/
  supports : ClientConfig → Prop := fun _ => True
  /-- The actions the implementation takes from a state. -/
  admits : ClientState → ClientAction → Prop := fun _ _ => True

/-- The client states reached from `start` by actions in the
implementation's domain: enabled actions, and refused ones (no allowed
transition), so a run goes on after a refusal. -/
inductive Client.Reachable {σ : Type} (impl : Client σ) (c : ClientConfig) (r : Entropy) :
    σ → Prop where
  | start : Client.Reachable impl c r impl.start
  | step {st : σ} {a : ClientAction} : Client.Reachable impl c r st →
      impl.admits (impl.view st) a →
      (∃ o t, ClientTransition c r (impl.view st) a o t) →
      Client.Reachable impl c r (impl.step r st a).2
  | refused {st : σ} {a : ClientAction} : Client.Reachable impl c r st →
      impl.admits (impl.view st) a →
      (¬ ∃ o t, ClientTransition c r (impl.view st) a o t) →
      Client.Reachable impl c r (impl.step r st a).2

/-- A server implementation over its own state `σ`. `start` restarts from
the persistent clock and the committed database. Rust: the server engine
with its `step`, and the adapter's `receive` (a datagram from port 67) and
`send` (a drained send, with the wire request it answers). `supports`,
`restores` and `admits` are its supported domain (decision 1): the
configurations, the restarts and the actions from a state it takes; a
model over the spec state takes everything. A step's observation is
`none` when the implementation refuses the action (fail closed);
`ServerObligations.refuse` says when. A refusal is not `.blocked`: a
blocked receive or probe is an allowed transition that hands the input
back, a refused action has no allowed transition at all. -/
structure Server (σ : Type) where
  start : (now : Nat) → (committed : List Binding) → (unavailable : List IPv4) → σ
  step : Entropy → σ → ServerAction → Option ServerObservation × σ
  view : σ → ServerState
  receive : Inbound → Option Received
  send : Dhcp.Message → Send → Option Dhcp.Interface.Outgoing
  /-- The configurations the implementation takes. -/
  supports : ServerConfig → Prop := fun _ => True
  /-- The restarts the implementation takes. -/
  restores : Nat → List Binding → List IPv4 → Prop := fun _ _ _ => True
  /-- The actions the implementation takes from a state. -/
  admits : ServerState → ServerAction → Prop := fun _ _ => True

/-- The server states reached from a restart by actions in the
implementation's domain: enabled actions, and refused ones (no allowed
transition), so a run goes on after a refusal. -/
inductive Server.Reachable {σ : Type} (impl : Server σ) (c : ServerConfig) (r : Entropy)
    (now : Nat) (committed : List Binding) (unavailable : List IPv4) : σ → Prop where
  | start : Server.Reachable impl c r now committed unavailable (impl.start now committed unavailable)
  | step {st : σ} {a : ServerAction} : Server.Reachable impl c r now committed unavailable st →
      impl.admits (impl.view st) a →
      (∃ o t, ServerTransition c r (impl.view st) a o t) →
      Server.Reachable impl c r now committed unavailable (impl.step r st a).2
  | refused {st : σ} {a : ServerAction} : Server.Reachable impl c r now committed unavailable st →
      impl.admits (impl.view st) a →
      (¬ ∃ o t, ServerTransition c r (impl.view st) a o t) →
      Server.Reachable impl c r now committed unavailable (impl.step r st a).2

/-- An implementation over the spec state whose step meets
`ClientCorrect`, reported with an observation when the action is enabled
and as a refusal (`none`) otherwise, its state always the given step's,
meets the `start`, `step` and `refuse` obligations. The state after a
refusal is the given step's own, so `refuse` rests on `ClientCorrect`. -/
theorem ClientObligations.of_correct {c : ClientConfig}
    {step : Entropy → ClientState → ClientAction → ClientObservation × ClientState}
    (receive : Bytes → Option Message) (send : Send → Option Dhcp.Interface.Outgoing)
    (h : ClientCorrect c step) :
    let impl : Client ClientState :=
      { start := {}
        step := fun r s a => open Classical in
          (if ∃ o t, ClientTransition c r s a o t then some (step r s a).1 else none,
            (step r s a).2)
        view := id, receive, send }
    impl.view impl.start = {} ∧
    (∀ r st a, impl.Reachable c r st →
      (∃ o t, ClientTransition c r (impl.view st) a o t) →
      ∃ o, (impl.step r st a).1 = some o ∧
        ClientTransition c r (impl.view st) a o (impl.view (impl.step r st a).2)) ∧
    ∀ r st a, impl.Reachable c r st →
      (¬ ∃ o t, ClientTransition c r (impl.view st) a o t) →
      (impl.step r st a).1 = none ∧ impl.view (impl.step r st a).2 = impl.view st := by
  intro impl
  have taken : ∀ r st a, (∃ o t, ClientTransition c r st a o t) →
      impl.step r st a = (some (step r st a).1, (step r st a).2) := by
    intro r st a en
    simp only [impl, en, ↓reduceIte]
  have refused : ∀ r st a, (¬ ∃ o t, ClientTransition c r st a o t) →
      impl.step r st a = (none, (step r st a).2) := by
    intro r st a dis
    simp only [impl, dis, ↓reduceIte]
  have run : ∀ r st, impl.Reachable c r st → ∃ acts obs, ClientRun c r acts obs st := by
    intro r st hr
    induction hr with
    | start => exact ⟨[], [], .nil h.1⟩
    | @step st a _ _ en ih =>
      obtain ⟨acts, obs, hrun⟩ := ih
      rw [taken r st a en]
      exact ⟨_, _, .append hrun (h.2.1 r acts obs _ hrun _ en)⟩
    | @refused st a _ _ dis ih =>
      obtain ⟨acts, obs, hrun⟩ := ih
      rw [refused r st a dis, h.2.2 r acts obs st hrun a dis]
      exact ⟨acts, obs, hrun⟩
  refine ⟨rfl, fun r st a hr en => ?_, fun r st a hr dis => ?_⟩
  · obtain ⟨acts, obs, hrun⟩ := run r st hr
    rw [taken r st a en]
    exact ⟨_, rfl, h.2.1 r acts obs st hrun a en⟩
  · obtain ⟨acts, obs, hrun⟩ := run r st hr
    rw [refused r st a dis]
    exact ⟨rfl, h.2.2 r acts obs st hrun a dis⟩

/-- An implementation over the spec state whose step meets
`ServerCorrect`, reported with an observation when the action is enabled
and as a refusal (`none`) otherwise, its state always the given step's,
meets the `start`, `step` and `refuse` obligations for that restart. -/
theorem ServerObligations.of_correct {c : ServerConfig} {now : Nat}
    {committed : List Binding} {unavailable : List IPv4}
    {step : Entropy → ServerState → ServerAction → ServerObservation × ServerState}
    (receive : Inbound → Option Received)
    (send : Dhcp.Message → Send → Option Dhcp.Interface.Outgoing)
    (h : ServerCorrect c now committed unavailable step) :
    let impl : Server ServerState :=
      { start := serverInitial
        step := fun r s a => open Classical in
          (if ∃ o t, ServerTransition c r s a o t then some (step r s a).1 else none,
            (step r s a).2)
        view := id, receive, send }
    impl.view (impl.start now committed unavailable) = serverInitial now committed unavailable ∧
    (∀ r st a, impl.Reachable c r now committed unavailable st →
      (∃ o t, ServerTransition c r (impl.view st) a o t) →
      ∃ o, (impl.step r st a).1 = some o ∧
        ServerTransition c r (impl.view st) a o (impl.view (impl.step r st a).2)) ∧
    ∀ r st a, impl.Reachable c r now committed unavailable st →
      (¬ ∃ o t, ServerTransition c r (impl.view st) a o t) →
      (impl.step r st a).1 = none ∧ impl.view (impl.step r st a).2 = impl.view st := by
  intro impl
  have taken : ∀ r st a, (∃ o t, ServerTransition c r st a o t) →
      impl.step r st a = (some (step r st a).1, (step r st a).2) := by
    intro r st a en
    simp only [impl, en, ↓reduceIte]
  have refused : ∀ r st a, (¬ ∃ o t, ServerTransition c r st a o t) →
      impl.step r st a = (none, (step r st a).2) := by
    intro r st a dis
    simp only [impl, dis, ↓reduceIte]
  have run : ∀ r st, impl.Reachable c r now committed unavailable st →
      ∃ acts obs, ServerRun c r now committed unavailable acts obs st := by
    intro r st hr
    induction hr with
    | start => exact ⟨[], [], .nil h.1 h.2.1⟩
    | @step st a _ _ en ih =>
      obtain ⟨acts, obs, hrun⟩ := ih
      rw [taken r st a en]
      exact ⟨_, _, .append hrun (h.2.2.1 r acts obs _ _ hrun en)⟩
    | @refused st a _ _ dis ih =>
      obtain ⟨acts, obs, hrun⟩ := ih
      rw [refused r st a dis, h.2.2.2 r acts obs st a hrun dis]
      exact ⟨acts, obs, hrun⟩
  refine ⟨rfl, fun r st a hr en => ?_, fun r st a hr dis => ?_⟩
  · obtain ⟨acts, obs, hrun⟩ := run r st hr
    rw [taken r st a en]
    exact ⟨_, rfl, h.2.2.1 r acts obs st a hrun en⟩
  · obtain ⟨acts, obs, hrun⟩ := run r st hr
    rw [refused r st a dis]
    exact ⟨rfl, h.2.2.2 r acts obs st a hrun dis⟩

/-- The client adapter's receive: decode, then project. -/
def receiveWith (dec : Dhcp.Interface.Decoder) (b : Bytes) : Option Message :=
  match dec b with
  | .ok w => ofWire w
  | .error _ => none

/-- A decoder that reports `Dhcp.Deviation.opMismatch` as an error.
`Dhcp.DecoderCorrect` lets a decoder accept a payload with any deviation;
the engine's adapter takes every one but this. -/
def RejectsOpMismatch (dec : Dhcp.Interface.Decoder) : Prop :=
  ∀ b w, dec b = .ok w → Deliverable b w

/-- With a decoder that meets `Dhcp.DecoderCorrect` and rejects an 'op'
mismatch, `receiveWith` meets the client's receive obligations. -/
theorem receiveWith_obligations {dec : Dhcp.Interface.Decoder} (h : Dhcp.DecoderCorrect dec)
    (hs : RejectsOpMismatch dec) :
    (∀ b m, receiveWith dec b = some m → ∃ w, Deliverable b w ∧ ofWire w = some m) ∧
    (∀ b w m, Dhcp.Conforms b w → ofWire w = some m → receiveWith dec b = some m) := by
  refine ⟨fun b m hr => ?_, fun b w m hc hw => ?_⟩
  · unfold receiveWith at hr
    revert hr
    cases hd : dec b with
    | ok w => intro hr; exact ⟨w, hs b w hd, hr⟩
    | error _ => intro hr; cases hr
  · unfold receiveWith
    rw [decoder_conforming h hc]
    exact hw

/-! ### Checks

The RFC 2131 Figure 3 DISCOVER of the protocol spec's examples, as the
engine reads it; and a wire message whose option 54 is three octets long,
which `ofWire` reads without a server identifier and which `ReadsAll`
therefore rejects as a wire message for a send. Then an offer whose
parameters the engine orders domain name servers (6) before the router
(3), as a client that asks for 6 then 3 gets them: `ofWire` lists them
by code, and the wire message still means the offer. -/

example : ofWire Dhcp.Examples.discoverMessage = some
    { msgType := .discover, htype := 1, hwAddr := [2, 0, 0, 0, 0, 1], xid := 0x12345678,
      broadcast := true } := by decide +kernel

example : ClientWire
    { msgType := .discover, htype := 1, hwAddr := [2, 0, 0, 0, 0, 1], xid := 0x12345678,
      broadcast := true } Dhcp.Examples.discoverMessage := by
  refine ⟨Means.of_ofWire (by decide +kernel), fun c hc => ?_, fun c v hk hv => ?_,
    rfl, rfl, rfl, rfl⟩
  · have : c = 53 := by
      revert hc
      unfold Dhcp.Message.has Dhcp.Examples.discoverMessage
      revert c
      decide +kernel
    exact Or.inr (Or.inl this)
  · have hc : c = 53 := by
      have hs : (Dhcp.Examples.discoverMessage.opts c).isSome := by rw [hv]; rfl
      clear hk hv
      revert hs
      unfold Dhcp.Examples.discoverMessage
      revert c
      decide +kernel
    subst hc
    exact absurd hk (by decide +kernel)

private def badServerId : Dhcp.Message :=
  { Dhcp.Examples.discoverMessage with opts := Dhcp.collect [(53, [1]), (54, [10, 0, 0])] }

example : (ofWire badServerId).map (·.serverId) = some none := by decide +kernel

example : ¬ ReadsAll badServerId := by
  intro h
  have := h 54 (by decide +kernel)
  revert this
  decide +kernel

private def routerDnsOffer : Dhcp.Message :=
  { Dhcp.Examples.discoverMessage with
    op := .bootReply
    opts := Dhcp.collect [(53, [2]), (3, [10, 0, 0, 1]), (6, [10, 0, 0, 2])] }

private def dnsFirstOffer : Message :=
  { msgType := .offer, htype := 1, hwAddr := [2, 0, 0, 0, 0, 1], xid := 0x12345678,
    broadcast := true,
    parameters := [⟨6, .addrs [0x0A000002]⟩, ⟨3, .addrs [0x0A000001]⟩] }

example : ofWire routerDnsOffer ≠ some dnsFirstOffer := by decide +kernel

example : Means routerDnsOffer dnsFirstOffer :=
  ⟨[⟨3, .addrs [0x0A000001]⟩, ⟨6, .addrs [0x0A000002]⟩], by decide +kernel, .swap _ _ _⟩

/-! A DHCPDISCOVER whose host name (option 12) has an underscore, against
the RFC 1035 §2.3.1 character set that RFC 2132 §3.14 names. Its reading
has the one deviation `badValue 12`, no 'op' mismatch, so it may be
delivered; `ofWire` leaves the host name out. Then a DHCPNAK 'message'
(option 56) of "bad" with a trailing NUL, which the engine reads without
the NUL (RFC 2132 §2). -/

private def underscoreHostDiscover : Bytes :=
  Dhcp.Examples.discover.dropLast ++ [12, 3, 97, 95, 98, 255]

private def underscoreHostEngine : Message :=
  { msgType := .discover, htype := 1, hwAddr := [2, 0, 0, 0, 0, 1], xid := 0x12345678,
    broadcast := true }

example : (Dhcp.decode underscoreHostDiscover).map (fun r => (ofWire r.msg, r.deviations)) =
    .ok (some underscoreHostEngine, [.badValue 12]) := by decide +kernel

private def nulMessageNak : Dhcp.Message :=
  { Dhcp.Examples.discoverMessage with
    op := .bootReply
    opts := Dhcp.collect [(53, [6]), (56, [98, 97, 100, 0])] }

example : (ofWire nulMessageNak).map (·.diagnostic) = some (some [98, 97, 100]) := by
  decide +kernel

/-! The same DHCPNAK is not a wire message the engine may send: its text
keeps the NUL the engine message does not have. -/

example : ¬ Dhcp.Interface.TextNulFree nulMessageNak := by
  intro h
  exact h 56 [98, 97, 100, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Obligations -/

/-- What a client implementation proves for the configuration `c`, at
whatever capacities it has: every obligation of `ClientObligations` but
`supportsRealistic`. -/
structure ClientLaws {σ : Type} (c : ClientConfig) (impl : Client σ) : Prop where
  /-- It starts in the initial state. -/
  start : impl.view impl.start = {}
  /-- With a sound configuration the implementation supports, at every
  reachable state an enabled action in its domain is taken (an
  observation) with an allowed transition, for every entropy source. -/
  step : c.Sound → impl.supports c → ∀ r st a, impl.Reachable c r st →
    impl.admits (impl.view st) a →
    (∃ o t, ClientTransition c r (impl.view st) a o t) →
    ∃ o, (impl.step r st a).1 = some o ∧
      ClientTransition c r (impl.view st) a o (impl.view (impl.step r st a).2)
  /-- With a sound configuration the implementation supports, at every
  reachable state an action in its domain with no allowed transition is
  refused (no observation), and the state it stands for is unchanged. -/
  refuse : c.Sound → impl.supports c → ∀ r st a, impl.Reachable c r st →
    impl.admits (impl.view st) a →
    (¬ ∃ o t, ClientTransition c r (impl.view st) a o t) →
    (impl.step r st a).1 = none ∧ impl.view (impl.step r st a).2 = impl.view st
  /-- The domain leaves out only machine limits: after every spec run, an
  action that keeps the run realistic and whose data fits is in it. -/
  admitsRealistic : ∀ r acts os s a, ClientRun c r acts os s →
    ClientRealistic (acts ++ [a]) → a.Fits c → impl.admits s a
  /-- A received message is the projection of a deliverable payload's
  reading: deviations the protocol lets a decoder accept may pass, an
  'op' that does not match the message type does not. -/
  receiveSound : ∀ b m, impl.receive b = some m →
    ∃ w, Deliverable b w ∧ ofWire w = some m
  /-- A conforming payload is received. -/
  receiveConforming : ∀ b w m, Dhcp.Conforms b w → ofWire w = some m →
    impl.receive b = some m
  /-- A datagram sent is correct for the send. -/
  sendSound : ∀ x o, impl.send x = some o → ClientDatagram x.message x.dest o
  /-- A send that has a correct datagram is sent. -/
  sendComplete : ∀ x, (∃ o, ClientDatagram x.message x.dest o) → (impl.send x).isSome

/-- What a client implementation proves for the configuration `c`: the
laws, and every sound configuration a machine holds is supported. -/
structure ClientObligations {σ : Type} (c : ClientConfig) (impl : Client σ) : Prop
    extends ClientLaws c impl where
  /-- The supported configurations leave out only machine and
  representation limits: every sound configuration a machine holds is
  supported. -/
  supportsRealistic : c.Sound → c.Fits → impl.supports c

/-- Under the laws, with a sound configuration the implementation
supports, every reachable state stands for the end state of a spec run:
an enabled step appends its transition, a refusal leaves the state it
stands for unchanged. -/
theorem ClientLaws.reachable_run {σ : Type} {c : ClientConfig} {impl : Client σ}
    (laws : ClientLaws c impl) (sound : c.Sound) (supported : impl.supports c) {r : Entropy}
    {st : σ} (reachable : impl.Reachable c r st) :
    ∃ acts os, ClientRun c r acts os (impl.view st) := by
  induction reachable with
  | start => rw [laws.start]; exact ⟨[], [], .nil sound⟩
  | @step st a hr admitted enabled ih =>
    obtain ⟨acts, os, run⟩ := ih
    obtain ⟨o, -, step⟩ := laws.step sound supported r st a hr admitted enabled
    exact ⟨_, _, .append run step⟩
  | @refused st a hr admitted disabled ih =>
    rw [(laws.refuse sound supported r st a hr admitted disabled).2]
    exact ih

/-- What a server implementation proves for the configuration `c`, at
whatever capacities it has: every obligation of `ServerObligations` but
`supportsRealistic` and `restoresRealistic`. -/
structure ServerLaws {σ : Type} (c : ServerConfig) (impl : Server σ) : Prop where
  /-- A restart the implementation takes starts in `serverInitial`. -/
  start : ∀ now committed unavailable, impl.restores now committed unavailable →
    impl.view (impl.start now committed unavailable) = serverInitial now committed unavailable
  /-- With a sound configuration the implementation supports, at every
  state reachable from a restart it takes with a sound database, an
  enabled action in its domain is taken (an observation) with an allowed
  transition, for every entropy source. -/
  step : c.Sound → impl.supports c → ∀ r now committed unavailable st a,
    DatabaseSound now committed unavailable → impl.restores now committed unavailable →
    impl.Reachable c r now committed unavailable st → impl.admits (impl.view st) a →
    (∃ o t, ServerTransition c r (impl.view st) a o t) →
    ∃ o, (impl.step r st a).1 = some o ∧
      ServerTransition c r (impl.view st) a o (impl.view (impl.step r st a).2)
  /-- Under the same premises, an action in the domain with no allowed
  transition is refused (no observation), and the state it stands for is
  unchanged. -/
  refuse : c.Sound → impl.supports c → ∀ r now committed unavailable st a,
    DatabaseSound now committed unavailable → impl.restores now committed unavailable →
    impl.Reachable c r now committed unavailable st → impl.admits (impl.view st) a →
    (¬ ∃ o t, ServerTransition c r (impl.view st) a o t) →
    (impl.step r st a).1 = none ∧ impl.view (impl.step r st a).2 = impl.view st
  /-- The domain leaves out only machine limits: after every spec run from
  a restart, an action that keeps the run realistic and whose data fits
  is in it. -/
  admitsRealistic : ∀ r now committed unavailable acts os s a,
    ServerRun c r now committed unavailable acts os s →
    ServerRealistic now (acts ++ [a]) → a.Fits → impl.admits s a
  /-- A received message is the projection of a deliverable payload's
  reading, with the lower layer's context: deviations the protocol lets a
  decoder accept may pass, an 'op' that does not match the message type
  does not. -/
  receiveSound : ∀ i x, impl.receive i = some x →
    (∃ w, Deliverable i.payload w ∧ ofWire w = some x.message) ∧
      x.interfaceAddress = i.interfaceAddress ∧ x.directUnicastPossible = i.directUnicastPossible
  /-- A conforming payload is received. -/
  receiveConforming : ∀ i w m, Dhcp.Conforms i.payload w → ofWire w = some m →
    impl.receive i = some ⟨m, i.interfaceAddress, i.directUnicastPossible⟩
  /-- A datagram sent is correct for the reply and the wire request it
  answers. -/
  sendSound : ∀ req x o, impl.send req x = some o → ServerDatagram req x.message x.dest o
  /-- A reply that has a correct datagram is sent. -/
  sendComplete : ∀ req x, (∃ o, ServerDatagram req x.message x.dest o) →
    (impl.send req x).isSome

/-- What a server implementation proves for the configuration `c`: the
laws, every sound configuration a machine holds is supported, and every
sound restored database a machine holds is restored. -/
structure ServerObligations {σ : Type} (c : ServerConfig) (impl : Server σ) : Prop
    extends ServerLaws c impl where
  /-- The supported configurations leave out only machine and
  representation limits. -/
  supportsRealistic : c.Sound → c.Fits → impl.supports c
  /-- The restarts leave out only machine and representation limits. -/
  restoresRealistic : ∀ now committed unavailable, DatabaseSound now committed unavailable →
    DatabaseFits now committed unavailable → impl.restores now committed unavailable

/-- Under the laws, with a sound configuration the implementation
supports and a restart it takes, every reachable state stands for the end
state of a spec run: an enabled step appends its transition, a refusal
leaves the state it stands for unchanged. -/
theorem ServerLaws.reachable_run {σ : Type} {c : ServerConfig} {impl : Server σ}
    (laws : ServerLaws c impl) (sound : c.Sound) (supported : impl.supports c) {r : Entropy}
    {now : Nat} {committed : List Binding} {unavailable : List IPv4}
    (database : DatabaseSound now committed unavailable)
    (restored : impl.restores now committed unavailable) {st : σ}
    (reachable : impl.Reachable c r now committed unavailable st) :
    ∃ acts os, ServerRun c r now committed unavailable acts os (impl.view st) := by
  induction reachable with
  | start =>
    rw [laws.start now committed unavailable restored]
    exact ⟨[], [], .nil sound database⟩
  | @step st a hr admitted enabled ih =>
    obtain ⟨acts, os, run⟩ := ih
    obtain ⟨o, -, step⟩ := laws.step sound supported r now committed unavailable st a
      database restored hr admitted enabled
    exact ⟨_, _, .append run step⟩
  | @refused st a hr admitted disabled ih =>
    rw [(laws.refuse sound supported r now committed unavailable st a database restored hr
      admitted disabled).2]
    exact ih

end Interface

end DhcpEngineSpec
