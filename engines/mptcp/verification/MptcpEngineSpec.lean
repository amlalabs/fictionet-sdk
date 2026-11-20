import MptcpProtoSpec.EngineWire
import MptcpEngineSpec.ProtocolRules
import TcpProtoSpec

/-!
# The MPTCP engine: its choices, limits and interface

RFC 8684's rules have one copy, the protocol specification:

* `MptcpProtoSpec`: option codecs, wire values, tokens, IDSNs, HMACs and the
  DSS checksum (`decode`, `Encodes`, `token`, `idsn`, `joinHmac`,
  `dssChecksum`, `dssChecksumValid`, `addAddrHmac`), and the engine's wire
  domain (`MptcpProtoSpec.EngineWire`);
* `MptcpEngineSpec.ProtocolRules` (namespace `MptcpSpec`): connection state,
  negotiation, mappings, the data sequence space, Data ACKs, windows,
  retention, closing, address signals, fallback and the error table, with
  their MUST table.

This file states no rule of its own. It holds what is the engine's: the
choices and limits RFC 8684 leaves to a host, each with the section that
permits it, and the engine's interface (what it takes in and gives out, and
how its options sit in TCP segments). The engine's behavior is judged against
the protocol definitions above with these choices as parameters.

## Choices

| Choice | RFC section that permits it | Definition |
| --- | --- | --- |
| Only version 1 | 8684 3.1 (a host signals the highest version it supports; this RFC defines version 1) | `Config.policy` |
| Only HMAC-SHA256 (bit H) | 8684 3.1 ("an implementation that only supports this method MUST set bit H to 1") | `Config.policy`, `Config.flags`, `flags_senderOk` |
| Administrator turns checksums off | 8684 3.1, flag A | `Config.administratorNoChecksum`, `Config.policy` |
| Refuse to use checksums the peer requires | 8684 3.1 (the host then falls back) | `Config.acceptsChecksums`, `Config.policy` |
| Set flag C | 8684 3.1 | `Config.noJoin`, `Config.flags` |
| Refuse JOINs by local policy | 8684 3.2 | `Config.acceptJoins` |
| Subflow limit | 8684 3.2, 3.9.2 | `Config.maxSubflows`, `ValidConfig` |
| MP_TCPRST T flag | 8684 3.6 | `Config.resetTransient` |
| RST for subflows with queued data after DATA_FIN | 8684 3.3.3 | `Config.resetQueuedAfterDataFin` |
| Receive and send buffer sizes | 8684 3.3.4, 3.3.5; RFC 7323 2.3 | `Config.receiveBuffer`, `Config.sendBuffer`, `receiveWindowMax`, `ValidConfig` (`SendBufferSizeOk`) |
| JOIN handshake R2 as a time | 8684 3.2; RFC 9293 3.8.3 | `Config.joinTimeoutMs`, `joinTimeoutMinMs`, `ValidConfig` |
| MP_FASTCLOSE retransmissions | 8684 3.5 | `Config.fastCloseLimit` |
| ADD_ADDR resend interval | 8684 3.4.1 | `Config.addressRetryMs` |
| Keepalive wait before closing a removed path | 8684 3.4.2 | `Config.keepaliveMs` |
| Connection-level send timeout | 8684 3.3, 3.3.3 | `Config.connectionTimeoutMs` |
| MSL | 8684 3.3.1; RFC 9293 3.4.2 | `Config.mslMs` |
| At most 27 Address IDs per REMOVE_ADDR | 8684 3.4.2, Appendix A; RFC 9293 3.1; RFC 7323 3.2 | `removeAddrMaxIds`, `removeAddr_fits` |
| Ignore v0 MP_CAPABLE and options the codec rejects | 8684 3.1 (v1-only host); `CapableErrorReaction` | `Interface.optionsOf` |
| Keys from an entropy service that may refuse a draw | 8684 3.1 (`keysHardToGuess`) | `RandomSource`, `RandomSourceHardToGuess` |
-/
namespace MptcpEngine

open MptcpSpec

/-! ## Choices and limits -/

/-- The values RFC 8684 leaves to the host. None is a verdict on a received
segment. -/
structure Config where
  /-- RFC 8684 sections 3.3.4 and 3.3.5: the connection-level receive buffer.
  RFC 7323 section 2.3 bounds it (`receiveWindowMax`). -/
  receiveBuffer : Nat := 65535
  /-- RFC 8684 section 3.3.5: the send buffer, at least the receive buffer
  (`SendBufferSizeOk`). -/
  sendBuffer : Nat := 65535
  /-- RFC 8684 section 3.1, flag A: "unless the system administrator has
  decided that checksums are not required" (`HostPolicy.administratorNoChecksum`). -/
  administratorNoChecksum : Bool := false
  /-- RFC 8684 section 3.1: whether the host uses checksums when the peer
  requires them; if not, it falls back (`HostPolicy.acceptsChecksum`). -/
  acceptsChecksums : Bool := true
  /-- RFC 8684 section 3.2: the host may refuse subflow establishment by local
  policy (`ResponderJoinReply`, its `acceptByPolicy`). -/
  acceptJoins : Bool := true
  /-- RFC 8684 sections 3.2 and 3.9.2: "a limit on the number of subflows it
  will permit". -/
  maxSubflows : Nat := 8
  /-- RFC 8684 section 3.1, flag C: the host will not accept additional
  subflows to the source address and port. -/
  noJoin : Bool := false
  /-- RFC 8684 section 3.6: the T flag the host sets on its MP_TCPRST. -/
  resetTransient : Bool := false
  /-- RFC 8684 section 3.3.3: a subflow with queued data after DATA_FIN is
  acknowledged "MAY be closed with a RST" (`CloseAfterDataFinOk`). -/
  resetQueuedAfterDataFin : Bool := false
  /-- RFC 9293 section 3.8.3, threshold R2 as a time, for the JOIN handshake
  packets (RFC 8684 section 3.2, `PreEstablishedTimeoutOk`). -/
  joinTimeoutMs : Nat := 180000
  /-- RFC 8684 section 3.5: how many times MP_FASTCLOSE is resent ("A
  RECOMMENDED number is 3", `FastCloseTimeoutOk`). -/
  fastCloseLimit : Nat := 3
  /-- RFC 8684 section 3.4.1: the interval before an ADD_ADDR without an echo
  is sent again. -/
  addressRetryMs : Nat := 1000
  /-- RFC 8684 section 3.4.2: how long the host waits for a keepalive response
  before it closes a path (`RemoveAddrKeepaliveOk`). -/
  keepaliveMs : Nat := 1000
  /-- RFC 8684 sections 3.3 and 3.3.3: the implementation-specific
  connection-level send timeout (`CloseView.sendTimeoutExpired`). -/
  connectionTimeoutMs : Nat := 120000
  /-- RFC 8684 section 3.3.1 and RFC 9293 section 3.4.2: the Maximum Segment
  Lifetime (`WideWhenWrapRisk`). -/
  mslMs : Nat := 120000
  deriving DecidableEq, Repr

/-- RFC 9293 section 3.8.3: "R2 for a SYN segment MUST be set large enough to
provide retransmission of the segment for at least 3 minutes" (MUST-23). The
engine uses one R2 for the JOIN SYN, SYN/ACK and third packet, so it takes
this floor, which is above the protocol's `r2MinMs` for the third packet
(`joinTimeoutMinMs_r2`). -/
def joinTimeoutMinMs : Nat := 180000

/-- The engine's floor meets the protocol's R2 floor for the third JOIN
packet. -/
theorem joinTimeoutMinMs_r2 : r2MinMs ≤ joinTimeoutMinMs := by decide

/-- RFC 7323 section 2.3: "the shift count MUST be limited to 14 (which allows
windows of 2^30 = 1 GiB)". RFC 8684 section 3.3.4: the connection-level
receive window is advertised in that window field. -/
def receiveWindowMax : Nat := 2 ^ 30

/-- The limits a configuration keeps. RFC 8684 section 3.3.5: the send buffer
is at least the receive buffer (`SendBufferSizeOk`). RFC 7323 section 2.3:
the receive buffer fits the largest window TCP can advertise. RFC 9293 section
3.8.3: R2 for a SYN is at least three minutes. Timers and the subflow limit
are positive. -/
def ValidConfig (c : Config) : Prop :=
  SendBufferSizeOk c.sendBuffer c.receiveBuffer ∧ c.receiveBuffer ≤ receiveWindowMax ∧
  joinTimeoutMinMs ≤ c.joinTimeoutMs ∧ 0 < c.fastCloseLimit ∧ 0 < c.addressRetryMs ∧
  0 < c.keepaliveMs ∧ 0 < c.connectionTimeoutMs ∧ 0 < c.mslMs ∧ 0 < c.maxSubflows

/-- The protocol's host policy for this configuration. RFC 8684 section 3.1:
the engine supports version 1 only and HMAC-SHA256 (bit H, bit 0 of the v1
crypto bits) only; checksums follow the administrator and acceptance
choices. -/
def Config.policy (c : Config) : HostPolicy :=
  { versions := [1], crypto := fun v => if v = 1 then 1 else 0,
    administratorNoChecksum := c.administratorNoChecksum,
    acceptsChecksum := c.acceptsChecksums }

/-- The MP_CAPABLE flags the engine sends. RFC 8684 section 3.1: A is the
host's own requirement (`HostPolicy.wantsChecksum`), C is the `noJoin`
choice, and the crypto bits are H alone. -/
def Config.flags (c : Config) : FlagsV1 :=
  { checksumRequired := c.policy.wantsChecksum, noNewSubflowsToSource := c.noJoin, crypto := 1 }

/-- The engine's SYN MP_CAPABLE keeps the protocol's sender rule. -/
theorem flags_senderOk (c : Config) : capableSenderOk (.synV1 1 c.flags) := ⟨rfl, rfl⟩

/-- RFC 8684 section 3.4.2 (Length = 3 + n) and Appendix A, RFC 9293 section
3.1 (40 option octets) and RFC 7323 section 3.2 (10 timestamp octets): the
engine sends at most this many Address IDs in one REMOVE_ADDR, so the option
fits beside TCP's timestamps (`removeAddr_fits`). -/
def removeAddrMaxIds : Nat := 27

/-- Every REMOVE_ADDR within the engine's limit has an encoding that fits the
TCP option area beside TCP's timestamps option. `other` stands for the 10
timestamp octets and the padding that ends the options on a 32-bit
boundary. -/
theorem removeAddr_fits (ctx : SegFlags) (ids : Bytes) (nonempty : ids ≠ [])
    (fits : ids.length ≤ removeAddrMaxIds) :
    ∃ other : Bytes, 10 ≤ other.length ∧
      EncodesOptions ctx [.removeAddr ids]
        [[30, UInt8.ofNat (ids.length + 3), 0x40] ++ ids] other := by
  unfold removeAddrMaxIds at fits
  refine ⟨List.replicate (10 + (4 - (ids.length + 13) % 4) % 4) 1, by simp, rfl, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact removeAddr_encodes ctx ids nonempty (by omega)
  · simp
    omega
  · simp
    omega

/-! ## Entropy -/

/-- RFC 8684 sections 3.1 and 3.2: keys and nonces come from an entropy
service as numbered draws. The service may refuse a key draw; a refused index
is never used. -/
structure RandomSource where
  keys : Nat → UInt64
  nonces : Nat → UInt32
  keyAvailable : Nat → Bool := fun _ => true

/-- RFC 8684 section 3.1: "The key MUST be hard to guess." What the engine
assumes of its entropy service: over equally likely seeds, each of the first
`draws` key draws is hard to guess from the keys before it and from every
nonce (the protocol's `keysHardToGuess`); an available draw is within that
range; availability does not depend on the seed. -/
def RandomSourceHardToGuess {Seed : Type} (seeds : List Seed) (draws : Nat)
    (source : Seed → RandomSource) : Prop :=
  keysHardToGuess seeds draws (fun x => (source x).keys) (fun x => (source x).nonces) ∧
  (∀ seed ∈ seeds, ∀ n, (source seed).keyAvailable n = true → n < draws) ∧
  ∀ seed ∈ seeds, ∀ other ∈ seeds, ∀ n,
    (source seed).keyAvailable n = (source other).keyAvailable n

/-! ## What the engine takes in and gives out -/

/-- RFC 8684 sections 3 and 4: a TCP segment on a subflow as the engine reads
or writes it. Sequence positions are relative to the subflow's initial
sequence numbers (the SYN is 0); the window is scaled. -/
structure Segment where
  path : Nat
  tuple : Tuple
  syn : Bool := false
  ack : Bool := true
  rst : Bool := false
  fin : Bool := false
  seq : Nat := 1
  subAck : Nat := 1
  window : Nat := 0
  urgent : Option Nat := none
  data : Bytes := []
  options : List MptcpOption := []
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.2: a local JOIN command: its endpoint pair and Address
IDs. -/
structure Join where
  path : Nat
  tuple : Tuple
  localId : UInt8
  remoteId : UInt8
  backup : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.3.1 and 3.3.3: a scheduler's choice of what to send
next: the subflow, the data sequence and subflow positions, the count of
octets, the mapping length, and which of the mapping, Data ACK, DATA_FIN and
TCP FIN go with it. Which subflow carries which data is the host's (section
3.3.8 and section 4). -/
structure Dispatch where
  path : Nat
  dsn : Nat
  ssn : Nat
  count : Nat
  mappingLength : Nat
  includeMapping : Bool := true
  includeAck : Bool := true
  dataFin : Bool := false
  tcpFin : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.5: the two ways to close fast, option A (keep one path
for the MP_FASTCLOSE exchange) and option R (reset every subflow). -/
inductive FastMode where
  | ack (path : Nat)
  | rst
  deriving DecidableEq, Repr

/-- TCP's state on a subflow after an event: the acknowledged and next
expected relative positions and the scaled send window. -/
structure TcpProgress where
  acknowledged : Nat
  receiveNext : Nat
  sendWindow : Nat
  deriving DecidableEq, Repr

/-- Why the engine refused an application command. -/
inductive Rejection where
  | invalidInput
  /-- TCP already owns or is opening this local and remote socket pair. -/
  | tupleInUse
  /-- A transmission whose options the codec cannot write. -/
  | unsendable
  /-- The requested subflow is beyond the configured limit. Retry later. -/
  | busy
  deriving DecidableEq, Repr

/-- What the engine gives out: TCP requests and application events. -/
inductive Output where
  | transmit (packet : Segment)
  | opened (original : Tuple) (multipath : Bool)
  | received (bytes : Bytes)
  | urgent (offset : Nat)
  | eof
  | closed
  | failed
  | refused (reason : Rejection)
  | keepalive (path : Nat)
  | congestionAck (path : Nat) (subAck : Nat)
  deriving DecidableEq, Repr

/-- What the engine takes in: application commands, local path and address
commands, TCP segments and events, millisecond ticks, and `drain`, which
takes the output queue. -/
inductive Input where
  /-- RFC 8684 section 3.1: the keys of the host's other live connections,
  given immediately before a key draw. Applications cannot supply it. -/
  | liveKeys (keys : List UInt64)
  | listen
  | open (tuple : Tuple)
  | packet (value : Segment) (retainAddress : Bool)
  | send (bytes : Bytes)
  | dispatch (choice : Dispatch)
  | join (value : Join)
  | receive (count : Nat)
  | close
  | fastClose (mode : FastMode)
  | advertise (path : Nat) (value : AddAddr)
  | remove (path : Nat) (ids : List UInt8)
  | priority (path : Nat) (backup : Bool)
  | handshakeAckError (observedAck : Nat)
  | tcpRto (path milliseconds : Nat)
  | tcpProgress (path : Nat) (progress : TcpProgress)
  | recoverSingle (path : Nat)
  | addressInvalid (path : Nat) (id : UInt8)
  | failed (path : Nat)
  | pathClosed (path : Nat)
  | tick
  | drain
  deriving DecidableEq, Repr

/-! ## Interface

The engine's options and the codec's, and where they sit in a TCP segment
(`TcpProtoSpec.Segment`). -/
namespace Interface

/-! ### Option domains -/

/-- RFC 8684 §3.1: the v1 MP_CAPABLE forms. The v0 forms of RFC 6824 have no
engine value. -/
def capableOfWire : MptcpSpec.Capable → Option MptcpEngine.Capable
  | .synV1 v f => some (.synV1 v f)
  | .synAckV1 f k => some (.synAckV1 f k)
  | .ackV1 f a b => some (.ackV1 f a b)
  | .ackDataV1 f a b l c => some (.ackDataV1 f a b l c)
  | .synV0 .. | .synAckV0 .. | .ackV0 .. => none

/-- The wire value of an engine MP_CAPABLE. -/
def capableToWire : MptcpEngine.Capable → MptcpSpec.Capable
  | .synV1 v f => .synV1 v f
  | .synAckV1 f k => .synAckV1 f k
  | .ackV1 f a b => .ackV1 f a b
  | .ackDataV1 f a b l c => .ackDataV1 f a b l c

/-- The engine value of a decoded option: the same option, except that a v0
MP_CAPABLE has none. -/
def ofWire : MptcpSpec.MptcpOption → Option MptcpEngine.MptcpOption
  | .capable c => (capableOfWire c).map .capable
  | .joinSyn b i t n => some (.joinSyn b i t n)
  | .joinSynAck b i m n => some (.joinSynAck b i m n)
  | .joinAck m => some (.joinAck m)
  | .dss d => some (.dss d)
  | .addAddr a => some (.addAddr a)
  | .removeAddr ids => some (.removeAddr ids)
  | .prio b => some (.prio b)
  | .fail d => some (.fail d)
  | .fastClose k => some (.fastClose k)
  | .tcpRst t r => some (.tcpRst t r)
  | .experimental l p => some (.experimental l p)

/-- The value the codec writes for an engine option. -/
def toWire : MptcpEngine.MptcpOption → MptcpSpec.MptcpOption
  | .capable c => .capable (capableToWire c)
  | .joinSyn b i t n => .joinSyn b i t n
  | .joinSynAck b i m n => .joinSynAck b i m n
  | .joinAck m => .joinAck m
  | .dss d => .dss d
  | .addAddr a => .addAddr a
  | .removeAddr ids => .removeAddr ids
  | .prio b => .prio b
  | .fail d => .fail d
  | .fastClose k => .fastClose k
  | .tcpRst t r => .tcpRst t r
  | .experimental l p => .experimental l p

theorem ofWire_toWire (o : MptcpEngine.MptcpOption) : ofWire (toWire o) = some o := by
  cases o <;> first | rfl | (rename_i c; cases c <;> rfl)

theorem toWire_of_ofWire {w : MptcpSpec.MptcpOption} {o : MptcpEngine.MptcpOption}
    (h : ofWire w = some o) : toWire o = w := by
  cases w
  case capable c => cases c <;> simp [ofWire, capableOfWire] at h <;> subst h <;> rfl
  all_goals (simp [ofWire] at h; subst h; rfl)

/-! ### Options in TCP segments -/

/-- The flags the codec reads and writes the options of `r` against (§3.1,
§3.2). -/
def flagsOf (r : Segment) : SegFlags := ⟨r.syn, r.ack, r.rst⟩

/-- The flags of a TCP segment, as the codec reads them. -/
def tcpFlags (seg : TcpProtoSpec.Segment) : SegFlags :=
  ⟨seg.header.flags.syn, seg.header.flags.ack, seg.header.flags.rst⟩

/-- RFC 9293 §3.1 and RFC 8684 §3: the TCP codec reads kind 30 as an option
it has no format for (`TcpProtoSpec.TcpOption.unknown`). This is the whole
MPTCP option again, Kind and Length included. -/
def optionBytes : TcpProtoSpec.TcpOption → Option Bytes
  | .unknown k d =>
    if k.toNat = mptcpKind then some (k :: UInt8.ofNat (d.length + 2) :: d) else none
  | _ => none

/-- The MPTCP options of a TCP segment, in order. -/
def rawOptions (seg : TcpProtoSpec.Segment) : List Bytes := seg.options.filterMap optionBytes

/-- The TCP option that carries a written MPTCP option: kind 30 and the
octets after Kind and Length. -/
def tcpOptionOf (b : Bytes) : TcpProtoSpec.TcpOption :=
  .unknown (UInt8.ofNat mptcpKind) (b.drop 2)

/-- An option the codec accepts survives the TCP option list unchanged. -/
theorem optionBytes_tcpOptionOf {ctx : SegFlags} {b : Bytes} {m : MptcpSpec.MptcpOption}
    (h : decode ctx b = .ok m) : optionBytes (tcpOptionOf b) = some b := by
  unfold decode at h
  split at h
  next k len b2 rest =>
    by_cases h1 : k.toNat ≠ mptcpKind
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h; cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
    by_cases h2 : len.toNat ≠ (k :: len :: b2 :: rest).length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h; cases h
    have hk : k.toNat = mptcpKind := Classical.not_not.mp h1
    have hl : len.toNat = (k :: len :: b2 :: rest).length := Classical.not_not.mp h2
    have ek : UInt8.ofNat mptcpKind = k := by rw [← hk, UInt8.ofNat_toNat]
    have el : UInt8.ofNat ((b2 :: rest).length + 2) = len := by
      have : (b2 :: rest).length + 2 = len.toNat := by simp only [List.length_cons] at hl ⊢; omega
      rw [this, UInt8.ofNat_toNat]
    show optionBytes (.unknown (UInt8.ofNat mptcpKind) (b2 :: rest)) = some (k :: len :: b2 :: rest)
    rw [ek]
    dsimp only [optionBytes]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk), el]
  next => cases h

/-- The engine options of a segment: the options `decode` accepts, in order,
as engine values. A rejected option is absent (RFC 8684 §3.1 and
`CapableErrorReaction`: "silently ignored", "treated as invalid and
ignored"; for the other rejections the RFC states no reaction), and so is a
v0 MP_CAPABLE, which this v1 host does not answer. -/
def optionsOf (ctx : SegFlags) (raw : List Bytes) : List MptcpEngine.MptcpOption :=
  raw.filterMap fun b => match decode ctx b with
    | .ok w => ofWire w
    | .error _ => none

/-- The segment whose options include one the protocol requires the whole
segment to be ignored for (`CapableErrorReaction` without `.ignoreOption`: a
v0 SYN with B = 1, RFC 6824 §3.1). -/
def SegmentIgnored (ctx : SegFlags) (raw : List Bytes) : Prop :=
  ∃ b ∈ raw, ∃ e, decode ctx b = .error e ∧ ¬ CapableErrorReaction ctx e .ignoreOption

/-- A `transmit` of `r` goes to TCP with options `opts`: each of `r`'s options
written by the codec as one kind-30 TCP option, in order, each keeping the
protocol's sender rules (`Encodes`). -/
def SendWire (r : Segment) (opts : List TcpProtoSpec.TcpOption) : Prop :=
  ∃ wire : List Bytes, wire.length = r.options.length ∧
    (∀ p ∈ (r.options.map toWire).zip wire, Encodes (flagsOf r) p.1 p.2) ∧
    opts = wire.map tcpOptionOf

end Interface
end MptcpEngine
