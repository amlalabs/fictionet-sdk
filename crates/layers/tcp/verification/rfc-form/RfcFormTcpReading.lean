import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import LayerRfc
import FictionetCore
import FictionetInterfaceDatagrams
import FictionetInterfaceStreams

/-! # Shared reading and configuration facts for `crates/layers/tcp` over `rfc/tcp`

Pinned in `core/verification/rfc-form` so `crates/layers/tcp`'s top theorem passes
both `#rfc_acceptance` (every constant in the statement unfolds to `rfc/tcp`,
generated translations, Aeneas, or Lean core) and `#stack_shape` (Check C3:
the `Reading` is a shared constant of `core/verification`, not written ad hoc
at the theorem; Check B3: no fixed configuration literals in the theorem;
Check C4: `rd.up` and `rd.down` are non-vacuous and check every boundary item).
-/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpProtoSpec
theorem ourFinAcked_eq (a : Agreed) (tr : List Event) :
    ourFinAcked a tr = ((ourFinSeq tr).any fun fin => lt32 fin (sndState a tr).una) := by
  cases sent : ourFinSeq tr <;> simp [ourFinAcked, sent]

theorem timeWait_eq (a : Agreed) (tr : List Event) :
    timeWait a tr = (activeClose a tr && ourFinAcked a tr && (peerFinSeq a tr).isSome) := rfl

theorem lastAck_eq (a : Agreed) (tr : List Event) :
    lastAck a tr = (!activeClose a tr && (ourFinSeq tr).isSome && (peerFinSeq a tr).isSome) := rfl

namespace HostCalls

open HostForm

/-- Translated bytes read as `rfc/tcp` octets. -/
def tcpOcts (l : List U8) : Bytes :=
  l.map (fun b : U8 => UInt8.ofNat b.val)

/-- Translated core address read as `AddressesRoutes.Address`. -/
def tcpToAddr : fictionet_core.addresses.Address → AddressesRoutes.Address
  | .V4 x => .v4 (UScalar.bv (core.num.U32.from_be_bytes x))
  | .V6 x => .v6 (UScalar.bv (core.num.U128.from_be_bytes x))

/-- `AddressesRoutes.Address` read back as `fictionet_core.addresses.Address`
for computing `isn_hash` in `tcpLocalConfigOf`. -/
def tcpCoreAddrOf : AddressesRoutes.Address → fictionet_core.addresses.Address
  | .v4 x => .V4 (core.num.U32.to_be_bytes (UScalar.mk x))
  | .v6 x => .V6 (core.num.U128.to_be_bytes (UScalar.mk x))

/-- Translated IP `SendRefusal` read as `StackBoundary.SendRefusal`. -/
def tcpIpRefusalOf : fictionet_interface_datagrams.SendRefusal → StackBoundary.SendRefusal
  | .Arguments => .arguments
  | .NoRoute => .noRoute
  | .TooLarge _ => .tooLarge
  | .LocalNetwork => .localNetwork
  | .AddressUnreachable6 => .addressUnreachable6

/-- Translated IP `SendRefusal` read as the call form's `IpRefusal`: a unit
too large to send whole carries the transport limit IP names (RFC 1191 §6.4,
RFC 8201 §5.4). -/
def tcpRefusalOf : fictionet_interface_datagrams.SendRefusal → IpRefusal
  | .TooLarge limit => .tooLarge limit.val
  | f => .refused (tcpIpRefusalOf f)

/-- The source address of a typed datagram's endpoints. -/
def tcpDgSource : fictionet_interface_datagrams.DatagramEndpoints → AddressesRoutes.Address
  | .V4 source _ => .v4 source.bv
  | .V6 source _ => .v6 source.bv

/-- The destination address of a typed datagram's endpoints. -/
def tcpDgDestination : fictionet_interface_datagrams.DatagramEndpoints → AddressesRoutes.Address
  | .V4 _ destination => .v4 destination.bv
  | .V6 _ destination => .v6 destination.bv

/-- The connection's network, this host's address first, of a typed datagram's endpoints. -/
def tcpDgNetwork : fictionet_interface_datagrams.DatagramEndpoints → Network
  | .V4 source destination => .ipv4 destination.bv source.bv
  | .V6 source destination => .ipv6 destination.bv source.bv

/-- Translated `Errored` ICMP packet read as `TcpProtoSpec.IcmpError`: the
typed facts the carrier hands up with it (the family of its control
endpoints, the parsed ICMP message, the quoted packet's protocol, endpoints,
Total Length and header length), the length of the message as it lies in the
packet, and the quoted transport octets as they lie. -/
def tcpErroredOf (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    IcmpError fictionet_interface_datagrams.IcmpMessage :=
  { ipv6 := (match e.control_endpoints with
      | .V4 _ _ => false
      | .V6 _ _ => true)
    messageLength :=
      if e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length then
        e.«end».val - e.start.val
      else 0
    type := e.icmp.kind.val
    code := e.icmp.code.val
    rest := tcpOcts e.icmp.rest.val
    protocol := e.protocol.val
    quotedSource := tcpDgSource e.quoted_endpoints
    quotedDestination := tcpDgDestination e.quoted_endpoints
    quotedTotalLength := e.quoted_ip_len.val
    quotedHeaderLength := e.quoted_header_len.val
    quoted :=
      if e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length then
        tcpOcts (e.packet.val.slice e.upper.val e.«end».val)
      else []
    message := e.icmp }

/-- Row-ordered injective encoding of a `(row, generation)` local connection
name as a `HostForm` record identifier `nm : Nat`. Since `n.generation.val < 2 ^ 64`,
distinct `(row, generation)` pairs map to distinct `Nat` record IDs AND
`a.row.val < b.row.val` implies `tcpNameId a < tcpNameId b`, preserving slot
row order (`listener_for`) under raw numeric minimum on `Nat`. -/
def tcpNameId (n : fictionet_interface_streams.tcp.TcpName) : Nat :=
  n.row.val * 2 ^ 64 + n.generation.val

theorem tcpNameId_inj {a b : fictionet_interface_streams.tcp.TcpName}
    (h : tcpNameId a = tcpNameId b) : a = b := by
  unfold tcpNameId at h
  let base : Nat := 2 ^ 64
  have hbase : 0 < base := Nat.two_pow_pos _
  have ha : a.generation.val < base := a.generation.hBounds
  have hb : b.generation.val < base := b.generation.hBounds
  have hr : a.row.val = b.row.val := by
    have h1 : (base * a.row.val + a.generation.val) / base =
        (base * b.row.val + b.generation.val) / base := by
      rw [Nat.mul_comm base a.row.val, Nat.mul_comm base b.row.val]
      exact congrArg (· / base) h
    rw [Nat.mul_add_div hbase, Nat.mul_add_div hbase,
        Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at h1
    omega
  have hg : a.generation.val = b.generation.val := by
    rw [hr] at h; omega
  cases a; cases b
  simp only [fictionet_interface_streams.tcp.TcpName.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq hr, UScalar.eq_of_val_eq hg⟩

theorem tcpNameId_lt_of_row_lt {a b : fictionet_interface_streams.tcp.TcpName}
    (hlt : a.row.val < b.row.val) : tcpNameId a < tcpNameId b := by
  unfold tcpNameId
  have ha : a.generation.val < 2 ^ 64 := a.generation.hBounds
  nlinarith [show a.row.val + 1 ≤ b.row.val from hlt]

/-- Translated passive listener binding read as `Option AddressesRoutes.Address`. -/
def tcpBoundAddr : fictionet_interface_streams.tcp.TcpBound → Option AddressesRoutes.Address
  | .Any => none
  | .V4 a => some (.v4 a.bv)
  | .V6 a => some (.v6 a.bv)

/-- Translated `TcpReport` read as `TcpProtoSpec.Report`. -/
def tcpReportOf : fictionet_interface_streams.tcp.TcpReport → Report
  | .ClosedNormally => .closedNormally
  | .Aborted => .aborted
  | .Refused => .refused
  | .UserTimeout => .userTimeout
  | .Closing => .closing
  | .Icmp ipv6 kind code => .icmp ipv6 kind.val code.val
  | .ExcessiveRetransmission => .excessiveRetransmission
  | .Urgent remaining => .urgent remaining.val
  | .Abandoned octets => .abandoned octets.val

/-- Whether a translated `TcpError` matches an `rfc/tcp` `CallError`. -/
def tcpErrorMatches : fictionet_interface_streams.tcp.TcpError → CallError → Prop
  | .ConnectionDoesNotExist, .connectionDoesNotExist => True
  | .ConnectionClosing, .connectionClosing => True
  | .ConnectionAlreadyExists, .connectionAlreadyExists => True
  | .RemoteSocketUnspecified, .remoteSocketUnspecified => True
  | .InvalidRemote, .invalidRemote => True
  | .ConnectionIllegal, .connectionIllegal => True
  | .InsufficientResources, .insufficientResources => True
  | .ConnectionReset, .connectionReset => True
  | .ConnectionRefused, .connectionRefused => True
  | .ConnectionTimedOut, .connectionTimedOut => True
  | _, _ => False

/-- Whether a translated `TcpError` matches an `rfc/tcp` passive `OpenRefusal`. -/
def tcpOpenRefusalMatches : fictionet_interface_streams.tcp.TcpError → OpenRefusal → Prop
  | .PortInUse, .portInUse => True
  | .InsufficientResources, .insufficientResources => True
  | _, _ => False

/-- Clamps a finite keep-alive or user-timeout interval to `[1, U64.max / 4]`,
matching `crates/layers/tcp/src/alive.rs`'s `clamp_idle_ms`. -/
def tcpClampIdleMs (ms : Nat) : Nat :=
  if ms = 0 then 1
  else if ms > U64.max / 4 then U64.max / 4
  else ms

/-- Translated per-connection setting read as `TcpProtoSpec.UserAsk`
(matching `Conn::apply_setting`, `set_hop_limit`, `set_tos`, and `clamp_idle_ms`). -/
def tcpSettingAsk : fictionet_interface_streams.tcp.TcpSetting → UserAsk
  | .Nagle on => .setNagle on
  | .Cubic on => .setCubic on
  | .Timestamps on => .setTimestampOffer on
  | .Ecn on => .setEcnOffer on
  | .AckDelayMs ms => .setAckDelay (min ms.val 200)
  | .R2Ms ms => .setR2 (if ms.val = U64.max then none else some (.elapsed ms.val))
  | .UserTimeoutMs ms =>
      .setUserTimeout (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val))
  | .FinTimeoutMs ms => .setFinTimeout (min ms.val 120000)
  | .KeepAliveMs ms =>
      if ms.val = U64.max then .setKeepAlive false U64.max
      else .setKeepAlive true (tcpClampIdleMs ms.val)
  | .Reports on => .setReports on
  | .Tos v => .setDiffserv (v.val / 4)
  | .HopLimit .Default => .setTtl 64
  | .HopLimit (.Set v) => if v.val = 0 then .setLocal else .setTtl v.val
  | .ChallengeAckLimit n => .setChallengeLimit n.val
  | .ChallengeAckIntervalMs ms => .setChallengeInterval (if ms.val = 0 then 1 else ms.val)
  | _ => .setLocal

/-- Shared `Reading` between the translated TCP layer's interface types and
`TcpProtoSpec.HostCalls.form`. -/
def tcpReading :
    Reading
      (CallsBelow fictionet_interface_datagrams.IcmpMessage)
      HostForm.Up
      HostForm.Above
      HostForm.Down
      (Took
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_datagrams.SendRefusal)
      (Told
        (fictionet_interface_streams.Notice
          fictionet_interface_streams.tcp.TcpRowReport
          fictionet_interface_streams.tcp.TcpError)
        (fictionet_interface_streams.tcp.TcpHostAnswer × List U8)
        fictionet_interface_datagrams.SendRefusal)
      (Asked
        fictionet_core.layer.NoUnit
        fictionet_interface_streams.tcp.TcpError
        (fictionet_interface_streams.tcp.TcpHostCall × Slice U8))
      (Item
        (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8)))) where
  below := fun _ b =>
    match b with
    | .never f => (tcpRefusalOf f).below
    | .record (.Upward (.Transport _ dg)) =>
        let src := tcpDgSource dg.endpoints
        let dst := tcpDgDestination dg.endpoints
        let net := tcpDgNetwork dg.endpoints
        let p : List U8 := dg.packet.val
        let bs : Bytes :=
          if dg.start.val ≤ dg.«end».val ∧ dg.«end».val ≤ p.length then
            tcpOcts (p.slice dg.start.val dg.«end».val)
          else []
        let bcast : Bool :=
          (match dg.delivery with
           | .Unicast => false
           | _ => true) || Network.localGroup net
        let srcValid : Bool :=
          (match dg.source_class with
           | .Broadcast | .Anycast => false
           | _ => true) && !Network.remoteGroup net
        .host (.segment src dst
          { bytes := bs
            facts :=
              { segment := ()
                broadcastDestination := bcast
                sourceValid := srcValid
                more := false
                ce := decide (dg.traffic_class.val % 4 = 3)
                returnRoute := none
                sourceUnspecified := unspecifiedSource src }
            ip := { localAddress := dst, ipOptions := [], diffserv := dg.traffic_class.val / 4 } })
    | .record (.Upward (.Error _ e)) => .icmp (tcpErroredOf e)
    | .record (.ProbeDue _ pn) =>
        .pathNotice (tcpToAddr pn.source) (tcpToAddr pn.destination) pn.tos.val pn.mtu.val
  waiting := fun token => some (.resolution (.waiting token))
  failed := fun token => some (.resolution (.failed token))
  above := fun _ w =>
    match w with
    | .unit rq _ => nomatch rq
    | .request rq => nomatch rq
    | .call (c, data) =>
        match c with
        | .OpenActive _ la lp ra rp =>
            .opens (.active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩)
              (.openActive (some (tcpToAddr la)) false none)
        | .OpenPassive _ lp bound =>
            .opens (.passive ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩)
              (.openPassive (tcpBoundAddr bound))
        | .SendWritten nm _ urgent =>
            .call (tcpNameId nm) (.send (tcpOcts data.val) urgent false)
        | .ReceiveRead nm _ => .call (tcpNameId nm) .receive
        | .Close nm => .call (tcpNameId nm) .close
        | .Release nm => .call (tcpNameId nm) .release
        | .Abort nm => .call (tcpNameId nm) .abort
        | .Status nm => .call (tcpNameId nm) .status
        | .Set nm setting => .call (tcpNameId nm) (tcpSettingAsk setting)
    | .refusal _ => .call 0 .abort
  up := fun t u =>
    match t with
    | .record (.Report rr) =>
        u = .user (tcpNameId rr.name) (.report (tcpReportOf rr.report))
    | .record (.Refused e) =>
        ∃ nm err, tcpErrorMatches e err ∧ u = .user nm (.refused err)
    | .record (.Readable _) => False
    | .answer (.Named nm, _) => u = .named (tcpNameId nm)
    | .answer (.Taken, _) => ∃ nm, u = .user nm .taken
    | .answer (.Received n, out) =>
        ∃ nm, u = .user nm (.data (tcpOcts (out.take n.val)))
    | .answer (.Status _, _) => ∃ nm, u = .user nm .status
    | .answer (.Refused e, _) =>
        (∃ why, tcpOpenRefusalMatches e why ∧ u = .openRefused why) ∨
        (∃ nm err, tcpErrorMatches e err ∧ u = .user nm (.refused err))
    | .never _ => False
  down := fun d o =>
    match d, o with
    | .unit rq octets, .reply src dst diffserv bs =>
        tcpToAddr rq.source = src ∧
        tcpToAddr rq.destination = dst ∧
        rq.protocol = 6#u8 ∧
        rq.options.len = 0#u8 ∧
        rq.tos.val = 4 * diffserv ∧
        rq.payload.val = octets.length ∧
        tcpOcts octets = bs
    | .unit rq octets, .conn src dst (.segment bs ect df more) =>
        tcpToAddr rq.source = src ∧
        tcpToAddr rq.destination = dst ∧
        rq.protocol = 6#u8 ∧
        rq.options.len = 0#u8 ∧
        rq.df_mode = (if df then .Want else .Dont) ∧
        rq.tos.val / 4 = more.diffserv ∧
        (∀ v, rq.hop_limit = some v → v.val = more.ttl) ∧
        ((rq.tos.val % 4 == 2) || (rq.tos.val % 4 == 1)) = ect ∧
        rq.payload.val = octets.length ∧
        tcpOcts octets = bs
    | .request rq, .reply src dst diffserv bs =>
        tcpToAddr rq.source = src ∧
        tcpToAddr rq.destination = dst ∧
        rq.protocol = 6#u8 ∧
        rq.options.len = 0#u8 ∧
        rq.tos.val = 4 * diffserv ∧
        rq.payload.val = bs.length
    | .request rq, .conn src dst (.segment bs ect df more) =>
        tcpToAddr rq.source = src ∧
        tcpToAddr rq.destination = dst ∧
        rq.protocol = 6#u8 ∧
        rq.options.len = 0#u8 ∧
        rq.df_mode = (if df then .Want else .Dont) ∧
        rq.tos.val / 4 = more.diffserv ∧
        (∀ v, rq.hop_limit = some v → v.val = more.ttl) ∧
        ((rq.tos.val % 4 == 2) || (rq.tos.val % 4 == 1)) = ect ∧
        rq.payload.val = bs.length
    | _, _ => False

/-- Relation tying a `PortUnreachable` refusal back to the arrival it refused. -/
def tcpBack
    (pu : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))
    (b : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) : Prop :=
  ∃ proto, b = .Upward (.Transport proto pu.datagram)

/-- RFC 7323 window scale shift chosen for a receive buffer of `cap` octets,
matching `crates/layers/tcp/src/output.rs`'s `shift_for`. -/
def tcpShiftFor (cap : Nat) : Nat :=
  let rec go (shift : Nat) : Nat :=
    if shift ≥ 14 then 14
    else if (65535 <<< shift) ≥ cap then shift
    else go (shift + 1)
  termination_by 14 - shift
  go 0

/-- RFC 6528 §3 keyed ISN offset `F()` read directly from core's translated
`endpoints.isn_hash` (domain-separated SipHash-2-4). -/
noncomputable def tcpIsnOffset (key : Std.Array U8 32#usize)
    (net : Network) (lp rp : UInt16) : Nat := by
  classical
  let (laddr, raddr) := (match net with
    | .ipv4 l r => (tcpCoreAddrOf (.v4 l), tcpCoreAddrOf (.v4 r))
    | .ipv6 l r => (tcpCoreAddrOf (.v6 l), tcpCoreAddrOf (.v6 r)))
  let lpU16 : U16 := UScalar.mk lp.toBitVec
  let rpU16 : U16 := UScalar.mk rp.toBitVec
  exact if h : ∃ v, fictionet_core.endpoints.isn_hash
      key laddr lpU16 raddr rpU16 = ok v then
    (Classical.choose h).val
  else 0

/-- RFC 7323 §7.1 / RFC 6191 §3 per-connection timestamp clock offset read
directly from core's translated `endpoints.ts_offset_hash` (domain-separated
SipHash-2-4, disjoint from `isn_hash`). -/
noncomputable def tcpTsOffset (key : Std.Array U8 32#usize)
    (net : Network) (lp rp : UInt16) : Nat := by
  classical
  let (laddr, raddr) := (match net with
    | .ipv4 l r => (tcpCoreAddrOf (.v4 l), tcpCoreAddrOf (.v4 r))
    | .ipv6 l r => (tcpCoreAddrOf (.v6 l), tcpCoreAddrOf (.v6 r)))
  let lpU16 : U16 := UScalar.mk lp.toBitVec
  let rpU16 : U16 := UScalar.mk rp.toBitVec
  exact if h : ∃ v, fictionet_core.endpoints.ts_offset_hash
      key laddr lpU16 raddr rpU16 = ok v then
    (Classical.choose h).val
  else 0

/-- The largest transport message, TCP header included, that a device of IP
MTU `mtu` carries for IP version `v` (RFC 9293 §3.7.1, RFC 1122 §3.3.2): the
IP MTU less the fixed IP header (20 octets for IPv4, 40 for IPv6), at most the
network's largest segment (`maxSegmentLen`: 65515 for IPv4, 65535 for IPv6),
and never below the 20-octet TCP header. It is the MSS TCP offers on that
device (`conn::device_mss`) plus 20. An MTU of `0` is TCP standalone, with the
defaults of a 1500-octet IPv4 device (1480) and a 1280-octet IPv6 one (1240). -/
def tcpDeviceMms (v : IpVersion) (mtu : Nat) : Nat :=
  if mtu = 0 then
    match v with | .v4 => 1480 | .v6 => 1240
  else
    match v with
    | .v4 => max 20 (min (mtu - 20) 65515)
    | .v6 => max 20 (min (mtu - 40) 65535)

/-- What a device carries is at least the TCP header. -/
theorem tcpDeviceMms_ge (v : IpVersion) (mtu : Nat) : 20 ≤ tcpDeviceMms v mtu := by
  cases v <;> simp only [tcpDeviceMms] <;> split <;> omega

/-- What a device carries fits a 16-bit length. -/
theorem tcpDeviceMms_le (v : IpVersion) (mtu : Nat) : tcpDeviceMms v mtu ≤ 65535 := by
  cases v <;> simp only [tcpDeviceMms] <;> split <;> omega

/-- An IPv4 message is at most the network's largest IPv4 segment. -/
theorem tcpDeviceMms_v4_le (mtu : Nat) : tcpDeviceMms .v4 mtu ≤ 65515 := by
  simp only [tcpDeviceMms]; split <;> omega

/-- The IPv6 message a device carries is at most the IPv4 one, for every MTU up to 65555. -/
theorem tcpDeviceMms_v6_le_v4 (mtu : Nat) (h : mtu ≤ 65555) :
    tcpDeviceMms .v6 mtu ≤ tcpDeviceMms .v4 mtu := by
  simp only [tcpDeviceMms]; split <;> omega

/-- `TcpProtoSpec.LocalConfig` determined purely from the TCP constructor's
configuration (`receive_bytes`), the IP MTU of the device TCP is on (`mtu`,
`set_device_mtu`; `0` standalone) and the secret key (`key`). MMS_S at OPEN
(`initialPathLimit`, per IP version) and MMS_R (`mmsR`) are what the device
carries (`tcpDeviceMms`); MMS_R is the IPv4 value, which is at least the IPv6
one for every MTU up to 65555. At MTU 0, `mmsR := 1480` matches the 1500-byte
IPv4 MTU minus 20-byte fixed IPv4 header (`1480 = 1460 + 20`, so IPv4 SYN MSS
`1460` satisfies `v + 20 ≤ mmsR` and IPv6 SYN MSS `1220` satisfies
`v + 20 ≤ mmsR`, RFC 9293 §3.7.1). -/
noncomputable def tcpLocalConfigOf (receiveBytes : Usize) (mtu : U32)
    (key : Std.Array U8 32#usize) : LocalConfig where
  initialPathLimit := tcpDeviceMms .v4 mtu.val
  initialIpv6PathLimit := some (tcpDeviceMms .v6 mtu.val)
  mmsR := tcpDeviceMms .v4 mtu.val
  rcvBuff := receiveBytes.val
  rcvShiftWanted := tcpShiftFor receiveBytes.val
  clock := { ticks := id, offset := 0 }
  tsOffset := tcpTsOffset key
  isnClock := fun t => t / 4
  isnOffset := tcpIsnOffset key
  rfc5961Rst := true
  rfc5961Syn := true
  rfc5961Ack := true
  maxSndWndCap := none
  boundAckByAcknowledged := true
  checkSynSentTsEcho := true
  ackThrottle := true
  rfc6191 := true
  dropListenSynFin := true
  keepAliveAbortRst := true
  acceptWindowOverlap := true
  acceptRightEdgeEmpty := true
  invalidAckPaceMs := some 500
  delayedPathMtuRetry := true

/-- What the host chose for each connection, when the connection `nm` has a receive buffer of
`receiveBytes nm` octets: `tcpLocalConfigOf` of that size. -/
noncomputable def tcpNamedConfigOf (receiveBytes : Nat → Usize) (mtu : U32) (key : Std.Array U8 32#usize) :
    HostForm.NamedConfig where
  host := tcpLocalConfigOf 0#usize mtu key
  buffer := fun nm => ⟨(receiveBytes nm).val, tcpShiftFor (receiveBytes nm).val⟩

@[simp] theorem tcpNamedConfigOf_of (receiveBytes : Nat → Usize) (mtu : U32) (key : Std.Array U8 32#usize)
    (nm : Nat) : (tcpNamedConfigOf receiveBytes mtu key).of nm = tcpLocalConfigOf (receiveBytes nm) mtu key := rfl

/-- The configured timestamp agrees with the wire clock and its per-pair offset. -/
theorem tcpLocalConfigOf_tsValue (receiveBytes : Usize) (mtu : U32) (key : Std.Array U8 32#usize)
    (net : Network) (src dst : UInt16) (time : Nat) :
    UInt32.ofNat time + UInt32.ofNat (tcpTsOffset key net src dst % 2 ^ 32) =
      (tcpLocalConfigOf receiveBytes mtu key).tsValue net src dst time := by
  rw [UInt32.ofNat_mod_size]
  simp only [LocalConfig.tsValue, tcpLocalConfigOf, Nat.zero_add, id_eq, UInt32.ofNat_add]
  exact UInt32.add_comm _ _

theorem tcpLocalConfigOf_path_limits (receiveBytes : Usize) (mtu : U32) (key : Std.Array U8 32#usize) :
    pathLimit ((tcpLocalConfigOf receiveBytes mtu key).pathVersion .v4) [] = tcpDeviceMms .v4 mtu.val ∧
    pathLimit ((tcpLocalConfigOf receiveBytes mtu key).pathVersion .v6) [] = tcpDeviceMms .v6 mtu.val :=
  ⟨rfl, rfl⟩

/-- Named cryptographic assumption (RFC 6528 §3 / RFC 9293 §3.4.1 MUST-9):
SipHash-2-4 keyed ISN hash (`tcpIsnOffset`) is a PRF whose output on
one connection 4-tuple does not determine its output on another. Stated as an
explicit `Prop` alias (never an axiom). -/
def SipHashIsPrf (receiveBytes : Usize) (mtu : U32) : Prop :=
  IsnPrfOk (tcpLocalConfigOf receiveBytes mtu)

/-- `TcpProtoSpec.EndpointConfig` matching the TCP layer defaults.
R1 counts three retransmission timeouts. R2 is a millisecond over three minutes: for a SYN it must
"provide retransmission of the segment for at least 3 minutes" (RFC 9293 3.8.3), data has the same, and a
clock of whole milliseconds has the time of the segment up to one early. -/
def tcpEndpointConfig : EndpointConfig where
  rto := { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000,
           floor := 1000, cap := some 60000 }
  r1 := .timeouts 3
  r2 := some (.elapsed 180001)
  r1Syn := .timeouts 3
  r2Syn := some (.elapsed 180001)
  keepIdle := 7200000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 100
  challengeIntervalMs := 1000

/-- Shared RFC form for `crates/layers/tcp` determined purely from the constructor's
binders (`receiveBytes`, the receive buffer of each connection by its name, the device's IP MTU `mtu`, `key`, and the cookie tag of a host that answers with
SYN cookies, `cookies`), with zero fixed configuration literals in the top
theorem statement. With no cookie tag (the default) the form allows no cookie
event and no rebuilt entry (`HostForm.cookieOpensOk_none_iff`,
`HostForm.evOk_cookie_none`, `HostForm.evOk_cookieHeld_none`): the logs it
allowed before SYN cookies. Once the translation has `cookie.CookieCodec.encode`,
the tag is read from the host's cookie key (`tcpCookieTag`, unit S2).

Every name counts as settled here: of a RECEIVE the host refuses by itself the
form asks only the error, not that the name was given up. The host's relation
is kept over this form. A statement about TCP itself takes `tcpHostFormStrict`,
or a form that says which names were settled. -/
noncomputable def tcpHostForm (receiveBytes : Nat → Usize) (mtu : U32) (key : Std.Array U8 32#usize)
    (cookies : Option Cookie.Tag := none) :
    Rfc (CallsEv fictionet_interface_datagrams.IcmpMessage)
      (CallsBelow fictionet_interface_datagrams.IcmpMessage)
      HostForm.Up HostForm.Above HostForm.Down :=
  form fictionet_interface_datagrams.IcmpMessage
    (tcpNamedConfigOf receiveBytes mtu) key 0 tcpEndpointConfig cookies fun _ _ => True

/-- `tcpHostForm` with no name settled unless `settled` says which:
`HostReceiveRefusedOk` asks in full that a name the host refuses a RECEIVE on
was given up. A name is settled when its row was cleared (`Tcp::settle`,
`SettledFrom`), and `settled` is "no name" by default. -/
noncomputable def tcpHostFormStrict (receiveBytes : Nat → Usize) (mtu : U32) (key : Std.Array U8 32#usize)
    (cookies : Option Cookie.Tag := none) (settled : Nat → Nat → Prop := fun _ _ => False) :
    Rfc (CallsEv fictionet_interface_datagrams.IcmpMessage)
      (CallsBelow fictionet_interface_datagrams.IcmpMessage)
      HostForm.Up HostForm.Above HostForm.Down :=
  form fictionet_interface_datagrams.IcmpMessage
    (tcpNamedConfigOf receiveBytes mtu) key 0 tcpEndpointConfig cookies settled

/-- A native active OPEN read from the layer calls names a local address. -/
theorem tookAbove_activeOpen_local
    {done h : List (Calls.Ev
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError
      (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))
      (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
      (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) fictionet_interface_datagrams.SendRefusal)}
    {op : Opens} {la : Option HostForm.Address} {b : Bool} {r : Option (List Nat)}
    (call : Above.opens op (.openActive la b r) ∈ tookAbove tcpReading done h) :
    ∃ a, la = some a := by
  induction h generalizing done with
  | nil => cases call
  | cons e rest ih =>
    have read : tookAbove tcpReading done (e :: rest) =
        tookAbove tcpReading done [e] ++ tookAbove tcpReading (done ++ [e]) rest :=
      tookAbove_append done [e] rest
    rw [read] at call
    rcases List.mem_append.mp call with first | later
    · cases e <;> simp [tookAbove, tcpReading] at first
      case above asked =>
        cases asked with
        | unit rq _ => exact nomatch rq
        | request rq => exact nomatch rq
        | call input =>
          obtain ⟨command, data, out⟩ := input
          cases command <;> simp at first
          exact ⟨_, first.2.1⟩
        | refusal _ => simp at first
    · exact ih later

private theorem activeOpen_calls_member {M : Type} (l : List (CallsEv M))
    {nm t : Nat} {tag : Tagged M} {la : Option HostForm.Address} {b : Bool} {r : Option (List Nat)}
    (call : tag.ev = .entry (.user t (.openActive la b r)))
    (logged : .conn nm tag ∈ toHostLog l) : .host (.conn nm tag) ∈ l := by
  have notGenerated {n : Nat} {y : Tagged M}
      (same : HostEv.conn nm tag = .conn n y)
      (notOpen : y.ev ≠ .entry (.user t (.openActive la b r))) : False :=
    notOpen ((congrArg Tagged.ev (HostEv.conn.inj same).2).symm.trans call)
  induction l with
  | nil => cases logged
  | cons e rest ih =>
    cases e <;> simp only [toHostLog, List.mem_cons] at logged ⊢
    case host he =>
      rcases logged with rfl | later
      · exact Or.inl rfl
      · exact Or.inr (ih later)
    case' release _ _ startsClose =>
      cases startsClose <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
          List.mem_cons] at logged
    case' pathLimited _ _ _ _ _ _ lost =>
      cases lost <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
          List.mem_cons] at logged
    case' unsentSeg _ _ _ _ _ lost =>
      cases lost <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append,
          List.mem_cons] at logged
    all_goals
      apply Or.inr
      apply ih
      repeat
        first
        | exact logged
        | rcases logged with same | logged
          · first
            | exact (notGenerated same (by intro wrong; cases wrong)).elim
            | cases same

/-- The accepted active OPEN in the RFC call log names a local address when
the log reads the concrete layer calls. -/
theorem kept_activeOpen_local
    {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {l : List (CallsEv fictionet_interface_datagrams.IcmpMessage)} {h : List _}
    (kept : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading l h)
    {nm t : Nat} {tag : Tagged fictionet_interface_datagrams.IcmpMessage}
    {op : Opens} {la : Option HostForm.Address} {b : Bool} {r : Option (List Nat)}
    (logged : .conn nm tag ∈ toHostLog l)
    (call : tag.ev = .entry (.user t (.openActive la b r))) (opens : tag.opens = some op) :
    ∃ a, la = some a := by
  have reported : Above.opens op (.openActive la b r) ∈ l.flatMap CallsEv.above := by
    apply List.mem_flatMap.mpr
    refine ⟨.host (.conn nm tag), activeOpen_calls_member l call logged, ?_⟩
    simp [CallsEv.above, HostEv.above, Tagged.above, call, opens, Ev.above, UserCall.toAsk]
  have above := kept.above
  change l.flatMap CallsEv.above = _ at above
  rw [above] at reported
  exact tookAbove_activeOpen_local reported

/-- A device of IP MTU `mtu` carries IPv6: "IPv6 requires that every link in the
Internet have an MTU of 1280 octets or greater. This is known as the IPv6 minimum
link MTU" (RFC 8200 section 5). An MTU of `0` is TCP standalone, with no device. -/
def tcpV6Device (mtu : U32) : Prop :=
  mtu = 0#u32 ∨ 1280 ≤ mtu.val

/-- TCP's arrival evidence: what the layer below states about a record it hands
to TCP put on a device of IP MTU `mtu` (`Tcp::set_device_mtu`). An IPv6 datagram
comes from a link that carries IPv6, one of MTU at least 1280 octets (RFC 8200
section 5). -/
def tcpArrivalEvidence (mtu : U32)
    (b : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) : Prop :=
  match b with
  | .Upward (.Transport _ dg) =>
    match dg.endpoints with
    | .V4 _ _ => True
    | .V6 _ _ => tcpV6Device mtu
  | _ => True

/-- On a device that carries IPv6 (IP MTU 0 or at least 1280) every record meets TCP's
arrival evidence. -/
theorem tcpArrivalEvidence_of_device {mtu : U32} (device : tcpV6Device mtu)
    (b : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    tcpArrivalEvidence mtu b := by
  unfold tcpArrivalEvidence
  split
  · split
    · trivial
    · exact device
  · trivial

/-- The calls TCP put on a device of IP MTU `mtu` admits: an active OPEN of an IPv6
connection only on a device that carries IPv6 (RFC 8200 section 5), every other
call always. -/
def tcpAdmits (mtu : U32)
    (q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8) : Prop :=
  match q.1 with
  | .OpenActive _ la _ ra _ =>
    match la, ra with
    | .V6 _, .V6 _ => tcpV6Device mtu
    | _, _ => True
  | _ => True

/-- On a device that carries IPv6 every call is admitted. -/
theorem tcpAdmits_of_device {mtu : U32} (device : tcpV6Device mtu)
    (q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8) : tcpAdmits mtu q := by
  unfold tcpAdmits
  split
  · split
    · exact device
    · trivial
  · trivial

end HostCalls
end TcpProtoSpec
