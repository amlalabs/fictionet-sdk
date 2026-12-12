import RfcFormTcpCalls
import LayerRfc
import FictionetCore
import FictionetInterfaceDatagrams
import FictionetInterfaceStreams

/-! # Shared reading and configuration facts for `layers/tcp` over `rfc/tcp`

Pinned in `core/verification/rfc-form` so `layers/tcp`'s top theorem passes
both `#rfc_acceptance` (every constant in the statement unfolds to `rfc/tcp`,
generated translations, Aeneas, or Lean core) and `#stack_shape` (Check C3:
the `Reading` is a shared constant of `core/verification`, not written ad hoc
at the theorem; Check B3: no fixed configuration literals in the theorem;
Check C4: `rd.up` and `rd.down` are non-vacuous and check every boundary item).
-/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls

set_option autoImplicit false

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
  | .TooLarge => .tooLarge
  | .LocalNetwork => .localNetwork

/-- Translated `Errored` ICMP packet read as `TcpProtoSpec.IcmpError`. -/
def tcpErroredOf (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    IcmpError fictionet_interface_datagrams.IcmpMessage :=
  let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
  let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
  let src : Bytes :=
    if v6 then
      if hdrAt + 24 ≤ e.packet.length then tcpOcts ((e.packet.val.drop (hdrAt + 8)).take 16)
      else List.replicate 16 0
    else
      if hdrAt + 16 ≤ e.packet.length then tcpOcts ((e.packet.val.drop (hdrAt + 12)).take 4)
      else List.replicate 4 0
  let dst : Bytes :=
    if e.start = 0#u32 then src
    else if v6 then
      if 40 ≤ e.packet.length then tcpOcts ((e.packet.val.drop 24).take 16)
      else List.replicate 16 0
    else
      if 20 ≤ e.packet.length then tcpOcts ((e.packet.val.drop 16).take 4)
      else List.replicate 4 0
  let sd : Option Bytes :=
    match e.specific with
    | .Destination => some dst
    | .Own4 a => some (tcpOcts a.val)
    | .Unknown | .Acquiring => none
  let hdr : Bytes :=
    if e.start.val ≤ e.packet.length then tcpOcts (e.packet.val.slice 0 e.start.val)
    else []
  let bytes : Bytes :=
    if e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length then
      tcpOcts (e.packet.val.slice e.start.val e.«end».val)
    else []
  let orig : Bytes :=
    if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
      tcpOcts (e.packet.val.slice (e.start.val + 8) e.upper.val)
    else []
  let quoted : Bytes :=
    if e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length then
      tcpOcts (e.packet.val.slice e.upper.val e.«end».val)
    else []
  let msg : fictionet_interface_datagrams.IcmpMessage :=
    { kind := e.packet.val.getD e.start.val 0#u8
      code := e.packet.val.getD (e.start.val + 1) 0#u8
      rest := Std.Array.make 4#usize [
        e.packet.val.getD (e.start.val + 4) 0#u8,
        e.packet.val.getD (e.start.val + 5) 0#u8,
        e.packet.val.getD (e.start.val + 6) 0#u8,
        e.packet.val.getD (e.start.val + 7) 0#u8 ] }
  { control :=
      { ipv6 := v6
        source := src
        destination := dst
        hopLimit := e.hop_limit.val
        fragmentHeader := e.fragment_header
        header := hdr
        specDest := sd
        bytes := bytes }
    protocol := e.protocol.val
    originalHeader := orig
    quoted := quoted
    message := msg }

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
  | .InsufficientResources, .insufficientResources => True
  | _, _ => False

/-- Whether a translated `TcpError` matches an `rfc/tcp` passive `OpenRefusal`. -/
def tcpOpenRefusalMatches : fictionet_interface_streams.tcp.TcpError → OpenRefusal → Prop
  | .PortInUse, .portInUse => True
  | .InsufficientResources, .insufficientResources => True
  | _, _ => False

/-- Clamps a finite keep-alive or user-timeout interval to `[1, U64.max / 4]`,
matching `layers/tcp/src/alive.rs`'s `clamp_idle_ms`. -/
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
        (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8)))) where
  below := fun _ b =>
    match b with
    | .never f => .sendError (tcpIpRefusalOf f)
    | .record (.Upward (.Transport _ dg)) =>
        let p : List U8 := dg.packet.val
        let v6 : Bool := decide ((p.headD 0#u8).val / 16 = 6)
        let src : AddressesRoutes.Address :=
          if v6 then
            .v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
              (if 24 ≤ p.length then ((p.drop 8).take 16).map UScalar.bv
               else List.replicate 16 0#8)).toNat)
          else
            .v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
              (if 16 ≤ p.length then ((p.drop 12).take 4).map UScalar.bv
               else List.replicate 4 0#8)).toNat)
        let dst : AddressesRoutes.Address :=
          if v6 then
            .v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
              (if 40 ≤ p.length then ((p.drop 24).take 16).map UScalar.bv
               else List.replicate 16 0#8)).toNat)
          else
            .v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
              (if 20 ≤ p.length then ((p.drop 16).take 4).map UScalar.bv
               else List.replicate 4 0#8)).toNat)
        let bs : Bytes :=
          if dg.start.val ≤ dg.«end».val ∧ dg.«end».val ≤ p.length then
            tcpOcts (p.slice dg.start.val dg.«end».val)
          else []
        let net : Network :=
          match src, dst with
          | .v4 s, .v4 d => .ipv4 d s
          | .v6 s, .v6 d => .ipv6 d s
          | _, _ => .ipv4 0#32 0#32
        let bcast : Bool :=
          dg.directed_broadcast ||
          (match dg.link with
           | .Unicast => false
           | _ => true) ||
          Network.localGroup net
        let srcValid : Bool :=
          !dg.source_directed_broadcast &&
          !dg.source_anycast &&
          !Network.remoteGroup net
        let ce : Bool :=
          if p.length < 2 then false
          else if (p.getD 0 0#u8).val / 16 = 6 then
            ((((p.getD 0 0#u8).val % 16 * 16 +
              (p.getD 1 0#u8).val / 16) % 4) == 3)
          else
            (((p.getD 1 0#u8).val % 4) == 3)
        .host (.segment src dst
          { bytes := bs
            facts :=
              { segment := ()
                broadcastDestination := bcast
                sourceValid := srcValid
                more := false
                ce := ce
                returnRoute := none
                sourceUnspecified := unspecifiedSource src }
            ip := { localAddress := dst, ipOptions := [] } })
    | .record (.Upward (.Error _ e)) => .icmp (tcpErroredOf e)
    | .record (.ProbeDue _ pn) =>
        .pathNotice (tcpToAddr pn.source) (tcpToAddr pn.destination) pn.tos.val pn.mtu.val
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
    | .unit rq octets, .reply src dst bs =>
        tcpToAddr rq.source = src ∧
        tcpToAddr rq.destination = dst ∧
        rq.protocol = 6#u8 ∧
        rq.payload.val = octets.length ∧
        tcpOcts octets = bs
    | .unit rq octets, .conn src dst (.segment bs ect df more) =>
        tcpToAddr rq.source = src ∧
        tcpToAddr rq.destination = dst ∧
        rq.protocol = 6#u8 ∧
        rq.df_mode = (if df then .Want else .Dont) ∧
        rq.tos.val / 4 = more.diffserv ∧
        (∀ v, rq.hop_limit = some v → v.val = more.ttl) ∧
        ((rq.tos.val % 4 == 2) || (rq.tos.val % 4 == 1)) = ect ∧
        rq.payload.val = octets.length ∧
        tcpOcts octets = bs
    | .request rq, .reply src dst bs =>
        tcpToAddr rq.source = src ∧
        tcpToAddr rq.destination = dst ∧
        rq.protocol = 6#u8 ∧
        rq.payload.val = bs.length
    | .request rq, .conn src dst (.segment bs ect df more) =>
        tcpToAddr rq.source = src ∧
        tcpToAddr rq.destination = dst ∧
        rq.protocol = 6#u8 ∧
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
matching `layers/tcp/src/output.rs`'s `shift_for`. -/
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
  let (laddr, raddr) := match net with
    | .ipv4 l r => (tcpCoreAddrOf (.v4 l), tcpCoreAddrOf (.v4 r))
    | .ipv6 l r => (tcpCoreAddrOf (.v6 l), tcpCoreAddrOf (.v6 r))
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
  let (laddr, raddr) := match net with
    | .ipv4 l r => (tcpCoreAddrOf (.v4 l), tcpCoreAddrOf (.v4 r))
    | .ipv6 l r => (tcpCoreAddrOf (.v6 l), tcpCoreAddrOf (.v6 r))
  let lpU16 : U16 := UScalar.mk lp.toBitVec
  let rpU16 : U16 := UScalar.mk rp.toBitVec
  exact if h : ∃ v, fictionet_core.endpoints.ts_offset_hash
      key laddr lpU16 raddr rpU16 = ok v then
    (Classical.choose h).val
  else 0

/-- `TcpProtoSpec.LocalConfig` determined purely from the TCP constructor's
configuration (`receive_bytes`) and secret key (`key`).
`mmsR := 1480` matches the 1500-byte IPv4 MTU minus 20-byte fixed IPv4 header
(`1480 = 1460 + 20`, so IPv4 SYN MSS `1460` satisfies `v + 20 ≤ mmsR` and IPv6
SYN MSS `1220` satisfies `v + 20 ≤ mmsR`, RFC 9293 §3.7.1). -/
noncomputable def tcpLocalConfigOf (receiveBytes : Usize)
    (key : Std.Array U8 32#usize) : LocalConfig where
  initialPathLimit := 1480
  initialIpv6PathLimit := some 1240
  mmsR := 1480
  rcvBuff := receiveBytes.val
  rcvShiftWanted := tcpShiftFor receiveBytes.val
  clock := { ticks := id, offset := 0 }
  tsOffset := tcpTsOffset key
  isnClock := fun t => 250 * t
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

/-- The configured timestamp agrees with the wire clock and its per-pair offset. -/
theorem tcpLocalConfigOf_tsValue (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : Network) (src dst : UInt16) (time : Nat) :
    UInt32.ofNat time + UInt32.ofNat (tcpTsOffset key net src dst % 2 ^ 32) =
      (tcpLocalConfigOf receiveBytes key).tsValue net src dst time := by
  rw [UInt32.ofNat_mod_size]
  simp only [LocalConfig.tsValue, tcpLocalConfigOf, Nat.zero_add, id_eq, UInt32.ofNat_add]
  exact UInt32.add_comm _ _

theorem tcpLocalConfigOf_path_limits (receiveBytes : Usize) (key : Std.Array U8 32#usize) :
    pathLimit ((tcpLocalConfigOf receiveBytes key).pathVersion .v4) [] = 1480 ∧
    pathLimit ((tcpLocalConfigOf receiveBytes key).pathVersion .v6) [] = 1240 :=
  ⟨rfl, rfl⟩

/-- Named cryptographic assumption (RFC 6528 §3 / RFC 9293 §3.4.1 MUST-9):
SipHash-2-4 keyed ISN hash (`tcpIsnOffset`) is a PRF whose output on
one connection 4-tuple does not determine its output on another. Stated as an
explicit `Prop` alias (never an axiom). -/
def SipHashIsPrf (receiveBytes : Usize) : Prop :=
  IsnPrfOk (tcpLocalConfigOf receiveBytes)

/-- `TcpProtoSpec.EndpointConfig` matching the TCP layer defaults.
R1 counts three retransmission timeouts. -/
def tcpEndpointConfig : EndpointConfig where
  rto := { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000,
           floor := 1000, cap := some 60000 }
  r1 := .timeouts 3
  r2 := some (.elapsed 180000)
  r1Syn := .timeouts 3
  r2Syn := some (.elapsed 180000)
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

/-- Shared RFC form for `layers/tcp` determined purely from the constructor's
binders (`receiveBytes`, `key`, and the cookie tag of a host that answers with
SYN cookies, `cookies`), with zero fixed configuration literals in the top
theorem statement. With no cookie tag (the default) the form allows no cookie
event and no rebuilt entry (`HostForm.cookieOpensOk_none_iff`,
`HostForm.evOk_cookie_none`, `HostForm.evOk_cookieHeld_none`): the logs it
allowed before SYN cookies. Once the translation has `cookie.CookieCodec.encode`,
the tag is read from the host's cookie key (`tcpCookieTag`, unit S2). -/
noncomputable def tcpHostForm (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (cookies : Option Cookie.Tag := none) :
    Rfc (CallsEv fictionet_interface_datagrams.IcmpMessage)
      (CallsBelow fictionet_interface_datagrams.IcmpMessage)
      HostForm.Up HostForm.Above HostForm.Down :=
  form fictionet_interface_datagrams.IcmpMessage
    (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig cookies

/-- A native active OPEN read from the layer calls names a local address. -/
theorem tookAbove_activeOpen_local
    {done h : List (Calls.Ev
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError
      (fictionet_interface_datagrams.IpSend U32 Unit)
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
    {receiveBytes : Usize} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {l : List (CallsEv fictionet_interface_datagrams.IcmpMessage)} {h : List _}
    (kept : Kept (tcpHostForm receiveBytes key cookies) tcpReading l h)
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

#print axioms kept_activeOpen_local

end HostCalls
end TcpProtoSpec
