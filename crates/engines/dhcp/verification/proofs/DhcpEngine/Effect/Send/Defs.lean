import FictionetEngineDhcp.Groups.Client_elapsed
import FictionetEngineDhcp.Groups.Client_schedule_retry
import FictionetEngineDhcp.Groups.Client_schedule_renewal
import FictionetEngineDhcp.Groups.Client_clear_offers_loop
import FictionetEngineDhcp.Groups.Client_transaction_sequence
import FictionetEngineDhcp.Groups.Client_retransmission_xid
import FictionetEngineDhcp.Groups.Client_retransmission_draws
import FictionetEngineDhcp.Groups.Client_known_or_broadcast
import DhcpBehavior
import CodecMeaning.Checksum.Folding
import DhcpEngine.Record.Build
import FictionetEngineDhcp.Groups.Client_message


open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpAddress (num addr unspecified broadcast)
open core.net.ip_addr (Ipv4Addr)

namespace DhcpEngineSend

variable {B M O Q V W S : Type _}

/-! ## Scalar and byte conversions -/

/-- Convert a translated Rust `u8` to the RFC spec's `UInt8`. -/
def specOctet (x : U8) : UInt8 := ⟨x.bv⟩

/-- Convert a list of translated Rust `u8`s to `Dhcp.Bytes`. -/
def specBytes (l : List U8) : Dhcp.Bytes := l.map specOctet

/-- Convert a translated Rust `u16` to `UInt16`. -/
def u16Of (x : U16) : UInt16 := UInt16.ofNat x.val

/-- Convert a translated Rust `u32` to `UInt32` (`Dhcp.IPv4`). -/
def u32Of (x : U32) : UInt32 := UInt32.ofNat x.val

/-- A translated address as the RFC spec's. -/
def ipOf (a : Ipv4Addr) : Dhcp.IPv4 := u32Of (num a)

/-- Big-endian 2-octet encoding of a `U16` (RFC 2132 §2). -/
def be16Bytes (x : U16) : Dhcp.Bytes :=
  [UInt8.ofNat (x.val / 256), UInt8.ofNat x.val]

/-- Big-endian 4-octet encoding of a `U32` (RFC 2132 §2). -/
def be32Bytes (x : U32) : Dhcp.Bytes :=
  [UInt8.ofNat (x.val / 16777216), UInt8.ofNat (x.val / 65536),
   UInt8.ofNat (x.val / 256), UInt8.ofNat x.val]

/-- Wire word of a `fictionet_engine_dhcp.Duration` (RFC 2131 §3.3). -/
def durationToWord : fictionet_engine_dhcp.Duration → U32
  | .Seconds n => n
  | .Infinity => 4294967295#u32

/-- Map `SendType` to `Dhcp.MessageType`. -/
def sendTypeToMessageType : SendType → Dhcp.MessageType
  | .Discover => .discover
  | .Request => .request
  | .Decline => .decline
  | .Release => .release
  | .Inform => .inform

/-- Option 56 ('message') NVT ASCII payload for a `Diagnostic`. -/
def diagnosticBytes : Diagnostic → Option Dhcp.Bytes
  | .None => none
  | .InUse => some [65, 100, 100, 114, 101, 115, 115, 32, 105, 110, 32, 117, 115, 101]
  | .Released => some [82, 101, 108, 101, 97, 115, 101, 100]

/-- 16-octet `chaddr` field padded with trailing zeroes (RFC 2131 §2). -/
def chaddrOf (hw : List U8) : Dhcp.Bytes :=
  (specBytes hw).take 16 ++ List.replicate (16 - hw.length) 0

/-- The octets of `span` in the values arena `vals` (the Rust `octets`):
none when the span does not lie there, which no span of a built client does. -/
def spanOctets (vals : List U8) (span : server.config.Span) : List U8 :=
  if span.start.val + span.length.val ≤ vals.length then
    (vals.drop span.start.val).take span.length.val
  else []

/-- The hardware address: the first `hlen` octets of 'chaddr' (the Rust
`hardware`). -/
def hwOf (cfg : ClientConfig) : List U8 := cfg.chaddr.val.take cfg.hlen.val

/-- The client identifier the configuration sends (option 61). -/
def clientIdOf (cfg : ClientConfig) (vals : List U8) : Option (List U8) :=
  match cfg.client_id with
  | .Absent => none
  | .Hardware => some (cfg.htype :: hwOf cfg)
  | .Octets span => some (spanOctets vals span)

/-- A code a request list keeps before any DHCPDISCOVER (not 51, 58 or 59,
RFC 2131 section 4.4.3). -/
def keptBeforeDiscover (code : U8) : Bool :=
  ((code != 51#u8) && (code != 58#u8)) && (code != 59#u8)

/-- Convert a client `Send` together with its `ClientConfig` and the values
arena `vals` into the spec's `Dhcp.Message`. -/
def sendToMessage (cfg : ClientConfig) (vals : List U8)
    (s : Send) : Dhcp.Message :=
  { op := .bootRequest
    htype := specOctet cfg.htype
    hlen := UInt8.ofNat (hwOf cfg).length
    hops := 0
    xid := u32Of s.xid
    secs := u16Of s.secs
    broadcast := s.broadcast
    reservedFlags := 0
    ciaddr := ipOf s.ciaddr
    yiaddr := 0
    siaddr := 0
    giaddr := 0
    chaddr := chaddrOf (hwOf cfg)
    sname := .text []
    file := .text []
    opts := fun c =>
      match c.toNat with
      | 50 => s.requested_ip.map (fun a => specBytes a.octets.val)
      | 51 => s.lease_time.map (fun d => be32Bytes (durationToWord d))
      | 53 => some [(sendTypeToMessageType s.kind).code]
      | 54 => s.server_id.map (fun a => specBytes a.octets.val)
      | 55 =>
        match s.prl with
        | .Omitted => none
        | .Configured => cfg.prl.map (fun sp => specBytes (spanOctets vals sp))
        | .Filtered =>
          cfg.prl.map (fun sp => specBytes ((spanOctets vals sp).filter keptBeforeDiscover))
      | 56 => diagnosticBytes s.diagnostic
      | 57 => if s.extras then some (be16Bytes cfg.maximum_size) else none
      | 60 => if s.extras then cfg.vendor_class.map (fun sp => specBytes (spanOctets vals sp))
          else none
      | 61 => (clientIdOf cfg vals).map specBytes
      | _ => none }

/-- Convert a client `Send` into the spec's `Dhcp.Dest` (every client message
goes to UDP port 67, RFC 2131 §4.1). -/
def sendToDest (s : Send) : Dhcp.Dest :=
  { srcIp := some (ipOf s.source)
    dstIp := ipOf s.destination
    dstPort := Dhcp.serverPort
    linkBroadcast := s.link_broadcast
    linkDst := none }

/-- Effective known-server or limited-broadcast destination used by `Client.message`. -/
def knownDest (known_tried : Bool) (known_server : Option Ipv4Addr) : Ipv4Addr :=
  if known_tried then broadcast
  else match known_server with
    | none => broadcast
    | some s => s

/-- Effective destination for `Kind.Select`, including broadcast fallback when
`tries > 1` and `known_tried`. -/
def selectDest (tries : U64) (known_tried : Bool) (discover_destination : Ipv4Addr) : Ipv4Addr :=
  if (tries > 1#u64) && known_tried then broadcast else discover_destination

/-- Map an engine `Kind` (plus the client state and, for `Select`, the chosen
DHCPOFFER message) to the spec's `Dhcp.ClientSend`. -/
def kindToClientSend
    (self : Client B M O Q V W S) (offer : Dhcp.Message) : Kind → Dhcp.ClientSend
  | .Discover => .discover (ipOf (knownDest self.known_tried self.config.known_server))
  | .Select _ _ _ =>
    .requestSelecting offer (u16Of self.discover_secs)
      (ipOf (selectDest self.tries self.known_tried self.discover_destination))
      (self.tries != 1#u64)
  | .Reboot address => .requestInitReboot (ipOf address)
  | .Renew address server => .requestRenewing (ipOf address) (ipOf server)
  | .Rebind address => .requestRebinding (ipOf address)
  | .Inform address => .inform (ipOf address)
  | .Decline address server => .decline (ipOf address) (ipOf server)
  | .Release address server => .release (ipOf address) (ipOf server)

/-- Whether the client needs the BROADCAST flag for a given `Kind`: unconfigured
exchanges (`Discover`, `Select`, `Reboot`) need broadcast whenever the interface
cannot receive unconfigured unicast or has an empty hardware address; configured
and Decline/Release exchanges do not. -/
def needsBroadcastFor (cfg : ClientConfig) : Kind → Bool
  | .Discover | .Select .. | .Reboot _ =>
    !cfg.can_receive_unconfigured_unicast || cfg.hlen == 0#u8
  | .Renew .. | .Rebind _ | .Inform _ | .Decline .. | .Release .. => false

/-- The send `Client.message` builds for `kind`, given the elapsed `secs`
(`DhcpEngineSend.messageOf` fills them in). -/
def expectedSend
    (self : Client B M O Q V W S) (secs : U16) : Kind → Send
  | .Discover =>
    let dst := knownDest self.known_tried self.config.known_server
    { DhcpBuild.send with
      kind := .Discover
      xid := self.xid
      secs := secs
      broadcast := (!self.config.can_receive_unconfigured_unicast) ||
        (self.config.hlen = 0#u8)
      ciaddr := unspecified
      server_id := none
      requested_ip := self.config.requested_ip
      lease_time := self.config.requested_lease
      prl := .Configured
      extras := true
      diagnostic := .None
      source := unspecified
      destination := dst
      link_broadcast := decide (dst = broadcast) }
  | .Select xid server address =>
    let dst := selectDest self.tries self.known_tried self.discover_destination
    { DhcpBuild.send with
      kind := .Request
      xid := if self.tries = 1#u64 then xid else self.xid
      secs := self.discover_secs
      broadcast := (!self.config.can_receive_unconfigured_unicast) ||
        (self.config.hlen = 0#u8)
      ciaddr := unspecified
      server_id := some server
      requested_ip := some address
      lease_time := self.config.requested_lease
      prl := .Configured
      extras := true
      diagnostic := .None
      source := unspecified
      destination := dst
      link_broadcast := decide (dst = broadcast) }
  | .Reboot address =>
    let dst := knownDest self.known_tried self.config.known_server
    { DhcpBuild.send with
      kind := .Request
      xid := self.xid
      secs := secs
      broadcast := (!self.config.can_receive_unconfigured_unicast) ||
        (self.config.hlen = 0#u8)
      ciaddr := unspecified
      server_id := none
      requested_ip := some address
      lease_time := self.config.requested_lease
      prl := .Configured
      extras := true
      diagnostic := .None
      source := unspecified
      destination := dst
      link_broadcast := decide (dst = broadcast) }
  | .Renew address server =>
    { DhcpBuild.send with
      kind := .Request
      xid := self.xid
      secs := secs
      broadcast := false
      ciaddr := address
      server_id := none
      requested_ip := none
      lease_time := self.config.requested_lease
      prl := .Configured
      extras := true
      diagnostic := .None
      source := address
      destination := server
      link_broadcast := decide (server = broadcast) }
  | .Rebind address =>
    { DhcpBuild.send with
      kind := .Request
      xid := self.xid
      secs := secs
      broadcast := false
      ciaddr := address
      server_id := none
      requested_ip := none
      lease_time := self.config.requested_lease
      prl := .Configured
      extras := true
      diagnostic := .None
      source := address
      destination := broadcast
      link_broadcast := true }
  | .Inform address =>
    let dst := knownDest self.known_tried self.config.known_server
    { DhcpBuild.send with
      kind := .Inform
      xid := self.xid
      secs := secs
      broadcast := false
      ciaddr := address
      server_id := none
      requested_ip := none
      lease_time := none
      prl := if self.discover_sent then .Configured else .Filtered
      extras := true
      diagnostic := .None
      source := address
      destination := dst
      link_broadcast := decide (dst = broadcast) }
  | .Decline address server =>
    { DhcpBuild.send with
      kind := .Decline
      xid := self.xid
      secs := 0#u16
      broadcast := false
      ciaddr := unspecified
      server_id := some server
      requested_ip := some address
      lease_time := none
      prl := .Omitted
      extras := false
      diagnostic := .InUse
      source := unspecified
      destination := broadcast
      link_broadcast := true }
  | .Release address server =>
    { DhcpBuild.send with
      kind := .Release
      xid := self.xid
      secs := 0#u16
      broadcast := false
      ciaddr := address
      server_id := some server
      requested_ip := none
      lease_time := none
      prl := .Omitted
      extras := false
      diagnostic := .Released
      source := address
      destination := server
      link_broadcast := decide (server = broadcast) }

/-! ## Conversion arithmetic lemmas -/

theorem u32Of_zero : u32Of 0#u32 = 0 := rfl

theorem u16Of_zero : u16Of 0#u16 = 0 := rfl

theorem ipOf_unspecified : ipOf unspecified = 0 := by
  simp only [ipOf, DhcpAddress.num_addr, u32Of]
  rfl

theorem ipOf_broadcast : ipOf broadcast = Dhcp.limitedBroadcast := by
  simp only [ipOf, DhcpAddress.num_addr, u32Of, Dhcp.limitedBroadcast]
  rfl

theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem u32Of_toNat (x : U32) : (u32Of x).toNat = x.val := by
  unfold u32Of
  have hx : x.val < 2 ^ 32 := x.hBounds
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hx

/-- `knownDest` as the RFC's address. -/
theorem ipOf_knownDest (known_tried : Bool) (known_server : Option Ipv4Addr) :
    ipOf (knownDest known_tried known_server) =
      if known_tried then Dhcp.limitedBroadcast
      else match known_server with | none => Dhcp.limitedBroadcast | some s => ipOf s := by
  cases known_tried <;> cases known_server <;> first | exact ipOf_broadcast | rfl

/-- `selectDest` as the RFC's address. -/
theorem ipOf_selectDest (tries : U64) (known_tried : Bool) (discover_destination : Ipv4Addr) :
    ipOf (selectDest tries known_tried discover_destination) =
      if (tries > 1#u64) && known_tried then Dhcp.limitedBroadcast
      else ipOf discover_destination := by
  rw [selectDest, apply_ite ipOf, ipOf_broadcast]

theorem ipOf_eq_limitedBroadcast (a : Ipv4Addr) :
    ipOf a = Dhcp.limitedBroadcast ↔ a = broadcast := by
  constructor
  · intro h
    have hn : (u32Of (num a)).toNat = Dhcp.limitedBroadcast.toNat := congrArg UInt32.toNat h
    rw [u32Of_toNat] at hn
    exact DhcpAddress.eq_addr.mpr (UScalar.eq_of_val_eq hn)
  · intro h
    subst h
    exact ipOf_broadcast

theorem word32_be32Bytes (w : U32) : Dhcp.word32 (be32Bytes w) 0 = u32Of w := by
  apply UInt32.toNat.inj
  have hw : w.val < 2 ^ 32 := w.hBounds
  have e : ∀ x : UInt8, (show Wire.Byte from ⟨x.toBitVec⟩).val = x.toNat := fun _ => rfl
  have e2 : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => by simp
  rw [u32Of_toNat]
  simp only [Dhcp.word32, Dhcp.be32, Dhcp.byteAt, be32Bytes, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Wire.beNat, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, e, e2, UInt32.toNat_ofNat']
  omega

/-- The four octets of an address read as the address. -/
theorem word32_octets (a : Ipv4Addr) : Dhcp.word32 (specBytes a.octets.val) 0 = ipOf a := by
  rw [ipOf, u32Of, DhcpAddress.num, CodecMeaning.u32_from_be_bytes]
  match a.octets.val, a.octets.property with
  | [_, _, _, _], _ => rfl

theorem u32Of_wrapping_add_one (x : U32) :
    u32Of (core.num.U32.wrapping_add x 1#u32) = u32Of x + 1 := by
  apply UInt32.toNat.inj
  rw [u32Of_toNat, UInt32.toNat_add, u32Of_toNat]
  have hwa : (core.num.U32.wrapping_add x 1#u32).val = (x.val + 1) % 2 ^ 32 := by
    change (x.bv + 1#32).toNat = (x.val + 1) % 2 ^ 32
    rw [BitVec.toNat_add]
    simp [UScalar.bv_toNat]
  rw [hwa]
  rfl

theorem specOctet_toNat (x : U8) : (specOctet x).toNat = x.val := rfl

/-! ## Parameter Request List filtering (before any DHCPDISCOVER) -/

theorem keptBeforeDiscover_specOctet (code : U8) (h : keptBeforeDiscover code = true) :
    specOctet code ≠ 51 ∧ specOctet code ≠ 58 ∧ specOctet code ≠ 59 := by
  simp only [keptBeforeDiscover, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨h51, h58⟩, h59⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    apply h51
    apply UScalar.eq_of_val_eq
    have := congrArg UInt8.toNat heq
    simpa [specOctet_toNat] using this
  · intro heq
    apply h58
    apply UScalar.eq_of_val_eq
    have := congrArg UInt8.toNat heq
    simpa [specOctet_toNat] using this
  · intro heq
    apply h59
    apply UScalar.eq_of_val_eq
    have := congrArg UInt8.toNat heq
    simpa [specOctet_toNat] using this

/-- The list a filtered request carries holds none of 51, 58 and 59 (RFC 2131
section 4.4.3). -/
theorem no_lease_codes_filtered (l : List U8) :
    ∀ c ∈ specBytes (l.filter keptBeforeDiscover), c ≠ 51 ∧ c ≠ 58 ∧ c ≠ 59 := by
  intro c hc
  simp only [specBytes, List.mem_map] at hc
  obtain ⟨u, hu_mem, rfl⟩ := hc
  rw [List.mem_filter] at hu_mem
  exact keptBeforeDiscover_specOctet u hu_mem.2


end DhcpEngineSend
