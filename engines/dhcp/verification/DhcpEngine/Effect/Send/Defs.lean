import FictionetEngineDhcp.Groups.Client_elapsed
import FictionetEngineDhcp.Groups.Client_schedule_retry
import FictionetEngineDhcp.Groups.Client_schedule_renewal
import FictionetEngineDhcp.Groups.Client_clear_offers_loop
import FictionetEngineDhcp.Groups.Client_transaction_sequence
import FictionetEngineDhcp.Groups.Client_retransmission_xid
import FictionetEngineDhcp.Groups.Client_retransmission_draws
import FictionetEngineDhcp.Groups.Client_known_or_broadcast
import FictionetEngineDhcp.Groups.identity_sound
import FictionetEngineDhcp.Groups.fresh_identifiers
import FictionetEngineDhcp.Groups.lease_request_sound
import DhcpBehavior
import DhcpEngine.Effect.Client.Broadcast


open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineSend

variable {B M V D W S : Type _}

/-! ## Scalar and byte conversions -/

/-- Convert a translated Rust `u8` to the RFC spec's `UInt8`. -/
def specOctet (x : U8) : UInt8 := ⟨x.bv⟩

/-- Convert a list of translated Rust `u8`s to `Dhcp.Bytes`. -/
def specBytes (l : List U8) : Dhcp.Bytes := l.map specOctet

/-- Convert a translated Rust `u16` to `UInt16`. -/
def u16Of (x : U16) : UInt16 := UInt16.ofNat x.val

/-- Convert a translated Rust `u32` to `UInt32` (`Dhcp.IPv4`). -/
def u32Of (x : U32) : UInt32 := UInt32.ofNat x.val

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
none when the span does not lie there, which `Client::new` refuses. -/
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
    ciaddr := u32Of s.ciaddr
    yiaddr := 0
    siaddr := 0
    giaddr := 0
    chaddr := chaddrOf (hwOf cfg)
    sname := .text []
    file := .text []
    opts := fun c =>
      match c.toNat with
      | 50 => s.requested_ip.map be32Bytes
      | 51 => s.lease_time.map (fun d => be32Bytes (durationToWord d))
      | 53 => some [(sendTypeToMessageType s.kind).code]
      | 54 => s.server_id.map be32Bytes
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
  { srcIp := some (u32Of s.source)
    dstIp := u32Of s.destination
    dstPort := Dhcp.serverPort
    linkBroadcast := s.link_broadcast
    linkDst := none }

/-- Effective known-server or limited-broadcast destination used by `Client.message`. -/
def knownDest (known_tried : Bool) (known_server : Option U32) : U32 :=
  if known_tried then BROADCAST
  else match known_server with
    | none => BROADCAST
    | some s => s

/-- Effective destination for `Kind.Select`, including broadcast fallback when
`tries > 1` and `known_tried`. -/
def selectDest (tries : U64) (known_tried : Bool) (discover_destination : U32) : U32 :=
  if (tries > 1#u64) && known_tried then BROADCAST else discover_destination

/-- Map an engine `Kind` (plus the client state and, for `Select`, the chosen
DHCPOFFER message) to the spec's `Dhcp.ClientSend`. -/
def kindToClientSend {OFFERS OUT : Usize}
    (self : Client B M V D W S OFFERS OUT) (offer : Dhcp.Message) : Kind → Dhcp.ClientSend
  | .Discover => .discover (u32Of (knownDest self.known_tried self.config.known_server))
  | .Select _ _ _ =>
    .requestSelecting offer (u16Of self.discover_secs)
      (u32Of (selectDest self.tries self.known_tried self.discover_destination))
      (self.tries != 1#u64)
  | .Reboot address => .requestInitReboot (u32Of address)
  | .Renew address server => .requestRenewing (u32Of address) (u32Of server)
  | .Rebind address => .requestRebinding (u32Of address)
  | .Inform address => .inform (u32Of address)
  | .Decline address server => .decline (u32Of address) (u32Of server)
  | .Release address server => .release (u32Of address) (u32Of server)

/-- Whether the client needs the BROADCAST flag for a given `Kind`: unconfigured
exchanges (`Discover`, `Select`, `Reboot`) need broadcast whenever the interface
cannot receive unconfigured unicast or has an empty hardware address; configured
and Decline/Release exchanges do not. -/
def needsBroadcastFor (cfg : ClientConfig) : Kind → Bool
  | .Discover | .Select .. | .Reboot _ =>
    !cfg.can_receive_unconfigured_unicast || cfg.hlen == 0#u8
  | .Renew .. | .Rebind _ | .Inform _ | .Decline .. | .Release .. => false

/-- The fields `Client.message` fixes, given elapsed `secs`, written over
the send `_s`: a send `s` the code made has these fields exactly when
`s = expectedSend self secs s kind`. Today they are all of `Send`'s fields,
so nothing of `_s` is read; a field Rust adds comes from `_s`. -/
def expectedSend {OFFERS OUT : Usize}
    (self : Client B M V D W S OFFERS OUT) (secs : U16) (_s : Send) : Kind → Send
  | .Discover =>
    let dst := knownDest self.known_tried self.config.known_server
    { _s with
      kind := .Discover
      xid := self.xid
      secs := secs
      broadcast := (!self.config.can_receive_unconfigured_unicast) ||
        (self.config.hlen = 0#u8)
      ciaddr := 0#u32
      server_id := none
      requested_ip := self.config.requested_ip
      lease_time := self.config.requested_lease
      prl := .Configured
      extras := true
      diagnostic := .None
      source := 0#u32
      destination := dst
      link_broadcast := decide (dst = BROADCAST) }
  | .Select xid server address =>
    let dst := selectDest self.tries self.known_tried self.discover_destination
    { _s with
      kind := .Request
      xid := if self.tries = 1#u64 then xid else self.xid
      secs := self.discover_secs
      broadcast := (!self.config.can_receive_unconfigured_unicast) ||
        (self.config.hlen = 0#u8)
      ciaddr := 0#u32
      server_id := some server
      requested_ip := some address
      lease_time := self.config.requested_lease
      prl := .Configured
      extras := true
      diagnostic := .None
      source := 0#u32
      destination := dst
      link_broadcast := decide (dst = BROADCAST) }
  | .Reboot address =>
    let dst := knownDest self.known_tried self.config.known_server
    { _s with
      kind := .Request
      xid := self.xid
      secs := secs
      broadcast := (!self.config.can_receive_unconfigured_unicast) ||
        (self.config.hlen = 0#u8)
      ciaddr := 0#u32
      server_id := none
      requested_ip := some address
      lease_time := self.config.requested_lease
      prl := .Configured
      extras := true
      diagnostic := .None
      source := 0#u32
      destination := dst
      link_broadcast := decide (dst = BROADCAST) }
  | .Renew address server =>
    { _s with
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
      link_broadcast := decide (server = BROADCAST) }
  | .Rebind address =>
    { _s with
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
      destination := BROADCAST
      link_broadcast := true }
  | .Inform address =>
    let dst := knownDest self.known_tried self.config.known_server
    { _s with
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
      link_broadcast := decide (dst = BROADCAST) }
  | .Decline address server =>
    { _s with
      kind := .Decline
      xid := self.xid
      secs := 0#u16
      broadcast := false
      ciaddr := 0#u32
      server_id := some server
      requested_ip := some address
      lease_time := none
      prl := .Omitted
      extras := false
      diagnostic := .InUse
      source := 0#u32
      destination := BROADCAST
      link_broadcast := true }
  | .Release address server =>
    { _s with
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
      link_broadcast := decide (server = BROADCAST) }

/-! ## Conversion arithmetic lemmas -/

theorem u32Of_zero : u32Of 0#u32 = 0 := rfl

theorem u16Of_zero : u16Of 0#u16 = 0 := rfl

theorem u32Of_broadcast : u32Of BROADCAST = Dhcp.limitedBroadcast := by
  rw [DhcpEffect.broadcast_eq]
  unfold u32Of Dhcp.limitedBroadcast
  rfl

theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem u32Of_toNat (x : U32) : (u32Of x).toNat = x.val := by
  unfold u32Of
  have hx : x.val < 2 ^ 32 := x.hBounds
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hx

theorem u32Of_eq_limitedBroadcast (x : U32) :
    u32Of x = Dhcp.limitedBroadcast ↔ x = BROADCAST := by
  constructor
  · intro h
    have hn : (u32Of x).toNat = Dhcp.limitedBroadcast.toNat := congrArg UInt32.toNat h
    rw [u32Of_toNat] at hn
    apply UScalar.eq_of_val_eq
    simpa [DhcpEffect.broadcast_eq, Dhcp.limitedBroadcast] using hn
  · intro h
    subst h
    exact u32Of_broadcast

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

/-! ## Configuration predicates -/

/-- `identity_sound` holds iff the hardware address fits in the 16-octet
`chaddr` field, the client identifier sent (if any) has length ≥ 2 or the
hardware address is non-empty, and an empty hardware address forbids
unconfigured unicast. -/
theorem identity_sound_spec (config : ClientConfig) :
    ∃ b, identity_sound config = ok b ∧
      (b = true ↔
        config.hlen.val ≤ 16 ∧
        (match config.client_id with
         | .Absent => config.hlen.val ≠ 0
         | .Hardware => config.hlen.val ≠ 0
         | .Octets id => 2 ≤ id.length.val) ∧
        (config.hlen.val ≠ 0 ∨ config.can_receive_unconfigured_unicast = false)) := by
  unfold identity_sound
  have hcast : lift (UScalar.cast .Usize config.hlen) = ok (UScalar.cast .Usize config.hlen) := rfl
  rw [hcast, bind_ok]
  generalize hn : UScalar.cast .Usize config.hlen = n
  have hnv : n.val = config.hlen.val := by rw [← hn]; scalar_tac
  have hle16 : n ≤ 16#usize ↔ config.hlen.val ≤ 16 := by
    simp [UScalar.le_equiv, hnv]
  have hne0 : (n != 0#usize) = true ↔ config.hlen.val ≠ 0 := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h heq
      apply h
      apply UScalar.eq_of_val_eq
      simpa [hnv] using heq
    · intro h heq
      apply h
      have := congrArg UScalar.val heq
      simpa [hnv] using this
  cases hcid : config.client_id with
  | Absent =>
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hle16, hne0,
      Bool.not_eq_true, and_assoc]
  | Hardware =>
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hle16, hne0,
      Bool.not_eq_true, and_assoc]
  | Octets id =>
    have hge2 : id.length ≥ 2#usize ↔ 2 ≤ id.length.val := by
      simp [ge_iff_le, UScalar.le_equiv]
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hle16, hne0, hge2,
      Bool.not_eq_true, and_assoc]

/-- Any `ClientConfig` accepted by `identity_sound` has `hlen ≤ 16`. -/
theorem identity_sound_hw_len {config : ClientConfig} (h : identity_sound config = ok true) :
    config.hlen.val ≤ 16 := by
  obtain ⟨b, hb, hiff⟩ := identity_sound_spec config
  rw [h, Result.ok.injEq] at hb
  subst hb
  exact (hiff.mp rfl).1

/-- `fresh_identifiers` accepts `Random` and `Sequential` and rejects `Reuse`
(RFC 2131 §4.1). -/
theorem fresh_identifiers_spec (policy : XidPolicy) :
    ∃ b, fresh_identifiers policy = ok b ∧
      (b = true ↔ policy = .Random ∨ policy = .Sequential) := by
  cases policy <;> simp [fresh_identifiers]

/-- `lease_request_sound` rejects finite `Seconds 0xFFFFFFFF` (reserved for
infinity, RFC 2131 §3.3). -/
theorem lease_request_sound_spec (lease : Option fictionet_engine_dhcp.Duration) :
    ∃ b, lease_request_sound lease = ok b ∧
      (b = true ↔ ∀ n, lease = some (.Seconds n) → n ≠ 4294967295#u32) := by
  cases lease with
  | none => simp [lease_request_sound]
  | some d =>
    cases d with
    | Seconds n => simp [lease_request_sound, bne_iff_ne]
    | Infinity => simp [lease_request_sound]

/-- `Client.known_or_broadcast` returns the configured server or `BROADCAST`. -/
theorem known_or_broadcast_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.known_or_broadcast coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (knownDest false self.config.known_server) := by
  unfold Client.known_or_broadcast knownDest
  cases self.config.known_server <;> rfl


end DhcpEngineSend
