import FictionetEngineDhcp.Groups.Client_elapsed
import FictionetEngineDhcp.Groups.Client_schedule_retry
import FictionetEngineDhcp.Groups.Client_schedule_renewal
import FictionetEngineDhcp.Groups.Client_clear_offers_loop
import FictionetEngineDhcp.Groups.Client_transaction_sequence
import FictionetEngineDhcp.Groups.Client_retransmission_xid
import FictionetEngineDhcp.Groups.Client_retransmission_draws
import FictionetEngineDhcp.Groups.Client_known_or_broadcast
import FictionetEngineDhcp.Groups.without_lease_codes_loop
import FictionetEngineDhcp.Groups.identity_sound
import FictionetEngineDhcp.Groups.fresh_identifiers
import FictionetEngineDhcp.Groups.lease_request_sound
import DhcpBehavior

/-!
# DHCPv4 Client Outgoing Messages, Timers, and Transaction Identifiers

Proves that the Aeneas-translated DHCPv4 client's outgoing message builder
(`Client.message`, `Client.elapsed`), backoff and renewal timers
(`Client.schedule_retry`, `Client.schedule_renewal`, `Client.restart`,
`retry_center`, `draw`), PRL filter (`without_lease_codes`), configuration
predicates (`identity_sound`, `fresh_identifiers`, `lease_request_sound`), and
transaction identifier generator (`Client.new_transaction`,
`Client.retransmission_xid`) satisfy the RFC 2131 / 2132 rules in
`DhcpProtoSpec` and `DhcpBehavior`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineSend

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

/-- Convert a client `Send` together with its `ClientConfig` and filtered PRL
into the spec's `Dhcp.Message`. -/
def sendToMessage (cfg : ClientConfig) (prlFiltered : Option (alloc.vec.Vec U8))
    (s : Send) : Dhcp.Message :=
  { op := .bootRequest
    htype := specOctet cfg.htype
    hlen := UInt8.ofNat cfg.hw_addr.val.length
    hops := 0
    xid := u32Of s.xid
    secs := u16Of s.secs
    broadcast := s.broadcast
    reservedFlags := 0
    ciaddr := u32Of s.ciaddr
    yiaddr := 0
    siaddr := 0
    giaddr := 0
    chaddr := chaddrOf cfg.hw_addr.val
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
        | .Configured => cfg.prl.map (fun v => specBytes v.val)
        | .Filtered => prlFiltered.map (fun v => specBytes v.val)
      | 56 => diagnosticBytes s.diagnostic
      | 57 => if s.extras then some (be16Bytes cfg.maximum_size) else none
      | 60 => if s.extras then cfg.vendor_class.map (fun v => specBytes v.val) else none
      | 61 => cfg.client_id.map (fun v => specBytes v.val)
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
def kindToClientSend {B M V D W S : Type _} {OFFERS OUT : Usize}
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
    !cfg.can_receive_unconfigured_unicast || cfg.hw_addr.val.length == 0
  | .Renew .. | .Rebind _ | .Inform _ | .Decline .. | .Release .. => false

/-- Exact `Send` structure produced by `Client.message` given elapsed `secs`. -/
def expectedSend {B M V D W S : Type _} {OFFERS OUT : Usize}
    (self : Client B M V D W S OFFERS OUT) (secs : U16) : Kind → Send
  | .Discover =>
    let dst := knownDest self.known_tried self.config.known_server
    { kind := .Discover
      xid := self.xid
      secs := secs
      broadcast := (!self.config.can_receive_unconfigured_unicast) ||
        (alloc.vec.Vec.len self.config.hw_addr = 0#usize)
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
    { kind := .Request
      xid := if self.tries = 1#u64 then xid else self.xid
      secs := self.discover_secs
      broadcast := (!self.config.can_receive_unconfigured_unicast) ||
        (alloc.vec.Vec.len self.config.hw_addr = 0#usize)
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
    { kind := .Request
      xid := self.xid
      secs := secs
      broadcast := (!self.config.can_receive_unconfigured_unicast) ||
        (alloc.vec.Vec.len self.config.hw_addr = 0#usize)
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
    { kind := .Request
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
    { kind := .Request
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
    { kind := .Inform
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
    { kind := .Decline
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
    { kind := .Release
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
  unfold u32Of BROADCAST Dhcp.limitedBroadcast
  rfl

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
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
    simpa [BROADCAST, Dhcp.limitedBroadcast] using hn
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

theorem vec_len_eq_zero_iff (v : alloc.vec.Vec U8) :
    decide (alloc.vec.Vec.len v = 0#usize) = (v.val.length == 0) := by
  have hv : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  by_cases h : v.val.length = 0
  · have h0 : alloc.vec.Vec.len v = 0#usize := by
      apply UScalar.eq_of_val_eq
      simpa [hv] using h
    rw [h0]
    simp [h]
  · have hne : alloc.vec.Vec.len v ≠ 0#usize := by
      intro h0
      have := congrArg UScalar.val h0
      rw [hv] at this
      exact h (by simpa using this)
    simp [h, hne]

/-! ## Parameter Request List filtering (`without_lease_codes`) -/

private def keepNonLeaseCode (code : U8) : Bool :=
  ((code != 51#u8) && (code != 58#u8)) && (code != 59#u8)

private theorem keepNonLeaseCode_specOctet (code : U8) (h : keepNonLeaseCode code = true) :
    specOctet code ≠ 51 ∧ specOctet code ≠ 58 ∧ specOctet code ≠ 59 := by
  simp only [keepNonLeaseCode, Bool.and_eq_true, bne_iff_ne] at h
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

private theorem without_lease_codes_loop_spec_aux (prl : Slice U8) :
    ∀ (n : Nat) (kept : alloc.vec.Vec U8) (i : Usize),
      i.val ≤ prl.val.length →
      prl.val.length - i.val = n →
      kept.val.length ≤ i.val →
      ∃ v, without_lease_codes_loop prl kept i = ok v ∧
        v.val = kept.val ++ (prl.val.drop i.val).filter keepNonLeaseCode := by
  intro n
  have hlen : (Slice.len prl).val = prl.val.length := by simp [Slice.len]
  induction n with
  | zero =>
    intro kept i hi hdiff _
    have heq : i.val = prl.val.length := by omega
    rw [without_lease_codes_loop]
    have hnotlt : ¬ (i < Slice.len prl) := by
      intro hlt
      have := (UScalar.lt_equiv _ _).1 hlt
      omega
    simp only [hnotlt, ↓reduceIte]
    refine ⟨kept, rfl, ?_⟩
    rw [heq, List.drop_length, List.filter_nil, List.append_nil]
  | succ k ih =>
    intro kept i hi hdiff hkept
    have hlt_nat : i.val < prl.val.length := by omega
    have hlt : i < Slice.len prl := (UScalar.lt_equiv _ _).2 (by omega)
    have hprl_max : prl.val.length ≤ Usize.max := prl.property
    have hidx : Slice.index_usize prl i = ok (prl.val[i.val]'hlt_nat) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hlt_nat]
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨i2, hi2_eq, hi2_val⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by omega))
    have hi2_nat : i2.val = i.val + 1 := by omega
    rw [without_lease_codes_loop]
    simp only [hlt, ↓reduceIte, hidx, bind_ok]
    have hdrop : prl.val.drop i.val = (prl.val[i.val]'hlt_nat) :: prl.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_nat
    by_cases hkeep : keepNonLeaseCode (prl.val[i.val]'hlt_nat) = true
    · have hpush_lt : kept.val.length < Usize.max := by omega
      obtain ⟨kept1, hpush_eq, hpush_val⟩ :=
        ok_of_spec (alloc.vec.Vec.push_spec kept (prl.val[i.val]'hlt_nat) hpush_lt)
      have hcond :
          ((((prl.val[i.val]'hlt_nat) != 51#u8) && ((prl.val[i.val]'hlt_nat) != 58#u8)) &&
            ((prl.val[i.val]'hlt_nat) != 59#u8)) = true := hkeep
      simp only [hcond, ↓reduceIte, hpush_eq, bind_ok, hi2_eq]
      obtain ⟨v, hv_eq, hv_val⟩ := ih kept1 i2 (by omega) (by omega)
        (by rw [hpush_val, List.length_append, List.length_singleton]; omega)
      refine ⟨v, hv_eq, ?_⟩
      rw [hv_val, hpush_val, hi2_nat, hdrop, List.filter_cons]
      simp [hkeep]
    · have hcond :
          ((((prl.val[i.val]'hlt_nat) != 51#u8) && ((prl.val[i.val]'hlt_nat) != 58#u8)) &&
            ((prl.val[i.val]'hlt_nat) != 59#u8)) = false := by
        cases hval : keepNonLeaseCode (prl.val[i.val]'hlt_nat)
        · exact hval
        · exact absurd hval hkeep
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_ok, hi2_eq]
      obtain ⟨v, hv_eq, hv_val⟩ := ih kept i2 (by omega) (by omega) (by omega)
      refine ⟨v, hv_eq, ?_⟩
      have hkf : keepNonLeaseCode (prl.val[i.val]'hlt_nat) = false := hcond
      rw [hv_val, hi2_nat, hdrop, List.filter_cons, hkf]
      rfl

/-- `without_lease_codes` always succeeds and drops option codes 51 (lease time),
58 (T1), and 59 (T2) while preserving all other requested codes in order
(RFC 2131 §4.4.3). -/
theorem without_lease_codes_spec (prl : Slice U8) :
    ∃ v, without_lease_codes prl = ok v ∧
      v.val = prl.val.filter (fun code => ((code != 51#u8) && (code != 58#u8)) && (code != 59#u8)) ∧
      (∀ c ∈ specBytes v.val, c ≠ 51 ∧ c ≠ 58 ∧ c ≠ 59) := by
  obtain ⟨v, hv_eq, hv_val⟩ :=
    without_lease_codes_loop_spec_aux prl prl.val.length (alloc.vec.Vec.new U8) 0#usize
      (Nat.zero_le _) (Nat.sub_zero _) (by simp [alloc.vec.Vec.new])
  have hval : v.val = prl.val.filter keepNonLeaseCode := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.from_val] using hv_val
  refine ⟨v, hv_eq, hval, ?_⟩
  intro c hc
  simp only [specBytes, List.mem_map] at hc
  obtain ⟨u, hu_mem, rfl⟩ := hc
  rw [hval, List.mem_filter] at hu_mem
  exact keepNonLeaseCode_specOctet u hu_mem.2

/-- Corollary: the output of `without_lease_codes` contains none of 51, 58, 59. -/
theorem no_lease_codes_of_without_lease_codes {prl : Slice U8} {v : alloc.vec.Vec U8}
    (h : without_lease_codes prl = ok v) :
    ¬ (51 ∈ specBytes v.val ∨ 58 ∈ specBytes v.val ∨ 59 ∈ specBytes v.val) := by
  obtain ⟨v', hv', -, hno⟩ := without_lease_codes_spec prl
  rw [hv', Result.ok.injEq] at h
  subst h
  rintro (h51 | h58 | h59)
  · exact (hno 51 h51).1 rfl
  · exact (hno 58 h58).2.1 rfl
  · exact (hno 59 h59).2.2 rfl

/-! ## Configuration predicates -/

/-- `identity_sound` holds iff `hw_addr` fits in the 16-octet `chaddr` field,
either `client_id` has length ≥ 2 or `hw_addr` is non-empty, and an empty
`hw_addr` forbids unconfigured unicast. -/
theorem identity_sound_spec (config : ClientConfig) :
    ∃ b, identity_sound config = ok b ∧
      (b = true ↔
        config.hw_addr.val.length ≤ 16 ∧
        (match config.client_id with
         | none => config.hw_addr.val.length ≠ 0
         | some id => 2 ≤ id.val.length) ∧
        (config.hw_addr.val.length ≠ 0 ∨ config.can_receive_unconfigured_unicast = false)) := by
  unfold identity_sound
  have hlen : (alloc.vec.Vec.len config.hw_addr).val = config.hw_addr.val.length := by
    simp [alloc.vec.Vec.len]
  have hle16 : alloc.vec.Vec.len config.hw_addr ≤ 16#usize ↔
      config.hw_addr.val.length ≤ 16 := by
    simp [UScalar.le_equiv, hlen]
  have hne0 : (alloc.vec.Vec.len config.hw_addr != 0#usize) = true ↔
      config.hw_addr.val.length ≠ 0 := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h heq
      apply h
      apply UScalar.eq_of_val_eq
      simpa [hlen] using heq
    · intro h heq
      apply h
      have := congrArg UScalar.val heq
      simpa [hlen] using this
  cases hcid : config.client_id with
  | none =>
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hle16, hne0,
      Bool.not_eq_true, and_assoc]
  | some id =>
    have hidlen : (alloc.vec.Vec.len id).val = id.val.length := by simp [alloc.vec.Vec.len]
    have hge2 : alloc.vec.Vec.len id ≥ 2#usize ↔ 2 ≤ id.val.length := by
      simp [ge_iff_le, UScalar.le_equiv, hidlen]
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hle16, hne0, hge2,
      Bool.not_eq_true, and_assoc]

/-- Any `ClientConfig` accepted by `identity_sound` has `hw_addr.val.length ≤ 16`. -/
theorem identity_sound_hw_len {config : ClientConfig} (h : identity_sound config = ok true) :
    config.hw_addr.val.length ≤ 16 := by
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
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.known_or_broadcast coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (knownDest false self.config.known_server) := by
  unfold Client.known_or_broadcast knownDest
  cases self.config.known_server <;> rfl

/-! ## Elapsed seconds (`Client.elapsed`) -/

/-- `Client.elapsed` always succeeds and returns either `0` or
`(self.now.val - self.started_at.val) / 1000` (RFC 2131 Table 5 'secs'). -/
theorem elapsed_spec
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    ∃ s, Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self = ok s ∧
      (s.val = 0 ∨ s.val = (self.now.val - self.started_at.val) / 1000) ∧
      s.val =
        if self.started_at.val ≤ self.now.val ∧
            (self.now.val - self.started_at.val) / 1000 ≤ 65535 then
          (self.now.val - self.started_at.val) / 1000
        else 0 := by
  unfold Client.elapsed
  by_cases hge : self.now ≥ self.started_at
  · have hge_nat : self.started_at.val ≤ self.now.val := by
      simpa [ge_iff_le, UScalar.le_equiv] using hge
    obtain ⟨since, hsince_eq, hsince_val, -⟩ :=
      ok_of_spec (U64.sub_spec (x := self.now) (y := self.started_at) hge_nat)
    obtain ⟨seconds, hsec_eq, hsec_val⟩ :=
      ok_of_spec (U64.div_spec (x := since) (y := 1000#u64) (by decide))
    have h1000 : (1000#u64).val = 1000 := rfl
    have h65535 : (65535#u64).val = 65535 := rfl
    have hu16 : 2 ^ UScalarTy.U16.numBits = 65536 := rfl
    have hsec_nat : seconds.val = (self.now.val - self.started_at.val) / 1000 := by
      rw [hsec_val, hsince_val, h1000]
    simp only [hge, ↓reduceIte, hsince_eq, bind_ok, hsec_eq]
    by_cases hle65 : seconds ≤ 65535#u64
    · have hle65_nat : seconds.val ≤ 65535 := by
        have := (UScalar.le_equiv _ _).1 hle65
        omega
      have hcast_val : (UScalar.cast .U16 seconds).val = seconds.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨UScalar.cast .U16 seconds, by simp [hle65], ?_, ?_⟩
      · right; rw [hcast_val, hsec_nat]
      · have hcond : self.started_at.val ≤ self.now.val ∧
            (self.now.val - self.started_at.val) / 1000 ≤ 65535 := by omega
        simp [hcond, hcast_val, hsec_nat]
    · have hgt65_nat : ¬ ((self.now.val - self.started_at.val) / 1000 ≤ 65535) := by
        have := (UScalar.le_equiv seconds 65535#u64).not.1 hle65
        omega
      refine ⟨0#u16, by simp [hle65], Or.inl rfl, ?_⟩
      simp [hgt65_nat]
  · have hlt_nat : ¬ (self.started_at.val ≤ self.now.val) := by
      simpa [ge_iff_le, UScalar.le_equiv] using hge
    obtain ⟨z, hz_eq, hz_val⟩ :=
      ok_of_spec (U64.div_spec (x := 0#u64) (y := 1000#u64) (by decide))
    have hz0 : z = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz_val)
    subst hz0
    have hle0 : (0#u64 : U64) ≤ 65535#u64 := by decide
    simp only [hge, ↓reduceIte, bind_ok, hz_eq, hle0]
    refine ⟨UScalar.cast .U16 0#u64, rfl, Or.inl rfl, ?_⟩
    simp [hlt_nat]

/-- `Client.elapsed` depends only on `now` and `started_at`. -/
private theorem elapsed_irrel
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self self' : Client B M V D W S OFFERS OUT)
    (hnow : self'.now = self.now) (hstart : self'.started_at = self.started_at) :
    Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self' =
      Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self := by
  unfold Client.elapsed
  rw [hnow, hstart]

/-! ## Outgoing message builder (`Client.message`) -/

/-- `Client.message` always succeeds for any client state and `Kind`, producing
the exact fields of `expectedSend`. -/
theorem message_spec
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) :
    ∃ secs send,
      Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self = ok secs ∧
      Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send ∧
      (secs.val = 0 ∨ secs.val = (self.now.val - self.started_at.val) / 1000) ∧
      send = expectedSend self secs kind := by
  obtain ⟨secs, hsecs, hsecs_val, -⟩ :=
    elapsed_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self
  refine ⟨secs, expectedSend self secs kind, hsecs, ?_, hsecs_val, rfl⟩
  unfold Client.message
  dsimp only
  have hel : ∀ (s' : Client B M V D W S OFFERS OUT), s'.now = self.now → s'.started_at = self.started_at →
      Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst s' = ok secs :=
    fun s' h1 h2 => (elapsed_irrel _ _ self s' h1 h2).trans hsecs
  cases hkt : self.known_tried with
  | true =>
    simp only [↓reduceIte, bind_ok, hel]
    cases kind with
    | Discover => simp [expectedSend, knownDest, hkt]
    | Select xid server address =>
      by_cases ht : self.tries = 1#u64
      · simp [expectedSend, selectDest, hkt, ht]
      · by_cases hgt : 1 < self.tries.val <;>
          simp [expectedSend, selectDest, hkt, ht, hgt]
    | Reboot address => simp [expectedSend, knownDest, hkt]
    | Renew address server => simp [expectedSend]
    | Rebind address => simp [expectedSend]
    | Inform address => cases hds : self.discover_sent <;> simp [expectedSend, knownDest, hkt, hds]
    | Decline address server => simp [expectedSend]
    | Release address server => simp [expectedSend]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hks : self.config.known_server with
    | none =>
      simp only [bind_ok, hel]
      cases kind with
      | Discover => simp [expectedSend, knownDest, hkt, hks]
      | Select xid server address =>
        by_cases ht : self.tries = 1#u64 <;> simp [expectedSend, selectDest, hkt, ht]
      | Reboot address => simp [expectedSend, knownDest, hkt, hks]
      | Renew address server => simp [expectedSend]
      | Rebind address => simp [expectedSend]
      | Inform address =>
        cases hds : self.discover_sent <;> simp [expectedSend, knownDest, hkt, hks, hds]
      | Decline address server => simp [expectedSend]
      | Release address server => simp [expectedSend]
    | some s =>
      simp only [bind_ok, hel]
      cases kind with
      | Discover => simp [expectedSend, knownDest, hkt, hks]
      | Select xid server address =>
        by_cases ht : self.tries = 1#u64 <;> simp [expectedSend, selectDest, hkt, ht]
      | Reboot address => simp [expectedSend, knownDest, hkt, hks]
      | Renew address server => simp [expectedSend]
      | Rebind address => simp [expectedSend]
      | Inform address =>
        cases hds : self.discover_sent <;> simp [expectedSend, knownDest, hkt, hks, hds]
      | Decline address server => simp [expectedSend]
      | Release address server => simp [expectedSend]

/-! ## RFC 2131 / 2132 conformance of `Client.message` -/

private theorem sendToMessage_hwAddr (cfg : ClientConfig)
    (prlFiltered : Option (alloc.vec.Vec U8)) (s : Send)
    (hhw : cfg.hw_addr.val.length ≤ 16) :
    (sendToMessage cfg prlFiltered s).hlen.toNat = (specBytes cfg.hw_addr.val).length ∧
    (sendToMessage cfg prlFiltered s).hwAddr = specBytes cfg.hw_addr.val := by
  have hlen_nat : (UInt8.ofNat cfg.hw_addr.val.length).toNat = cfg.hw_addr.val.length := by
    simp [Nat.mod_eq_of_lt (by omega : cfg.hw_addr.val.length < 256)]
  have hspec_len : (specBytes cfg.hw_addr.val).length = cfg.hw_addr.val.length := by
    simp [specBytes]
  refine ⟨by simp [sendToMessage, hlen_nat, hspec_len], ?_⟩
  simp only [Dhcp.Message.hwAddr, sendToMessage, chaddrOf, hlen_nat]
  have htake16 : (specBytes cfg.hw_addr.val).take 16 = specBytes cfg.hw_addr.val :=
    List.take_of_length_le (by omega)
  rw [htake16, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem sendToMessage_msgType (cfg : ClientConfig)
    (prlFiltered : Option (alloc.vec.Vec U8)) (s : Send) :
    (sendToMessage cfg prlFiltered s).msgType = some (sendTypeToMessageType s.kind) := by
  cases h : s.kind <;>
    simp [Dhcp.Message.msgType, Dhcp.Message.value, Dhcp.kindOf, Dhcp.Kind.decode,
      Dhcp.Kind.lengthOk, sendToMessage, sendTypeToMessageType, h, Dhcp.MessageType.code,
      Dhcp.MessageType.ofCode, Dhcp.byteAt]

private theorem sendToMessage_serverId (cfg : ClientConfig)
    (prlFiltered : Option (alloc.vec.Vec U8)) (s : Send) :
    (sendToMessage cfg prlFiltered s).serverId = s.server_id.map u32Of := by
  cases h : s.server_id with
  | none =>
    simp [Dhcp.Message.serverId, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h]
  | some srv =>
    simp only [Dhcp.Message.serverId, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h,
      Option.map_some, Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, be32Bytes]
    simpa [be32Bytes] using congrArg Option.some (word32_be32Bytes srv)

private theorem sendToMessage_requestedIp (cfg : ClientConfig)
    (prlFiltered : Option (alloc.vec.Vec U8)) (s : Send) :
    (sendToMessage cfg prlFiltered s).requestedIp = s.requested_ip.map u32Of := by
  cases h : s.requested_ip with
  | none =>
    simp [Dhcp.Message.requestedIp, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h]
  | some ip =>
    simp only [Dhcp.Message.requestedIp, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h,
      Option.map_some, Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, be32Bytes]
    simpa [be32Bytes] using congrArg Option.some (word32_be32Bytes ip)

/-- Every message built by `Client.message` satisfies `Dhcp.ClientSendMust`
(RFC 2131 §2, §3, §4.3.2 Table 4, §4.4 Table 5). -/
theorem message_client_send_must
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hhw : self.config.hw_addr.val.length ≤ 16)
    (hoffer : ∀ xid server address, kind = .Select xid server address →
      offer.serverId = some (u32Of server) ∧
      offer.yiaddr = u32Of address ∧
      offer.xid = u32Of xid)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.ClientSendMust (⟨self.config.htype.bv⟩) (specBytes self.config.hw_addr.val)
      (kindToClientSend self offer kind)
      (sendToMessage self.config self.prl_filtered send) := by
  obtain ⟨secs, send', -, hmsg', -, hsend_eq⟩ :=
    message_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind
  rw [hmsg', Result.ok.injEq] at hmsg
  subst hmsg
  subst hsend_eq
  obtain ⟨hhlen, hhwAddr⟩ := sendToMessage_hwAddr self.config self.prl_filtered _ hhw
  have hmt := sendToMessage_msgType self.config self.prl_filtered (expectedSend self secs kind)
  have hsid := sendToMessage_serverId self.config self.prl_filtered (expectedSend self secs kind)
  have hrip := sendToMessage_requestedIp self.config self.prl_filtered (expectedSend self secs kind)
  cases kind with
  | Discover =>
    refine ⟨rfl, rfl, hhlen, hhwAddr, rfl, rfl, rfl, rfl, rfl, rfl, hmt, ?_, trivial⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Select xid server address =>
    obtain ⟨hsid_o, hyi_o, hxid_o⟩ := hoffer xid server address rfl
    refine ⟨rfl, rfl, hhlen, hhwAddr, rfl, rfl, rfl, rfl, rfl, rfl, hmt, ?_, ?_⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> trivial
    · refine ⟨?_, ?_, ?_, ?_, rfl⟩
      · rw [hsid, hsid_o]; rfl
      · rw [hsid]; rfl
      · rw [hrip, hyi_o]; rfl
      · intro hretry
        have ht1 : self.tries = 1#u64 := by
          simpa [bne_eq_false_iff_eq] using hretry
        simp [sendToMessage, expectedSend, ht1, hxid_o]
  | Reboot address =>
    refine ⟨rfl, rfl, hhlen, hhwAddr, rfl, rfl, rfl, rfl, rfl, rfl, hmt, ?_, ?_⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> trivial
    · rw [hrip]; rfl
  | Renew address server =>
    refine ⟨rfl, rfl, hhlen, hhwAddr, rfl, rfl, rfl, rfl, rfl, rfl, hmt, ?_, trivial⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Rebind address =>
    refine ⟨rfl, rfl, hhlen, hhwAddr, rfl, rfl, rfl, rfl, rfl, rfl, hmt, ?_, trivial⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Inform address =>
    refine ⟨rfl, rfl, hhlen, hhwAddr, rfl, rfl, rfl, rfl, rfl, rfl, hmt, ?_, trivial⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Decline address server =>
    refine ⟨rfl, rfl, hhlen, hhwAddr, rfl, rfl, rfl, rfl, rfl, rfl, hmt, ?_, ?_⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> first | trivial | (split <;> trivial)
    · exact ⟨by rw [hrip]; rfl, by rw [hsid]; rfl, rfl, rfl⟩
  | Release address server =>
    refine ⟨rfl, rfl, hhlen, hhwAddr, rfl, rfl, rfl, rfl, rfl, rfl, hmt, ?_, ?_⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> first | trivial | (split <;> trivial)
    · exact ⟨by rw [hsid]; rfl, rfl, rfl⟩

private theorem hostAddress_ne_broadcast (a : U32)
    (h : Dhcp.hostAddress (u32Of a) = true) : a ≠ BROADCAST := by
  intro heq
  subst heq
  rw [u32Of_broadcast] at h
  exact absurd h (by decide)

/-- Helper: `knownDest` is either `limitedBroadcast` (with `linkBroadcast = true`)
or equals `known_server` (a host address, with `linkBroadcast = false`). -/
private theorem knownDest_ok (known_tried : Bool) (known_server : Option U32)
    (hknown : ∀ a, known_server = some a → Dhcp.hostAddress (u32Of a) = true) :
    (u32Of (knownDest known_tried known_server) = Dhcp.limitedBroadcast ∧
      decide (knownDest known_tried known_server = BROADCAST) = true) ∨
    (∃ a, known_server.map u32Of = some a ∧ Dhcp.hostAddress a = true ∧
      u32Of (knownDest known_tried known_server) = a ∧
      decide (knownDest known_tried known_server = BROADCAST) = false) := by
  unfold knownDest
  cases known_tried with
  | true =>
    left
    exact ⟨u32Of_broadcast, decide_eq_true rfl⟩
  | false =>
    cases known_server with
    | none =>
      left
      exact ⟨u32Of_broadcast, decide_eq_true rfl⟩
    | some s =>
      right
      have hh := hknown s rfl
      have hne := hostAddress_ne_broadcast s hh
      exact ⟨u32Of s, rfl, hh, rfl, decide_eq_false hne⟩

/-- `selectDest` falls back to `BROADCAST` on retransmissions after `known_tried`. -/
theorem selectDest_fallback (tries : U64) (discover_destination : U32)
    (ht : tries > 1#u64) :
    selectDest tries true discover_destination = BROADCAST := by
  simp [selectDest, ht]

/-- If `discover_destination` is `BROADCAST` or the configured `known_server`,
then so is `selectDest`. -/
theorem selectDest_known_or_broadcast (tries : U64) (known_tried : Bool)
    (known_server : Option U32) (discover_destination : U32)
    (hdisc : discover_destination = BROADCAST ∨ known_server = some discover_destination) :
    selectDest tries known_tried discover_destination = BROADCAST ∨
    known_server = some (selectDest tries known_tried discover_destination) := by
  unfold selectDest
  split
  · left; rfl
  · exact hdisc

/-- Every message built by `Client.message` satisfies `Dhcp.ClientDestOk`
(RFC 2131 §3.1 step 3, §4.1, §4.3.2, §4.4.1–§4.4.4). -/
theorem message_client_dest_ok
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (u32Of a) = true)
    (hsrv : ∀ a s, (kind = .Renew a s ∨ kind = .Release a s) → s ≠ BROADCAST)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.ClientDestOk (kindToClientSend self offer kind)
      (self.config.known_server.map u32Of) (sendToDest send) := by
  obtain ⟨secs, send', -, hmsg', -, hsend_eq⟩ :=
    message_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind
  rw [hmsg', Result.ok.injEq] at hmsg
  subst hmsg
  subst hsend_eq
  cases kind with
  | Discover =>
    refine ⟨rfl, rfl, knownDest_ok self.known_tried self.config.known_server hknown, rfl⟩
  | Select xid server address =>
    refine ⟨rfl, rfl, ?_, ?_, rfl⟩
    · intro hbcast
      simp only [sendToDest, expectedSend, decide_eq_true_eq]
      exact (u32Of_eq_limitedBroadcast _).mp hbcast
    · intro hnbcast
      simp only [sendToDest, expectedSend, decide_eq_false_iff_not]
      exact mt (u32Of_eq_limitedBroadcast _).mpr hnbcast
  | Reboot address =>
    exact ⟨rfl, knownDest_ok self.known_tried self.config.known_server hknown, rfl⟩
  | Renew address server =>
    exact ⟨rfl, rfl, decide_eq_false (hsrv address server (Or.inl rfl)), rfl⟩
  | Rebind address =>
    exact ⟨rfl, ⟨u32Of_broadcast, rfl⟩, rfl⟩
  | Inform address =>
    exact ⟨rfl, knownDest_ok self.known_tried self.config.known_server hknown, rfl⟩
  | Decline address server =>
    exact ⟨rfl, ⟨u32Of_broadcast, rfl⟩, rfl⟩
  | Release address server =>
    exact ⟨rfl, rfl, decide_eq_false (hsrv address server (Or.inr rfl)), rfl⟩

/-- Every message built by `Client.message` satisfies `Dhcp.ClientSendShould`:
BROADCAST bit per §4.1, option 56 ('message') per Table 5, option 57 ('maximum
DHCP message size') on DISCOVER/REQUEST per §3.5, and no lease-time codes
(51, 58, 59) in INFORM's PRL when `!self.discover_sent` per §4.4.3. -/
theorem message_client_send_should
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hinform : ∀ a, kind = .Inform a →
      self.discover_sent = false ∧
      ∀ v, self.prl_filtered = some v → ∀ c ∈ specBytes v.val, c ≠ 51 ∧ c ≠ 58 ∧ c ≠ 59)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.ClientSendShould (needsBroadcastFor self.config kind)
      (kindToClientSend self offer kind)
      (sendToMessage self.config self.prl_filtered send) := by
  obtain ⟨secs, send', -, hmsg', -, hsend_eq⟩ :=
    message_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind
  rw [hmsg', Result.ok.injEq] at hmsg
  subst hmsg
  subst hsend_eq
  have hbcast_eq :
      ((!self.config.can_receive_unconfigured_unicast) ||
        decide (alloc.vec.Vec.len self.config.hw_addr = 0#usize)) =
      (!self.config.can_receive_unconfigured_unicast ||
        self.config.hw_addr.val.length == 0) := by
    rw [vec_len_eq_zero_iff]
  cases kind with
  | Discover =>
    refine ⟨?_, (fun _ => by simpa [sendToMessage, expectedSend, needsBroadcastFor] using hbcast_eq),
      (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Select xid server address =>
    refine ⟨?_, (fun _ => by simpa [sendToMessage, expectedSend, needsBroadcastFor] using hbcast_eq),
      (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Reboot address =>
    refine ⟨?_, (fun _ => by simpa [sendToMessage, expectedSend, needsBroadcastFor] using hbcast_eq),
      (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Renew address server =>
    refine ⟨?_, (fun _ => rfl), (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Rebind address =>
    refine ⟨?_, (fun _ => rfl), (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Inform address =>
    obtain ⟨hds, hfilt⟩ := hinform address rfl
    refine ⟨?_, (fun _ => rfl), (fun h => by rcases h with h | h <;> cases h), ?_⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> trivial
    · intro _ l hl
      have h55 : (55 : UInt8).toNat = 55 := rfl
      simp only [Dhcp.Message.prl, sendToMessage, expectedSend, hds, Bool.false_eq_true,
        ↓reduceIte, h55] at hl
      cases hpf : self.prl_filtered with
      | none =>
        rw [hpf] at hl
        cases hl
      | some v =>
        rw [hpf] at hl
        simp only [Option.map_some, Option.some.injEq] at hl
        subst hl
        rintro (h51 | h58 | h59)
        · exact (hfilt v hpf 51 h51).1 rfl
        · exact (hfilt v hpf 58 h58).2.1 rfl
        · exact (hfilt v hpf 59 h59).2.2 rfl
  | Decline address server =>
    refine ⟨?_, (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> first | trivial | (split <;> trivial)
  | Release address server =>
    refine ⟨?_, (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> first | trivial | (split <;> trivial)

/-- Corollary: `Kind.Inform` before any DISCOVER with `prl_filtered` built by
`without_lease_codes` satisfies `Dhcp.ClientSendShould`. -/
theorem message_inform_client_send_should
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (address : U32) (offer : Dhcp.Message) (send : Send)
    (hds : self.discover_sent = false)
    (hpf : ∀ v, self.prl_filtered = some v → ∃ prl : Slice U8, without_lease_codes prl = ok v)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self
      (.Inform address) = ok send) :
    Dhcp.ClientSendShould false (kindToClientSend self offer (.Inform address))
      (sendToMessage self.config self.prl_filtered send) := by
  apply message_client_send_should coreconvertAsRefBSliceU8Inst corecloneCloneInst inst
    self (.Inform address) offer send _ hmsg
  intro a _
  refine ⟨hds, fun v hv => ?_⟩
  obtain ⟨prl, hwl⟩ := hpf v hv
  obtain ⟨v', hv', -, hno⟩ := without_lease_codes_spec prl
  rw [hv', Result.ok.injEq] at hwl
  subst hwl
  exact hno

/-- Every message built by `Client.message` satisfies `Dhcp.VendorClassShould`:
option 60 on non-Decline/Release messages equals `config.vendor_class`
(RFC 2131 §4.2, Table 5). -/
theorem message_vendor_class_should
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.VendorClassShould (self.config.vendor_class.map (fun v => specBytes v.val))
      (kindToClientSend self offer kind)
      (sendToMessage self.config self.prl_filtered send) := by
  obtain ⟨secs, send', -, hmsg', -, hsend_eq⟩ :=
    message_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind
  rw [hmsg', Result.ok.injEq] at hmsg
  subst hmsg
  subst hsend_eq
  cases kind <;> intro hdr
  all_goals first
    | rfl
    | (simp [kindToClientSend, Dhcp.ClientSend.declineOrRelease] at hdr)

/-! ## Retransmission backoff (`retry_center`, `draw`, `Client.schedule_retry`) -/

private theorem pow2_ge_16_of_ge_4 {k : Nat} (hk : 4 ≤ k) : 16 ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- `retry_center` returns `min (4000 * 2 ^ attempt.val) 64000` milliseconds
(RFC 2131 §4.1: 4 s, 8 s, 16 s, 32 s, 64 s cap). -/
theorem retry_center_spec (attempt : U64) :
    ∃ c, retry_center attempt = ok c ∧
      c.val = min (4000 * 2 ^ attempt.val) 64000 ∧
      4000 ≤ c.val ∧ c.val ≤ 64000 := by
  unfold retry_center
  by_cases h0 : attempt = 0#u64
  · subst h0
    exact ⟨4000#u64, rfl, by decide, by decide, by decide⟩
  · by_cases h1 : attempt = 1#u64
    · subst h1
      exact ⟨8000#u64, rfl, by decide, by decide, by decide⟩
    · by_cases h2 : attempt = 2#u64
      · subst h2
        exact ⟨16000#u64, rfl, by decide, by decide, by decide⟩
      · by_cases h3 : attempt = 3#u64
        · subst h3
          exact ⟨32000#u64, rfl, by decide, by decide, by decide⟩
        · have hv0 : attempt.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
          have hv1 : attempt.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
          have hv2 : attempt.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq h)
          have hv3 : attempt.val ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq h)
          have hge4 : 4 ≤ attempt.val := by omega
          have hpow : 16 ≤ 2 ^ attempt.val := pow2_ge_16_of_ge_4 hge4
          have hmin : min (4000 * 2 ^ attempt.val) 64000 = 64000 := Nat.min_eq_right (by omega)
          refine ⟨64000#u64, ?_, by simpa using hmin.symm, by decide, by decide⟩
          split <;> first | rfl | contradiction

/-- `draw` clamps the entropy draw to `[0, upper]`. -/
theorem draw_spec {E : Type _} (EntropyInst : Entropy E) (entropy : E)
    (index upper x : U64)
    (hbound : EntropyInst.bounded entropy index upper = ok x) :
    ∃ j, draw EntropyInst entropy index upper = ok j ∧
      j.val = min x.val upper.val ∧ j.val ≤ upper.val := by
  unfold draw
  rw [hbound, bind_ok]
  by_cases hgt : x > upper
  · have hgt_nat : upper.val < x.val := by simpa [gt_iff_lt, UScalar.lt_equiv] using hgt
    refine ⟨upper, by simp [hgt], ?_, Nat.le_refl _⟩
    omega
  · have hle_nat : x.val ≤ upper.val := by
      simp only [gt_iff_lt, UScalar.lt_equiv] at hgt
      omega
    refine ⟨x, by simp [hgt], ?_, hle_nat⟩
    omega

private theorem u64_add_ok (a b : U64) (h : a.val + b.val ≤ U64.max) :
    ∃ c : U64, a + b = ok c ∧ c.val = a.val + b.val :=
  ok_of_spec (U64.add_spec (x := a) (y := b) h)

private theorem u64_sub_ok (a b : U64) (h : b.val ≤ a.val) :
    ∃ c : U64, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc, hval, -⟩ := ok_of_spec (U64.sub_spec (x := a) (y := b) h)
  exact ⟨c, hc, hval⟩

private theorem u64_div_ok (a b : U64) (hb : b.val ≠ 0) :
    ∃ c : U64, a / b = ok c ∧ c.val = a.val / b.val :=
  ok_of_spec (U64.div_spec (x := a) (y := b) hb)

/-- `Client.schedule_retry` sets `next_at` to a timestamp obeying RFC 2131 §4.1
`Dhcp.BackoffShould` (4 s doubled up to 64 s, randomized by ±1 s). -/
theorem schedule_retry_backoff
    {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 2000#u64 = ok x) :
    ∃ self' t,
      Client.schedule_retry coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy = ok self' ∧
      self'.next_at = some t ∧
      self'.entropy_index.val = self.entropy_index.val + 1 ∧
      self'.now = self.now ∧
      Dhcp.BackoffShould (if self.tries.val = 0 then 0 else self.tries.val - 1)
        (t.val - self.now.val) := by
  obtain ⟨x, hx⟩ := hdraw
  have h1 : (1#u64).val = 1 := rfl
  have h1000 : (1000#u64).val = 1000 := rfl
  have h2000 : (2000#u64).val = 2000 := rfl
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  obtain ⟨attempt, hatt_eq, hatt_val⟩ :
      ∃ attempt : U64,
        (if self.tries = 0#u64 then ok 0#u64 else self.tries - 1#u64) = ok attempt ∧
        attempt.val = if self.tries.val = 0 then 0 else self.tries.val - 1 := by
    by_cases hz : self.tries = 0#u64
    · rw [hz]
      exact ⟨0#u64, by simp, rfl⟩
    · have hne : self.tries.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      obtain ⟨a, ha_eq, ha_val⟩ := u64_sub_ok self.tries 1#u64 (by omega)
      refine ⟨a, by simp [hz, ha_eq], ?_⟩
      simp [hne, ha_val, h1]
  obtain ⟨jitter, hj_eq, -, hj_le⟩ := draw_spec EntropyInst entropy self.entropy_index 2000#u64 x hx
  obtain ⟨center, hc_eq, hc_val, hc_lo, hc_hi⟩ := retry_center_spec attempt
  obtain ⟨i1, hi1_eq, hi1_val⟩ := u64_add_ok self.now center (by omega)
  obtain ⟨i2, hi2_eq, hi2_val⟩ := u64_sub_ok i1 1000#u64 (by omega)
  obtain ⟨i3, hi3_eq, hi3_val⟩ := u64_add_ok i2 jitter (by omega)
  obtain ⟨i4, hi4_eq, hi4_val⟩ := u64_add_ok self.entropy_index 1#u64 (by omega)
  refine ⟨{ self with next_at := some i3, entropy_index := i4 }, i3, ?_, rfl,
    by rw [hi4_val, h1], rfl, ?_⟩
  · unfold Client.schedule_retry
    rw [hatt_eq, bind_ok, hj_eq, bind_ok, hc_eq, bind_ok, hi1_eq, bind_ok,
      hi2_eq, bind_ok, hi3_eq, bind_ok, hi4_eq, bind_ok]
  · unfold Dhcp.BackoffShould
    rw [← hatt_val, ← hc_val]
    have hj2000 : jitter.val ≤ 2000 := by omega
    omega

/-- Exact delay computed by `Client.schedule_retry`: `min (4000 * 2^attempt) 64000 - 1000 + min x 2000`. -/
theorem schedule_retry_exact
    {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E) (x : U64)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hdraw : EntropyInst.bounded entropy self.entropy_index 2000#u64 = ok x) :
    ∃ self' t,
      Client.schedule_retry coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy = ok self' ∧
      self'.next_at = some t ∧
      t.val - self.now.val =
        min (4000 * 2 ^ (if self.tries.val = 0 then 0 else self.tries.val - 1)) 64000 - 1000 +
          min x.val 2000 := by
  have h1 : (1#u64).val = 1 := rfl
  have h1000 : (1000#u64).val = 1000 := rfl
  have h2000 : (2000#u64).val = 2000 := rfl
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  obtain ⟨attempt, hatt_eq, hatt_val⟩ :
      ∃ attempt : U64,
        (if self.tries = 0#u64 then ok 0#u64 else self.tries - 1#u64) = ok attempt ∧
        attempt.val = if self.tries.val = 0 then 0 else self.tries.val - 1 := by
    by_cases hz : self.tries = 0#u64
    · rw [hz]; exact ⟨0#u64, by simp, rfl⟩
    · have hne : self.tries.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      obtain ⟨a, ha_eq, ha_val⟩ := u64_sub_ok self.tries 1#u64 (by omega)
      refine ⟨a, by simp [hz, ha_eq], ?_⟩
      simp [hne, ha_val, h1]
  obtain ⟨jitter, hj_eq, hj_val, hj_le⟩ := draw_spec EntropyInst entropy self.entropy_index 2000#u64 x hdraw
  obtain ⟨center, hc_eq, hc_val, hc_lo, hc_hi⟩ := retry_center_spec attempt
  obtain ⟨i1, hi1_eq, hi1_val⟩ := u64_add_ok self.now center (by omega)
  obtain ⟨i2, hi2_eq, hi2_val⟩ := u64_sub_ok i1 1000#u64 (by omega)
  obtain ⟨i3, hi3_eq, hi3_val⟩ := u64_add_ok i2 jitter (by omega)
  obtain ⟨i4, hi4_eq, hi4_val⟩ := u64_add_ok self.entropy_index 1#u64 (by omega)
  refine ⟨{ self with next_at := some i3, entropy_index := i4 }, i3, ?_, rfl, ?_⟩
  · unfold Client.schedule_retry
    rw [hatt_eq, bind_ok, hj_eq, bind_ok, hc_eq, bind_ok, hi1_eq, bind_ok,
      hi2_eq, bind_ok, hi3_eq, bind_ok, hi4_eq, bind_ok]
  · rw [← hatt_val, ← hc_val]
    omega

private theorem foldl_range_even (A c : Nat) : ∀ (m a : Nat),
    (List.range (2 * m)).foldl (fun t w => t + (A + c * (w % 2))) a = a + 2 * m * A + c * m
  | 0, a => by simp
  | m + 1, a => by
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [e, List.range_succ, List.range_succ, List.foldl_append, List.foldl_append,
      foldl_range_even A c m a]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    rw [h1, h2]
    ring

private theorem filter_parity_ge (A c d : Nat) (hc : c ≠ 0) : ∀ (m : Nat),
    m ≤ ((List.range (2 * m)).filter (fun w => (A + c * (w % 2)) != d)).length
  | 0 => Nat.zero_le _
  | m + 1 => by
    have ih := filter_parity_ge A c d hc m
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [e, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    rw [h1, h2]
    by_cases hA : A = d
    · subst hA; simp [hc]; omega
    · simp [hA]; omega

private theorem target_min_eq (k : Nat) :
    min (4000 * 2 ^ k / 1 ^ k) ((some 64000).getD (4000 * 2 ^ k / 1 ^ k)) =
      4000 * 2 ^ (min k 4) := by
  simp only [Nat.one_pow, Nat.div_one, Option.getD_some]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · rw [Nat.min_eq_left (by omega : k ≤ 4)]
    have h : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.min_eq_left (by omega)
  · rw [Nat.min_eq_right hk]
    have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact Nat.min_eq_right (by omega)

/-- `Client.schedule_retry` and `Client.new_transaction` (under `XidPolicy.Random`)
jointly satisfy RFC 2131 §4.1 `Dhcp.ClientRandomMust` (`Dhcp.BackoffMust` and
`Dhcp.XidMapMust`) when driven by a uniform 32-bit entropy source. -/
theorem client_random_must_spec
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hpol : self.config.transaction_identifiers = XidPolicy.Random) :
    let ent : Entropy UInt32 :=
      { word := fun (w : UInt32) _ => ok (⟨w.toBitVec⟩ : U32)
        bounded := fun (w : UInt32) _ _ =>
          ok (if w.toNat % 2 = 0 then 1000#u64 else 2000#u64) }
    ∃ (pol : Dhcp.Backoff) (xidOf : UInt32 → UInt32),
      (∀ k w, ∃ s' t,
        Client.schedule_retry asRef cl inst ent
          { self with tries := match min k 4 with
              | 0 => 1#u64 | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64 } w = ok s' ∧
        s'.next_at = some t ∧
        t.val - self.now.val = pol k w) ∧
      (∀ w, ∃ s',
        Client.new_transaction asRef cl inst ent self w = ok s' ∧
        u32Of s'.xid = xidOf w) ∧
      Dhcp.ClientRandomMust pol xidOf := by
  intro ent
  let pol : Dhcp.Backoff := fun k w => 4000 * 2 ^ (min k 4) + 1000 * (w.toNat % 2)
  let xidOf : UInt32 → UInt32 := id
  have htr_aux : ∀ m ≤ 4,
      (if (match m with
        | 0 => (1#u64 : U64) | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64).val = 0 then 0
       else (match m with
        | 0 => (1#u64 : U64) | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64).val - 1) = m := by
    intro m hm
    rcases m with _ | _ | _ | _ | _ | n <;> first | rfl | omega
  have hsched : ∀ k w, ∃ s' t,
      Client.schedule_retry asRef cl inst ent
        { self with tries := match min k 4 with
            | 0 => 1#u64 | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64 } w = ok s' ∧
      s'.next_at = some t ∧
      t.val - self.now.val = pol k w := by
    intro k w
    have hdraw : ent.bounded w self.entropy_index 2000#u64 =
        ok (if w.toNat % 2 = 0 then 1000#u64 else 2000#u64) := rfl
    obtain ⟨s', t, hs', ht, hdiff⟩ :=
      schedule_retry_exact asRef cl inst ent
        { self with tries := match min k 4 with
            | 0 => 1#u64 | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64 }
        w _ hnow hent hdraw
    refine ⟨s', t, hs', ht, ?_⟩
    rw [hdiff, htr_aux (min k 4) (Nat.min_le_right k 4)]
    have hpow : 4000 * 2 ^ (min k 4) ≤ 64000 := by
      have : 2 ^ (min k 4) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right k 4)
      omega
    rw [Nat.min_eq_left hpow]
    have hge : 1000 ≤ 4000 * 2 ^ (min k 4) := by
      have : 1 ≤ 2 ^ (min k 4) := Nat.one_le_pow _ _ (by decide)
      omega
    dsimp only [pol]
    split
    · rename_i hpar
      simp only [hpar, Nat.mul_zero, Nat.add_zero]
      have h1000 : (1000#u64).val = 1000 := rfl
      omega
    · rename_i hpar
      have h1 : w.toNat % 2 = 1 := by omega
      simp only [h1, Nat.mul_one]
      have h2000 : (2000#u64).val = 2000 := rfl
      omega
  have hxid : ∀ w : UInt32, ∃ s',
      Client.new_transaction asRef cl inst ent self w = ok s' ∧ u32Of s'.xid = xidOf w := by
    intro w
    unfold Client.new_transaction Client.transaction_sequence
    rw [hpol]
    simp only [bind_ok]
    obtain ⟨i1, hi1, -⟩ := u64_add_ok self.entropy_index 1#u64 (by scalar_tac)
    have hword : ent.word w self.entropy_index = ok (⟨w.toBitVec⟩ : U32) := rfl
    simp only [hword, bind_ok, uncurry, hi1]
    refine ⟨_, rfl, ?_⟩
    apply UInt32.eq_of_toBitVec_eq
    change BitVec.ofNat 32 w.toBitVec.toNat = w.toBitVec
    simp
  have hmod2 : ∀ w : Nat, (UInt32.ofNat w).toNat % 2 = w % 2 := by
    intro w
    change (w % 2 ^ 32) % 2 = w % 2
    exact Nat.mod_mod_of_dvd w (by decide)
  have hmass : ∀ k, Dhcp.backoffMass pol k = 2 ^ 32 * (4000 * 2 ^ (min k 4)) + 1000 * 2 ^ 31 := by
    intro k
    unfold Dhcp.backoffMass
    have hw : ∀ w : Nat, pol k (UInt32.ofNat w) = 4000 * 2 ^ (min k 4) + 1000 * (w % 2) := by
      intro w
      dsimp only [pol]
      rw [hmod2]
    simp only [hw]
    have e : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
    rw [e, foldl_range_even]
    ring
  refine ⟨pol, xidOf, hsched, hxid, ⟨some 64000, 4000, 2, 1, 1000, ?_⟩, fun _ _ h => h⟩
  dsimp only
  refine ⟨by decide, fun c hc => by cases hc; decide, Nat.one_pos, Nat.one_lt_two,
    by decide, by decide, fun k w => ?_, fun k => ?_, fun k hk => ?_, fun k d => ?_⟩
  · rw [target_min_eq k]
    dsimp only [pol]
    have hm : w.toNat % 2 ≤ 1 := by omega
    have hge : 1000 ≤ 4000 * 2 ^ (min k 4) := by
      have : 1 ≤ 2 ^ (min k 4) := Nat.one_le_pow _ _ (by decide)
      omega
    omega
  · rw [target_min_eq k, hmass k]
    constructor <;> omega
  · rw [target_min_eq k, target_min_eq (k + 1)] at hk
    rw [hmass k, hmass (k + 1)]
    omega
  · have hw : ∀ w : Nat, pol k (UInt32.ofNat w) = 4000 * 2 ^ (min k 4) + 1000 * (w % 2) := by
      intro w
      dsimp only [pol]
      rw [hmod2]
    simp only [hw]
    have e : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
    rw [e]
    have h := filter_parity_ge (4000 * 2 ^ (min k 4)) 1000 d (by decide) (2 ^ 31)
    have hle : (2 : Nat) ^ 30 ≤ 2 ^ 31 := by norm_num
    omega

/-! ## Renewal / rebinding wait (`Client.schedule_renewal`) -/

/-- `Client.schedule_renewal` with `target = none` clears `next_at`. -/
theorem schedule_renewal_none
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.schedule_renewal coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self none =
      ok { self with next_at := none } := rfl

/-- `Client.schedule_renewal` with `target = some tg` schedules the next
retransmission at `now + max ((tg - now) / 2) 60000`, satisfying RFC 2131 §4.4.5
`Dhcp.RenewWaitShould`. -/
theorem schedule_renewal_wait
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (tg : U64)
    (hbound : self.now.val + max ((tg.val - self.now.val) / 2) 60000 ≤ U64.max) :
    ∃ self' t,
      Client.schedule_renewal coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self (some tg) =
        ok self' ∧
      self' = { self with next_at := some t } ∧
      self'.next_at = some t ∧
      Dhcp.RenewWaitShould self.now.val tg.val (t.val - self.now.val) := by
  unfold Client.schedule_renewal
  have h2 : (2#u64).val = 2 := rfl
  have h60000 : (60000#u64).val = 60000 := rfl
  obtain ⟨half, hhalf_eq, hhalf_val⟩ :
      ∃ half : U64,
        (if tg >= self.now then do
           let i ← tg - self.now
           i / 2#u64
         else ok 0#u64) = ok half ∧
        half.val = (tg.val - self.now.val) / 2 := by
    by_cases hge : tg ≥ self.now
    · have hge_nat : self.now.val ≤ tg.val := by simpa [ge_iff_le, UScalar.le_equiv] using hge
      obtain ⟨d, hd_eq, hd_val⟩ := u64_sub_ok tg self.now hge_nat
      obtain ⟨q, hq_eq, hq_val⟩ := u64_div_ok d 2#u64 (by decide)
      refine ⟨q, ?_, ?_⟩
      · simp [hge, hd_eq, hq_eq]
      · rw [hq_val, hd_val, h2]
    · have hlt_nat : tg.val < self.now.val := by
        simp only [ge_iff_le, UScalar.le_equiv] at hge
        omega
      refine ⟨0#u64, by simp [hge], ?_⟩
      have : tg.val - self.now.val = 0 := by omega
      simp [this]
  obtain ⟨wait, hwait_eq, hwait_val⟩ :
      ∃ wait : U64,
        (if half >= 60000#u64 then ok half else ok 60000#u64) = ok wait ∧
        wait.val = max ((tg.val - self.now.val) / 2) 60000 := by
    by_cases h60 : half ≥ 60000#u64
    · have h60_nat : 60000 ≤ half.val := by
        have := (UScalar.le_equiv 60000#u64 half).1 h60
        omega
      refine ⟨half, by simp [h60], ?_⟩
      omega
    · have hlt60 : half.val < 60000 := by
        have := (UScalar.le_equiv 60000#u64 half).not.1 h60
        omega
      refine ⟨60000#u64, by simp [h60], ?_⟩
      omega
  obtain ⟨t, ht_eq, ht_val⟩ := u64_add_ok self.now wait (by rw [hwait_val]; exact hbound)
  refine ⟨{ self with next_at := some t }, t, ?_, rfl, rfl, ?_⟩
  · dsimp only
    rw [hhalf_eq, bind_ok, hwait_eq, bind_ok, ht_eq, bind_ok]
  · unfold Dhcp.RenewWaitShould
    omega

/-! ## Clearing offers and restarting (`Client.clear_offers`, `Client.restart`) -/

private theorem clear_offers_loop_spec_aux
    {B M V D W S : Type _} {OFFERS OUT : Usize} :
    ∀ (n : Nat) (self : Client B M V D W S OFFERS OUT) (i : Usize)
      (hi : i.val ≤ OFFERS.val),
      OFFERS.val - i.val = n →
      (∀ j (hj : j < i.val), self.offers.val[j]'(by rw [self.offers.property]; omega) = none) →
      ∃ offers',
        Client.clear_offers_loop self i = ok { self with offers := offers' } ∧
        ∀ j (hj : j < offers'.val.length), offers'.val[j] = none := by
  intro n
  induction n with
  | zero =>
    intro self i hi hdiff hprev
    have heq : i.val = OFFERS.val := by omega
    rw [Client.clear_offers_loop]
    have hnotlt : ¬ (i < OFFERS) := by
      simp only [UScalar.lt_equiv]
      omega
    simp only [hnotlt, ↓reduceIte]
    refine ⟨self.offers, rfl, ?_⟩
    intro j hj
    have hj_lt : j < i.val := by rw [self.offers.property] at hj; omega
    exact hprev j hj_lt
  | succ k ih =>
    intro self i hi hdiff hprev
    have hlt_nat : i.val < OFFERS.val := by omega
    have hlt : i < OFFERS := by simpa [UScalar.lt_equiv] using hlt_nat
    have hlt_arr : i.val < self.offers.val.length := by rw [self.offers.property]; exact hlt_nat
    have hidx : Array.index_usize self.offers i = ok (self.offers.val[i.val]'hlt_arr) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hlt_arr]
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨i1, hi1_eq, hi1_val⟩ :=
      ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1_nat : i1.val = i.val + 1 := by omega
    let offers1 : Array (Option (Offer B)) OFFERS := self.offers.set i none
    rw [Client.clear_offers_loop]
    simp only [hlt, ↓reduceIte, Array.index_mut_usize, hidx, bind_tc_ok, bind_ok,
      core.option.Option.take, hi1_eq]
    have hprev1 :
        ∀ j (hj : j < i1.val),
          offers1.val[j]'(by rw [offers1.property]; omega) = none := by
      intro j hj
      by_cases hji : j = i.val
      · subst hji
        simp [offers1]
      · have hjlt : j < i.val := by omega
        simp [offers1, List.getElem_set_ne (Ne.symm hji), hprev j hjlt]
    exact ih { self with offers := offers1 } i1 (by omega) (by omega) hprev1

/-- `Client.clear_offers` always succeeds, zeroes all offer slots and
`offer_count`, and leaves every other field of `self` unchanged. -/
theorem clear_offers_spec
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    ∃ offers',
      Client.clear_offers coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
        ok { self with offers := offers', offer_count := 0#usize } ∧
      ∀ j (hj : j < offers'.val.length), offers'.val[j] = none := by
  unfold Client.clear_offers
  obtain ⟨offers', hloop, hnone⟩ :=
    clear_offers_loop_spec_aux OFFERS.val self 0#usize (Nat.zero_le _) (Nat.sub_zero _)
      (fun j hj => absurd hj (Nat.not_lt_zero j))
  refine ⟨offers', ?_, hnone⟩
  rw [hloop, bind_ok]

/-- General specification of `Client.restart`: clears state to `Phase.Init` and
schedules `next_at` in `[now + delay + 1000, now + delay + 10000]`. -/
theorem restart_spec
    {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E) (delay : U64)
    (hnow : self.now.val + delay.val + 10000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    ∃ self' t,
      Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy delay = ok self' ∧
      self'.next_at = some t ∧
      self'.phase = Phase.Init ∧
      self'.now = self.now ∧
      self'.started_at = self.now ∧
      self'.tries = 0#u64 ∧
      self'.lease = none ∧
      self'.candidate = none ∧
      self'.chosen = none ∧
      self'.remembered = none ∧
      self'.choose_at = none ∧
      self'.known_tried = false ∧
      self'.inform_address = none ∧
      self'.offer_count = 0#usize ∧
      self'.entropy_index.val = self.entropy_index.val + 1 ∧
      self.now.val + delay.val + 1000 ≤ t.val ∧
      t.val ≤ self.now.val + delay.val + 10000 := by
  obtain ⟨x, hx⟩ := hdraw
  have h1 : (1#u64).val = 1 := rfl
  have h1000 : (1000#u64).val = 1000 := rfl
  have h9000 : (9000#u64).val = 9000 := rfl
  obtain ⟨jitter, hj_eq, -, hj_le⟩ := draw_spec EntropyInst entropy self.entropy_index 9000#u64 x hx
  obtain ⟨i, hi_eq, hi_val⟩ := u64_add_ok self.now delay (by omega)
  obtain ⟨i1, hi1_eq, hi1_val⟩ := u64_add_ok i 1000#u64 (by omega)
  obtain ⟨i2, hi2_eq, hi2_val⟩ := u64_add_ok i1 jitter (by omega)
  obtain ⟨i3, hi3_eq, hi3_val⟩ := u64_add_ok self.entropy_index 1#u64 (by omega)
  let s0 : Client B M V D W S OFFERS OUT :=
    { self with
      next_at := some i2
      phase := Phase.Init
      entropy_index := i3
      lease := none
      candidate := none
      chosen := none
      remembered := none }
  obtain ⟨offers', hclr, -⟩ :=
    clear_offers_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst s0
  let s' : Client B M V D W S OFFERS OUT :=
    { s0 with
      offers := offers'
      offer_count := 0#usize
      choose_at := none
      tries := 0#u64
      started_at := self.now
      known_tried := false
      inform_address := none }
  refine ⟨s', i2, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [hi3_val, h1], by omega, by omega⟩
  unfold Client.restart
  rw [hj_eq, bind_ok, hi_eq, bind_ok, hi1_eq, bind_ok, hi2_eq, bind_ok, hi3_eq, bind_ok,
    hclr, bind_ok]

/-- `Client.restart` with `delay = 0` meets `Dhcp.StartDelayShould` (RFC 2131
§4.4.1: 1–10 s startup desynchronization), and with `delay = 10000` (used by
`Client.decline`) meets `Dhcp.DeclineRestartShould` (RFC 2131 §3.1 step 5:
at least 10 s after DHCPDECLINE). -/
theorem restart_delay_should
    {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (hnow : self.now.val + 20000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    (∃ self0 t0,
      Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 0#u64 = ok self0 ∧
      self0.next_at = some t0 ∧
      Dhcp.StartDelayShould self.now.val t0.val) ∧
    (∃ self10 t10,
      Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 10000#u64 = ok self10 ∧
      self10.next_at = some t10 ∧
      Dhcp.DeclineRestartShould self.now.val t10.val) := by
  have h0 : (0#u64).val = 0 := rfl
  have h10000 : (10000#u64).val = 10000 := rfl
  constructor
  · obtain ⟨self0, t0, hr, hnext, -, -, -, -, -, -, -, -, -, -, -, -, -, hlo, hhi⟩ :=
      restart_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 0#u64 (by omega) hent hdraw
    refine ⟨self0, t0, hr, hnext, ?_⟩
    unfold Dhcp.StartDelayShould
    omega
  · obtain ⟨self10, t10, hr, hnext, -, -, -, -, -, -, -, -, -, -, -, -, -, hlo, -⟩ :=
      restart_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 10000#u64 (by omega) hent hdraw
    refine ⟨self10, t10, hr, hnext, ?_⟩
    unfold Dhcp.DeclineRestartShould
    omega

/-- `Client.restart` with `delay = 0` meets `Dhcp.StartDelayShould`. -/
theorem restart_start_delay_should
    {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (hnow : self.now.val + 10000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    ∃ self' t,
      Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 0#u64 = ok self' ∧
      self'.next_at = some t ∧
      Dhcp.StartDelayShould self.now.val t.val := by
  have h0 : (0#u64).val = 0 := rfl
  obtain ⟨self', t, hr, hnext, -, -, -, -, -, -, -, -, -, -, -, -, -, hlo, hhi⟩ :=
    restart_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
      self entropy 0#u64 (by omega) hent hdraw
  exact ⟨self', t, hr, hnext, by unfold Dhcp.StartDelayShould; omega⟩

/-- `Client.restart` with `delay = 10000` meets `Dhcp.DeclineRestartShould`. -/
theorem restart_decline_delay_should
    {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (hnow : self.now.val + 20000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    ∃ self' t,
      Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 10000#u64 = ok self' ∧
      self'.next_at = some t ∧
      Dhcp.DeclineRestartShould self.now.val t.val := by
  have h10000 : (10000#u64).val = 10000 := rfl
  obtain ⟨self', t, hr, hnext, -, -, -, -, -, -, -, -, -, -, -, -, -, hlo, -⟩ :=
    restart_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
      self entropy 10000#u64 (by omega) hent hdraw
  exact ⟨self', t, hr, hnext, by unfold Dhcp.DeclineRestartShould; omega⟩

/-! ## Transaction identifier generation (`Client.new_transaction`, `Client.retransmission_xid`) -/

/-- The identity map on 32-bit random words satisfies `Dhcp.XidMapMust` (RFC 2131 §4.1). -/
theorem xidMap_id_must : Dhcp.XidMapMust id := fun _ _ h => h

/-- Exact behavior of `Client.transaction_sequence`. -/
theorem transaction_sequence_spec
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.transaction_sequence coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (match self.config.transaction_identifiers with
          | .Sequential => self.last_xid
          | .Random | .Reuse => none) := by
  unfold Client.transaction_sequence
  cases self.config.transaction_identifiers <;> rfl

/-- `Client.new_transaction` either uses the entropy word directly (always on
the first transaction when `last_xid = none`, or under `Random`/`Reuse`) or
increments `last_xid` modulo 2^32 (under `Sequential` after the first), matching
RFC 2131 §4.1 `Dhcp.XidMust id`. -/
theorem new_transaction_spec
    {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E) (w : U32)
    (hent : self.entropy_index.val < U64.max)
    (hword : EntropyInst.word entropy self.entropy_index = ok w) :
    ∃ self',
      Client.new_transaction coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy = ok self' ∧
      self'.last_xid = some self'.xid ∧
      self'.tries = 1#u64 ∧
      self'.request_at = self.now ∧
      self'.entropy_index.val = self.entropy_index.val + 1 ∧
      (self.last_xid = none → u32Of self'.xid = id (u32Of w)) ∧
      (u32Of self'.xid = id (u32Of w) ∨
        ∃ p, self.last_xid.map u32Of = some p ∧ u32Of self'.xid = p + 1) := by
  have h1 : (1#u64).val = 1 := rfl
  obtain ⟨i, hi_eq, hi_val⟩ := u64_add_ok self.entropy_index 1#u64 (by omega)
  have hi_nat : i.val = self.entropy_index.val + 1 := by omega
  unfold Client.new_transaction
  rw [transaction_sequence_spec, bind_ok]
  cases hp : self.config.transaction_identifiers with
  | Random =>
    let s' : Client B M V D W S OFFERS OUT :=
      { self with
        xid := w
        last_xid := some w
        entropy_index := i
        tries := 1#u64
        request_at := self.now }
    refine ⟨s', ?_, rfl, rfl, rfl, hi_nat, fun _ => rfl, Or.inl rfl⟩
    simp [hword, hi_eq, s']
  | Reuse =>
    let s' : Client B M V D W S OFFERS OUT :=
      { self with
        xid := w
        last_xid := some w
        entropy_index := i
        tries := 1#u64
        request_at := self.now }
    refine ⟨s', ?_, rfl, rfl, rfl, hi_nat, fun _ => rfl, Or.inl rfl⟩
    simp [hword, hi_eq, s']
  | Sequential =>
    cases hl : self.last_xid with
    | none =>
      let s' : Client B M V D W S OFFERS OUT :=
        { self with
          xid := w
          last_xid := some w
          entropy_index := i
          tries := 1#u64
          request_at := self.now }
      refine ⟨s', ?_, rfl, rfl, rfl, hi_nat, fun _ => rfl, Or.inl rfl⟩
      simp [hword, hi_eq, s']
    | some prev =>
      let next := core.num.U32.wrapping_add prev 1#u32
      let s' : Client B M V D W S OFFERS OUT :=
        { self with
          xid := next
          last_xid := some next
          entropy_index := i
          tries := 1#u64
          request_at := self.now }
      refine ⟨s', ?_, rfl, rfl, rfl, hi_nat, (fun h => by cases h), ?_⟩
      · simp [lift, hi_eq, s', next]
      · right
        exact ⟨u32Of prev, rfl, u32Of_wrapping_add_one prev⟩

/-- `Client.retransmission_xid` picks a fresh entropy word (`Random`), increments
the current `xid` modulo 2^32 (`Sequential`), or reuses the current `xid`
(`Reuse`), matching RFC 2131 §4.1 `Dhcp.XidMust id`. -/
theorem retransmission_xid_spec
    {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E) (w : U32)
    (hword : EntropyInst.word entropy self.entropy_index = ok w) :
    ∃ xid,
      Client.retransmission_xid coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy = ok xid ∧
      (match self.config.retransmission_identifiers with
       | .Random => u32Of xid = id (u32Of w)
       | .Sequential => u32Of xid = u32Of self.xid + 1
       | .Reuse => u32Of xid = u32Of self.xid) ∧
      (u32Of xid = id (u32Of w) ∨
        u32Of xid = u32Of self.xid + 1 ∨
        u32Of xid = u32Of self.xid) := by
  unfold Client.retransmission_xid
  cases self.config.retransmission_identifiers with
  | Random =>
    rw [hword]
    exact ⟨w, rfl, rfl, Or.inl rfl⟩
  | Sequential =>
    exact ⟨core.num.U32.wrapping_add self.xid 1#u32, rfl,
      u32Of_wrapping_add_one self.xid, Or.inr (Or.inl (u32Of_wrapping_add_one self.xid))⟩
  | Reuse =>
    exact ⟨self.xid, rfl, rfl, Or.inr (Or.inr rfl)⟩

/-- `Client.retransmission_draws` returns `1` for `Random` and `0` otherwise. -/
theorem retransmission_draws_spec
    {B M V D W S : Type _} {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.retransmission_draws coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (match self.config.retransmission_identifiers with
          | .Random => 1#u64
          | .Sequential | .Reuse => 0#u64) := by
  unfold Client.retransmission_draws
  cases self.config.retransmission_identifiers <;> rfl

end DhcpEngineSend
