import DhcpEngineRfc
import DhcpRfcCheck

/-! # Concrete witnesses and inputs for `engines/dhcp/verification/Acceptance.lean`

Provides small, concrete values (`Client`, `Lease`, `Facts`, `Times`, `Entropy`,
`server.Server`, `server.reply.Request`, `server.Reply`, `server.Pool`, and a
valid `DHCPNAK` wire frame `nakWire`) so every `#rfc_acceptance` check in
`Acceptance.lean` proves non-vacuity and refutes concrete semantic mutants. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineCheck

/-- Construct a `Slice U8` from a short list of translated octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ 4294967295) : (sl l h).val = l :=
  Slice.from_val _ _

/-- Construct a `Vec U8` from a short list of translated octets. -/
def vecU8 (l : List U8) (h : l.length ≤ 4294967295 := by decide) : alloc.vec.Vec U8 :=
  { slice := sl l h }

/-- Identity `AsRef` for `Slice U8`. -/
def sliceAsRef : core.convert.AsRef (Slice U8) (Slice U8) :=
  { as_ref := fun s => ok s }

/-- Identity `Clone` for `Slice U8`. -/
def sliceClone : core.clone.Clone (Slice U8) :=
  { clone := fun s => ok s }

/-- Deterministic zero entropy source (`Unit`). -/
def zeroEntropy : Entropy Unit :=
  { word := fun _ _ => ok 0#u32
    bounded := fun _ _ _ => ok 0#u64 }

/-- Empty `ClientConfig` for Ethernet MAC `02:00:00:00:00:01`. -/
def sampleHw : List U8 := [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

def sampleHwBytes : Dhcp.Bytes := [2, 0, 0, 0, 0, 1]

def sampleConfig : ClientConfig :=
  { htype := 1#u8
    hw_addr := vecU8 sampleHw
    client_id := none
    prl := none
    vendor_class := none
    requested_ip := none
    requested_lease := none
    known_server := none
    maximum_size := 576#u16
    can_receive_unconfigured_unicast := true
    defaults := alloc.vec.Vec.new Parameter
    host := HostContext.STANDARD
    recognized_vendors := alloc.vec.Vec.new (alloc.vec.Vec U8)
    acceptable_servers := none
    required_offer_parameters := alloc.vec.Vec.new U8
    minimum_offer_lease := Duration.Seconds 60#u32
    collect_milliseconds := 0#u64
    request_attempts := 4#u64
    reboot_fallback := true
    transaction_identifiers := XidPolicy.Random
    retransmission_identifiers := XidPolicy.Reuse }

/-- An empty `Queue T 8#usize` backed by `Array.repeat`. -/
def emptyQueue (T : Type) : fictionet_core.queue.Queue T 8#usize :=
  { slots := Array.repeat 8#usize none
    head := 0#usize
    len := 0#usize }

theorem emptyQueue_holds (T : Type) : QueueProofs.Holds (emptyQueue T) [] := by
  have h8 : (8#usize).val = 8 := rfl
  have h0 : (0#usize).val = 0 := rfl
  refine ⟨rfl, by simp [h8], ⟨fun _ => by simp [emptyQueue, h0, h8], ?_⟩,
    fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  intro k _ hk
  rw [h8] at hk
  have hpos : QueueProofs.pos 8 0 k = k := by
    unfold QueueProofs.pos
    simp [hk]
  change (emptyQueue T).slots.val[QueueProofs.pos (8#usize).val (0#usize).val k]? = some none
  rw [h8, h0, hpos]
  simp only [emptyQueue, Array.repeat, h8]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega

/-- Empty scratch buffer of 512 bytes. -/
def sampleScratch : alloc.vec.Vec U8 :=
  { slice := Slice.from (List.replicate 512 0#u8) (by rw [List.length_replicate]; scalar_tac) }

/-- A clean `Client (Slice U8) 4#usize 8#usize` in the given phase. -/
def sampleClient (ph : Phase := Phase.Init) : Client (Slice U8) 4#usize 8#usize :=
  { now := 1000#u64
    next_at := none
    choose_at := none
    phase := ph
    xid := 0x12345678#u32
    last_xid := none
    entropy_index := 0#u64
    tries := 1#u64
    started_at := 0#u64
    request_at := 1000#u64
    discover_secs := 0#u16
    discover_destination := BROADCAST
    known_tried := false
    discover_sent := false
    reboot_rejected := false
    inform_address := none
    previous_address := none
    offer_count := 0#usize
    lease := none
    candidate := none
    chosen := none
    remembered := none
    releasing := none
    release_ahead := 0#usize
    offers := Array.repeat 4#usize none
    outputs := emptyQueue (Output (Slice U8))
    config := sampleConfig
    fallback := alloc.vec.Vec.new Parameter
    prl_filtered := none
    fallback_broadcast := false
    fallback_mask := none
    index := DhcpRfcCheck.emptyIndex
    scratch := sampleScratch }

/-- Host IP `192.0.2.10` (`0xC000020A`) and server IP `192.0.2.1` (`0xC0000201`). -/
def clientIp : U32 := 3221225994#u32
def serverIp : U32 := 3221225985#u32
def subnetMask24 : U32 := 4294967040#u32
def network24 : U32 := 3221225984#u32

def sampleConfigObj : Configuration (Slice U8) :=
  { address := clientIp
    source := none
    vendor := false
    covered := Codes.NONE
    broadcast := none }

/-- A concrete lease for `192.0.2.10` from `192.0.2.1`, T1 = 1_801_000 ms,
T2 = 3_151_000 ms, expiry = 3_601_000 ms (3600 s lease from t = 1000 ms). -/
def sampleLease : Lease (Slice U8) :=
  { configuration := sampleConfigObj
    server := serverIp
    origin := 1000#u64
    t1 := some 1801000#u64
    t2 := some 3151000#u64
    expires := some 3601000#u64 }

def sampleSpecLease : Dhcp.Lease :=
  { addr := UInt32.ofNat clientIp.val
    server := UInt32.ofNat serverIp.val
    t1 := some 1801000
    t2 := some 3151000
    expiry := some 3601000 }

def sampleTimes : Times :=
  { server := serverIp
    t1 := some 1801000#u64
    t2 := some 3151000#u64
    expires := some 3601000#u64 }

def sampleFacts : Facts :=
  { server_id := some serverIp
    lease_time := some (Duration.Seconds 3600#u32)
    renewal := none
    rebinding := none
    mask := some subnetMask24 }

/-- Minimal spec `Dhcp.Message` representing a valid DHCPACK matching `sampleFacts`
and `sampleLease` (server `192.0.2.1`, `yiaddr = 192.0.2.10`, lease 3600 s, mask `/24`). -/
def sampleAckMsg : Dhcp.Message :=
  { op := .bootReply
    htype := 1
    hlen := 6
    hops := 0
    xid := 0x12345678
    secs := 0
    broadcast := false
    reservedFlags := 0
    ciaddr := 0
    yiaddr := UInt32.ofNat clientIp.val
    siaddr := 0
    giaddr := 0
    chaddr := sampleHwBytes ++ List.replicate 10 0
    sname := .text []
    file := .text []
    opts := fun c =>
      match c.toNat with
      | 1 => some [255, 255, 255, 0]
      | 51 => some [0, 0, 14, 16]
      | 53 => some [5]
      | 54 => some [192, 0, 2, 1]
      | _ => none }

/-- Minimal spec `Dhcp.Message` representing a DHCPREQUEST. -/
def sampleReqMsg : Dhcp.Message :=
  { sampleAckMsg with
    op := .bootRequest
    yiaddr := 0
    opts := fun c =>
      match c.toNat with
      | 53 => some [3]
      | _ => none }

def sampleClientState (ph : Dhcp.ClientPhase) (ls : Option Dhcp.Lease := none)
    (ch : Option Dhcp.Message := none) : Dhcp.ClientState :=
  { phase := ph
    htype := 1
    hw := sampleHwBytes
    clientId := none
    xid := 0x12345678
    sentAt := 1000
    processStartedAt := 0
    discoverSecs := 0
    discoverDst := Dhcp.limitedBroadcast
    lease := ls
    remembered := none
    chosen := ch
    offers := []
    noReuse := []
    informAddr := none
    unicastLeft := 0
    lastDst := Dhcp.limitedBroadcast
    broadcastTried := true }

theorem sampleFacts_match :
    sampleFacts.server_id.map (fun s => UInt32.ofNat s.val) = sampleAckMsg.serverId ∧
    sampleFacts.lease_time.map (fun d => match d with
      | Duration.Seconds n => Dhcp.Duration.seconds n.val
      | Duration.Infinity => Dhcp.Duration.infinity) = sampleAckMsg.durationOpt 51 ∧
    sampleFacts.renewal.map (fun d => match d with
      | Duration.Seconds n => Dhcp.Duration.seconds n.val
      | Duration.Infinity => Dhcp.Duration.infinity) = sampleAckMsg.durationOpt 58 ∧
    sampleFacts.rebinding.map (fun d => match d with
      | Duration.Seconds n => Dhcp.Duration.seconds n.val
      | Duration.Infinity => Dhcp.Duration.infinity) = sampleAckMsg.durationOpt 59 ∧
    sampleFacts.mask.map (fun m => UInt32.ofNat m.val) = sampleAckMsg.addrOpt 1 := by
  decide +kernel

theorem sampleAck_d51 : sampleAckMsg.durationOpt 51 = some (.seconds 3600) := by decide +kernel
theorem sampleAck_d58 : sampleAckMsg.durationOpt 58 = none := by decide +kernel
theorem sampleAck_d59 : sampleAckMsg.durationOpt 59 = none := by decide +kernel

theorem sampleAck_leaseFrom :
    Dhcp.LeaseFrom 1000 sampleAckMsg sampleSpecLease := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · rw [sampleAck_d51]; rfl
  · intro d hd; rw [sampleAck_d58] at hd; cases hd
  · intro d hd; rw [sampleAck_d59] at hd; cases hd
  · unfold Dhcp.LeaseTimesOk; decide

theorem sampleAck_leaseShould0 :
    Dhcp.LeaseTimesShould 0 1000 sampleAckMsg sampleSpecLease := by
  unfold Dhcp.LeaseTimesShould
  rw [sampleAck_d51, sampleAck_d58, sampleAck_d59]
  dsimp only
  refine ⟨⟨1801000, rfl, by decide, by decide⟩, ⟨3151000, rfl, by decide, by decide⟩⟩

theorem sampleAck_matches :
    (sampleClientState .requesting none (some sampleAckMsg)).matches sampleAckMsg := by
  refine ⟨rfl, rfl, ?_⟩
  simp [sampleClientState, sampleAckMsg, Dhcp.Message.hwAddr, sampleHwBytes]

theorem sampleAck_leaseOf :
    (sampleClientState .requesting none (some sampleAckMsg)).LeaseOf sampleAckMsg sampleSpecLease :=
  ⟨sampleAck_leaseFrom, rfl⟩

/-! ## Concrete valid `DHCPNAK` wire frame (`nakWire`) -/

/-- A valid 250-byte `DHCPNAK` wire payload: `op = 2` (`BOOTREPLY`), `htype = 1`,
`hlen = 6`, `xid = 0x12345678`, `chaddr = 02:00:00:00:00:01`, magic cookie,
option 53 = 6 (`DHCPNAK`), option 54 = `192.0.2.1`, end (255). -/
def nakSpecBytes : Dhcp.Bytes :=
  [2, 1, 6, 0,
   0x12, 0x34, 0x56, 0x78] ++
  List.replicate 20 0 ++
  [2, 0, 0, 0, 0, 1] ++
  List.replicate 202 0 ++
  [99, 130, 83, 99,
   53, 1, 6,
   54, 4, 192, 0, 2, 1,
   255]

def nakWire : Slice U8 :=
  sl (nakSpecBytes.map fun x => ⟨x.toBitVec⟩) (by simp only [List.length_map]; decide +kernel)

theorem nakWire_bytes :
    nakWire.val.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) = nakSpecBytes := by
  simp only [nakWire, sl_val, List.map_map]
  conv_rhs => rw [← List.map_id nakSpecBytes]
  apply List.map_congr_left
  intro x _
  rfl

theorem nakWire_len : nakWire.val.length ≤ sampleScratch.val.length := by
  have h1 : nakWire.val.length = 250 := by simp [nakWire]; decide +kernel
  have h2 : sampleScratch.val.length = 512 := by
    simp only [sampleScratch, alloc.vec.Vec.val, Slice.from_val, List.length_replicate]
  omega

theorem nak_reading :
    (match Dhcp.decode nakSpecBytes with
     | .ok r =>
       r.deviations.isEmpty && (r.msg.op == .bootReply) &&
       (r.msg.msgType == some .nak) && (r.msg.xid == 0x12345678) &&
       (r.msg.htype == 1) && (r.msg.hwAddr == sampleHwBytes) &&
       (r.msg.opts 61).isNone
     | .error _ => false) = true := by
  decide +kernel

theorem nak_read :
    ∃ rd, Dhcp.decode nakSpecBytes = .ok rd ∧
      rd.deviations = [] ∧
      rd.msg.op = .bootReply ∧
      rd.msg.msgType = some .nak ∧
      rd.msg.xid = 0x12345678 ∧
      rd.msg.htype = 1 ∧
      rd.msg.hwAddr = sampleHwBytes ∧
      rd.msg.opts 61 = none := by
  have e := nak_reading
  cases hd : Dhcp.decode nakSpecBytes with
  | error err => rw [hd] at e; cases e
  | ok rd =>
    rw [hd] at e
    simp only [Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨⟨⟨hdev, hopb⟩, hmtb⟩, hxidb⟩, hhtb⟩, hhwb⟩, hcidb⟩ := e
    have hdev' : rd.deviations = [] := by
      cases h : rd.deviations <;> simp [h] at hdev; rfl
    have hop : rd.msg.op = .bootReply := by
      cases h : rd.msg.op <;> simp [h] at hopb; rfl
    have hmt : rd.msg.msgType = some .nak := by
      cases h : rd.msg.msgType with
      | none => simp [h] at hmtb
      | some mt => cases mt <;> simp [h] at hmtb; rfl
    have hcid : rd.msg.opts 61 = none := by
      cases h : rd.msg.opts 61 <;> simp [h] at hcidb; rfl
    exact ⟨rd, rfl, hdev', hop, hmt,
      beq_iff_eq.mp hxidb, beq_iff_eq.mp hhtb, beq_iff_eq.mp hhwb, hcid⟩

theorem nak_decoded :
    ∃ m, dhcp.decode nakWire = ok (.Ok m) ∧
      m.kind = dhcp.MessageType.Nak ∧
      m.header.xid = 0x12345678#u32 := by
  obtain ⟨r, hr, hv⟩ := DhcpRfc.decode_rfc nakWire
  cases r with
  | Err e =>
    rw [nakWire_bytes] at hv
    obtain ⟨rd, hd, -⟩ := nak_read
    rw [hd] at hv
    cases hv
  | Ok m =>
    rw [nakWire_bytes] at hv
    obtain ⟨rd, hd, -, hmt, -, -, -, -, hxid, -⟩ := hv
    obtain ⟨rd0, hd0, -, -, hmt0, hxid0, -⟩ := nak_read
    rw [hd0, Except.ok.injEq] at hd
    subst hd
    rw [hmt0] at hmt
    have hkind : m.kind = dhcp.MessageType.Nak := by
      cases hk : m.kind with
      | Nak => rfl
      | Discover | Offer | Request | Decline | Ack | Release | Inform =>
        rw [hk] at hmt; cases hmt
    have hxid' : m.header.xid = 0x12345678#u32 := by
      apply UScalar.eq_of_val_eq
      rw [hxid0] at hxid
      have hlt : m.header.xid.val < 2 ^ 32 := DhcpEngineValues.u32_lt m.header.xid
      have htn := congrArg UInt32.toNat hxid
      simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt] at htn
      exact htn.symm
    exact ⟨m, hr, hkind, hxid'⟩

/-! ## Server witnesses -/

def sampleServerRequest (gi : U32 := 0#u32) (bcast : Bool := false) : server.reply.Request :=
  { kind := dhcp.MessageType.Request
    htype := 1#u8
    hw_addr := vecU8 sampleHw
    xid := 0x12345678#u32
    broadcast := bcast
    ciaddr := 0#u32
    giaddr := gi
    client_id := none }

def sampleServerReply (k : server.ReplyType := .Nak) : server.Reply :=
  { kind := k
    htype := 1#u8
    hw_addr := vecU8 sampleHw
    xid := 0x12345678#u32
    broadcast := false
    ciaddr := 0#u32
    yiaddr := 0#u32
    siaddr := 0#u32
    giaddr := 0#u32
    server_id := serverIp
    lease_time := none
    renewal_time := none
    rebinding_time := none
    client_id := none
    parameters := alloc.vec.Vec.new Parameter
    server_name := alloc.vec.Vec.new U8
    boot_file := alloc.vec.Vec.new U8
    diagnostic := none }

def samplePool : server.Pool :=
  { network := network24
    mask := subnetMask24
    addresses := alloc.vec.Vec.new U32
    default_lease := Duration.Seconds 3600#u32
    maximum_lease := Duration.Seconds 86400#u32
    renewal_time := none
    rebinding_time := none }

def sampleServerConfig : server.ServerConfig :=
  { addresses := alloc.vec.Vec.new U32
    pools := { slice := Slice.from [samplePool] (by scalar_tac) }
    interface_pools := alloc.vec.Vec.new (U32 × Usize)
    relay_pools := alloc.vec.Vec.new (U32 × Usize)
    reachable_identifiers := alloc.vec.Vec.new (Usize × alloc.vec.Vec U32)
    registered_clients := none
    address_overrides := alloc.vec.Vec.new (server.ClientKey × U32)
    probes_disabled := alloc.vec.Vec.new Usize
    renewal_authority := alloc.vec.Vec.new Usize
    offer_milliseconds := 60000#u64
    hold := server.Hold.Reserves
    lease_requests := server.LeaseRequests.Honored
    client_lease_durations := alloc.vec.Vec.new (server.ClientKey × Duration)
    explicit_defaults := alloc.vec.Vec.new Parameter
    recognized := Codes.NONE
    host := HostContext.STANDARD
    client_parameters := alloc.vec.Vec.new (server.ClientKey × alloc.vec.Vec Parameter)
    class_parameters := alloc.vec.Vec.new (alloc.vec.Vec U8 × alloc.vec.Vec Parameter)
    subnet_parameters := alloc.vec.Vec.new (Usize × alloc.vec.Vec Parameter)
    boot_server := 0#u32
    server_name := alloc.vec.Vec.new U8
    boot_file := alloc.vec.Vec.new U8
    offer_capacity := 16#usize }

def sampleHeldOffer : server.HeldOffer :=
  { key := server.ClientKey.Hw 1#u8 (vecU8 sampleHw)
    address := clientIp
    pool := 0#usize
    held_until := 500#u64
    message := sampleServerReply .Offer
    hold := server.Hold.Reserves }

def sampleServerKey : server.ClientKey :=
  server.ClientKey.Hw 1#u8 (vecU8 sampleHw)

def sampleServerKey2 : server.ClientKey :=
  server.ClientKey.Hw 1#u8 (vecU8 [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8])

def sampleServerBinding : server.Binding :=
  { key := sampleServerKey
    address := clientIp
    pool := 0#usize
    committed_at := 0#u64
    expires := some 3600000#u64
    renewal_time := none
    rebinding_time := none
    activity := server.Activity.Active
    parameters := alloc.vec.Vec.new Parameter }

def sampleServer : server.Server (Slice U8) 8#usize :=
  { now := 1000#u64
    entropy_index := 0#u64
    storage := server.Storage.Ready
    after_stored := none
    outputs := emptyQueue server.ServerOutput
    bindings := alloc.vec.Vec.new server.Binding
    unavailable := alloc.vec.Vec.new U32
    offers := { slice := Slice.from [sampleHeldOffer] (by scalar_tac) }
    checks := alloc.vec.Vec.new (server.PendingOffer (Slice U8))
    config := sampleServerConfig }

def sampleServerWithBinding : server.Server (Slice U8) 8#usize :=
  { sampleServer with
    bindings := { slice := Slice.from [sampleServerBinding] (by scalar_tac) } }

def sampleServerUnavailable : server.Server (Slice U8) 8#usize :=
  { sampleServer with
    unavailable := { slice := Slice.from [clientIp] (by scalar_tac) } }

def sampleServerEmpty : server.Server (Slice U8) 8#usize :=
  { sampleServer with
    offers := alloc.vec.Vec.new server.HeldOffer }

theorem sampleServerEmpty_available :
    server.receive.Server.available sampleServerEmpty sampleServerKey clientIp = ok true := by
  unfold server.receive.Server.available
  dsimp only
  rw [DhcpEngineServer.contains_spec, bind_ok]
  have hu : clientIp ∉ (alloc.vec.Vec.deref sampleServerEmpty.unavailable).val := by
    simp [sampleServerEmpty, sampleServer, alloc.vec.Vec.deref]
  simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold server.receive.bound_elsewhere
  rw [server.receive.bound_elsewhere_loop.eq_def]
  have hb : ¬ (0#usize < Slice.len (alloc.vec.Vec.deref sampleServerEmpty.bindings)) := by
    simp [sampleServerEmpty, sampleServer, alloc.vec.Vec.deref]
  simp only [hb, ↓reduceIte, bind_ok, Bool.false_eq_true]
  unfold server.receive.offered_elsewhere
  rw [server.receive.offered_elsewhere_loop.eq_def]
  have ho : ¬ (0#usize < Slice.len (alloc.vec.Vec.deref sampleServerEmpty.offers)) := by
    simp [sampleServerEmpty, alloc.vec.Vec.deref]
  simp only [ho, ↓reduceIte, bind_ok, Bool.false_eq_true]
  unfold server.receive.checked_elsewhere
  rw [server.receive.checked_elsewhere_loop.eq_def]
  have hc : ¬ (0#usize < Slice.len (alloc.vec.Vec.deref sampleServerEmpty.checks)) := by
    simp [sampleServerEmpty, sampleServer, alloc.vec.Vec.deref]
  simp only [hc, ↓reduceIte, bind_ok]
  rfl

/-- Off-subnet IP `198.51.100.10` (`0xC633640A`), not on `192.0.2.0/24`. -/
def offSubnetIp : U32 := 3325256714#u32

def sampleSpecServerConfig : Dhcp.ServerConfig :=
  { explicit := fun _ => none
    recognizesHostParameter := fun _ => false
    perClient := fun _ _ => none
    perClass := fun _ _ => none
    perSubnet := fun _ _ => none
    pool := fun _ a => (a &&& UInt32.ofNat subnetMask24.val) = UInt32.ofNat network24.val
    subnetOf := fun a => a &&& UInt32.ofNat subnetMask24.val
    subnetMask := fun _ => UInt32.ofNat subnetMask24.val
    reachable := fun _ _ => True
    understandsClass := fun _ => false
    understandsVendor := fun _ => false
    canUnicast := fun _ _ => true
    defaultLease := .seconds 3600
    authority := fun _ => True }

def sampleSpecServerDb (offered : Dhcp.IPv4 → Option Dhcp.ClientKey) : Dhcp.ServerDb :=
  { binding := fun _ => none
    offered := offered
    unavailable := fun _ => false }

end DhcpEngineCheck
