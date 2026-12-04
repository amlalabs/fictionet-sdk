import DhcpEngine.Top.Rfc
import DhcpRfcCheck

/-! # Concrete witnesses and inputs for `engines/dhcp/verification/EngineDhcpAcceptance.lean`

Provides small, concrete values (`Client`, `Lease`, `Facts`, `Times`, `Entropy`,
and a
valid `DHCPNAK` wire frame `nakWire`) so every `#rfc_acceptance` check in
`EngineDhcpAcceptance.lean` proves non-vacuity and refutes concrete semantic mutants. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineCheck

/-- Construct a `Slice U8` from a short list of translated octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ 4294967295) : (sl l h).val = l :=
  Slice.from_val _ _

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

/-- The 16 octets of 'chaddr': `sampleHw` padded with zeros. -/
def sampleChaddr : Std.Array U8 16#usize :=
  Array.make 16#usize (sampleHw ++ List.replicate 10 0#u8) (by simp [sampleHw])

/-- An empty span of the values arena. -/
def emptySpan : server.config.Span := { start := 0#usize, length := 0#usize }

def sampleConfig : ClientConfig :=
  { htype := 1#u8
    hlen := 6#u8
    chaddr := sampleChaddr
    client_id := ClientId.Absent
    prl := none
    vendor_class := none
    requested_ip := none
    requested_lease := none
    known_server := none
    maximum_size := 576#u16
    can_receive_unconfigured_unicast := true
    host := HostContext.STANDARD
    acceptable_servers := none
    required_offer_parameters := emptySpan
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

/-- Empty scratch arena of 512 bytes. -/
def sampleScratch : Slice U8 :=
  Slice.from (List.replicate 512 0#u8) (by rw [List.length_replicate]; scalar_tac)

/-- Arenas that are slices, read and written in place. -/
def sampleMemory :
    Memory Unit (Slice U8) (Slice Parameter) (Slice server.config.Span) (Slice U8) where
  coreconvertAsRefSelf_ValuesSliceU8Inst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_ValuesSliceU8Inst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_DefaultsSliceParameterInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_DefaultsSliceParameterInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_VendorsSliceSpanInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_VendorsSliceSpanInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_ScratchSliceU8Inst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_ScratchSliceU8Inst := ⟨fun s => ok (s, fun s' => s')⟩

/-- Slices read and written in place are lawful arenas. -/
theorem slice_lawful (T : Type) :
    Machines.Storage.SliceLawful (⟨fun s => ok s⟩ : core.convert.AsRef (Slice T) (Slice T))
      ⟨fun s => ok (s, fun s' => s')⟩ :=
  fun x => ⟨x, fun s' => s', rfl, ⟨rfl, fun _ _ => rfl⟩⟩

/-- An empty slice. -/
def emptySlice (T : Type) : Slice T := Slice.from [] (by simp)

/-- The arenas of `sampleClient`: no configuration octets, defaults or
vendor classes, and `sampleScratch`. -/
def sampleArenas : Arenas Unit (Slice U8) (Slice Parameter) (Slice server.config.Span) (Slice U8) :=
  { values := emptySlice U8
    defaults := emptySlice Parameter
    vendors := emptySlice server.config.Span
    scratch := sampleScratch }

/-- A clean client in the given phase. -/
def sampleClient (ph : Phase := Phase.Init) :
    Client (Slice U8) Unit (Slice U8) (Slice Parameter) (Slice server.config.Span) (Slice U8)
      4#usize 8#usize :=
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
    host_rows := Codes.NONE
    fallback_broadcast := false
    fallback_mask := none
    index := DhcpRfcCheck.emptyIndex
    arenas := sampleArenas }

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

/-- Field-by-field agreement of `sampleFacts` with `sampleAckMsg`. -/
structure SampleFactsMatch : Prop where
  server_id : sampleFacts.server_id.map (fun s => UInt32.ofNat s.val) = sampleAckMsg.serverId
  lease_time : sampleFacts.lease_time.map (fun d => match d with
    | Duration.Seconds n => Dhcp.Duration.seconds n.val
    | Duration.Infinity => Dhcp.Duration.infinity) = sampleAckMsg.durationOpt 51
  renewal : sampleFacts.renewal.map (fun d => match d with
    | Duration.Seconds n => Dhcp.Duration.seconds n.val
    | Duration.Infinity => Dhcp.Duration.infinity) = sampleAckMsg.durationOpt 58
  rebinding : sampleFacts.rebinding.map (fun d => match d with
    | Duration.Seconds n => Dhcp.Duration.seconds n.val
    | Duration.Infinity => Dhcp.Duration.infinity) = sampleAckMsg.durationOpt 59
  mask : sampleFacts.mask.map (fun m => UInt32.ofNat m.val) = sampleAckMsg.addrOpt 1

theorem sampleFacts_match : SampleFactsMatch := {
  server_id := by decide +kernel
  lease_time := by decide +kernel
  renewal := by decide +kernel
  rebinding := by decide +kernel
  mask := by decide +kernel
}

theorem sampleAck_d51 : sampleAckMsg.durationOpt 51 = some (.seconds 3600) := by decide +kernel
theorem sampleAck_d58 : sampleAckMsg.durationOpt 58 = none := by decide +kernel
theorem sampleAck_d59 : sampleAckMsg.durationOpt 59 = none := by decide +kernel

theorem sampleAck_leaseFrom :
    Dhcp.LeaseFrom 1000 sampleAckMsg sampleSpecLease := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, ⟨?_,
    Dhcp.leaseTimers_of_ordered sampleAck_d51 sampleAck_d58 sampleAck_d59 (fun h => by cases h)
      (by unfold Dhcp.LeaseTimesOk; decide), by decide +kernel⟩⟩
  rw [sampleAck_d51]; rfl

theorem sampleAck_leaseShould0 :
    Dhcp.LeaseTimesShould 0 1000 sampleAckMsg sampleSpecLease := by
  unfold Dhcp.LeaseTimesShould
  rw [sampleAck_d51, sampleAck_d58, sampleAck_d59]
  dsimp only
  intro _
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
    simp only [sampleScratch, Slice.from_val, List.length_replicate]
  omega

/-- The scratch arena of every `sampleClient` holds `nakWire`. -/
theorem nakWire_fits (ph : Phase) :
    ∀ sc, sampleMemory.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref
      (sampleClient ph).arenas.scratch = ok sc → nakWire.val.length ≤ sc.val.length := by
  intro sc h
  simp only [sampleMemory, sampleClient, sampleArenas, Result.ok.injEq] at h
  subst h
  exact nakWire_len

theorem nak_reading :
    (match Dhcp.decode nakSpecBytes with
     | .ok r =>
       r.deviations.isEmpty && (r.msg.op == .bootReply) &&
       (r.msg.msgType == some .nak) && (r.msg.xid == 0x12345678) &&
       (r.msg.htype == 1) && (r.msg.hwAddr == sampleHwBytes) &&
       (r.msg.opts 61).isNone
     | .error _ => false) = true := by
  decide +kernel

/-- Decoded properties of the concrete `nakSpecBytes` wire frame. -/
structure NakRead where
  decoded : Dhcp.Reading
  decode_ok : Dhcp.decode nakSpecBytes = .ok decoded
  deviations : decoded.deviations = []
  op : decoded.msg.op = .bootReply
  msg_type : decoded.msg.msgType = some .nak
  xid : decoded.msg.xid = 0x12345678
  htype : decoded.msg.htype = 1
  hw_addr : decoded.msg.hwAddr = sampleHwBytes
  client_id : decoded.msg.opts 61 = none

theorem nak_read : Nonempty NakRead := by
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
    exact ⟨{
      decoded := rd
      decode_ok := hd
      deviations := hdev'
      op := hop
      msg_type := hmt
      xid := beq_iff_eq.mp hxidb
      htype := beq_iff_eq.mp hhtb
      hw_addr := beq_iff_eq.mp hhwb
      client_id := hcid
    }⟩

theorem nak_decoded :
    ∃ m, dhcp.decode nakWire = ok (.Ok m) ∧
      m.kind = dhcp.MessageType.Nak ∧
      m.header.xid = 0x12345678#u32 := by
  obtain ⟨r, hr, hv⟩ := DhcpRfc.decode_rfc nakWire
  cases r with
  | Err e =>
    rw [nakWire_bytes] at hv
    obtain ⟨rn⟩ := nak_read
    rw [rn.decode_ok] at hv
    cases hv
  | Ok m =>
    rw [nakWire_bytes] at hv
    obtain ⟨rd, hd, -, ⟨hmt, -, -, ⟨-, -, hxid, -⟩⟩⟩ := hv
    obtain ⟨rn⟩ := nak_read
    rw [rn.decode_ok, Except.ok.injEq] at hd
    subst hd
    rw [rn.msg_type] at hmt
    have hkind : m.kind = dhcp.MessageType.Nak := by
      cases hk : m.kind with
      | Nak => rfl
      | Discover | Offer | Request | Decline | Ack | Release | Inform =>
        rw [hk] at hmt; cases hmt
    have hxid' : m.header.xid = 0x12345678#u32 := by
      apply UScalar.eq_of_val_eq
      rw [rn.xid] at hxid
      have hlt : m.header.xid.val < 2 ^ 32 := DhcpEngineValues.u32_lt m.header.xid
      have htn := congrArg UInt32.toNat hxid
      simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt] at htn
      exact htn.symm
    exact ⟨m, hr, hkind, hxid'⟩

end DhcpEngineCheck
