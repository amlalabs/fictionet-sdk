import FictionetEngineDhcp
import DhcpRfc
import DhcpBehavior
import DhcpEngine.Effect.Received.New

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineValues

/-! ## Conversion helpers -/

/-- A list of translated wire octets as the spec's `Dhcp.Bytes`. -/
abbrev specBytes (l : List U8) : Dhcp.Bytes :=
  l.map (fun x : U8 => (⟨x.bv⟩ : UInt8))

/-- A translated `Duration` as the spec's `Dhcp.Duration`. -/
def specDuration : fictionet_engine_dhcp.Duration → Dhcp.Duration
  | .Seconds n => .seconds n.val
  | .Infinity => .infinity

/-- The spec `Dhcp.Lease` corresponding to an assigned `yiaddr` and engine `Times`. -/
def leaseOf (yiaddr : U32) (t : Times) : Dhcp.Lease where
  addr := UInt32.ofNat yiaddr.val
  server := UInt32.ofNat (DhcpAddress.num t.server).val
  t1 := t.t1.map UScalar.val
  t2 := t.t2.map UScalar.val
  expiry := t.expires.map UScalar.val

/-- The engine's `Facts` match the corresponding decoded options of `ack`. -/
structure FactsMatch (facts : Facts) (ack : Dhcp.Message) : Prop where
  server_id : facts.server_id.map (fun s => UInt32.ofNat s.val) = ack.serverId
  lease_time : facts.lease_time.map specDuration = ack.durationOpt 51
  renewal : facts.renewal.map specDuration = ack.durationOpt 58
  rebinding : facts.rebinding.map specDuration = ack.durationOpt 59
  mask : facts.mask.map (fun m => UInt32.ofNat m.val) = ack.addrOpt 1

theorem usize_big32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by
  have := x.hmax
  simpa [UScalarTy.numBits] using this

theorem u64_lt (x : U64) : x.val < 2 ^ 64 := by
  have := x.hmax
  simpa [UScalarTy.numBits] using this

theorem cast_u32_u64 (x : U32) : (UScalar.cast .U64 x : U64).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := u32_lt x; simp [UScalarTy.numBits]; omega)

theorem u32_ofNat_toNat (a : U32) : (UInt32.ofNat a.val).toNat = a.val := by
  simp [UInt32.toNat_ofNat']

theorem u32_ofNat_toBitVec (a : U32) : (UInt32.ofNat a.val).toBitVec = a.bv := by
  apply BitVec.eq_of_toNat_eq
  exact u32_ofNat_toNat a

theorem u16_ofNat_toNat (a : U16) : (UInt16.ofNat a.val).toNat = a.val := by
  simp [UInt16.toNat_ofNat']

theorem uint8_beq_decide (x : U8) (k : UInt8) :
    ((⟨x.bv⟩ : UInt8) == k) = decide (x.val = k.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt8.ext_iff]
  rfl

theorem uint8_bne_decide (x : U8) (k : UInt8) :
    ((⟨x.bv⟩ : UInt8) != k) = decide (x.val ≠ k.toNat) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, UInt8.ext_iff]
  rfl

theorem u32_eq_iff (a b : U32) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem u64_eq_iff (a b : U64) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem usize_eq_iff (a b : Usize) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-! ## 1. Wire decoding (`Received.new`) -/

/-- `Received.new` accepts a payload if and only if `Dhcp.decode` succeeds with no
`opMismatch` deviation; when accepted, the decoded reading matches all fixed header
fields and the message type of `Dhcp.decode`. -/
theorem received_new_spec {B : Type _}
    (asRef : core.convert.AsRef B (Slice U8)) (payload : B) (sl : Slice U8)
    (href : asRef.as_ref payload = ok sl) :
    ∃ r, Received.new asRef payload = ok r ∧
      match r with
      | some recv =>
        recv.payload = payload ∧
        fictionet_proto_dhcp.dhcp.decode sl = ok (.Ok recv.reading) ∧
        ∃ rd, Dhcp.decode (specBytes sl.val) = .ok rd ∧
          Dhcp.Deviation.opMismatch ∉ rd.deviations ∧
          Dhcp.OverloadIs (specBytes sl.val) (match recv.reading.overload with
            | .None => none
            | .File => some Dhcp.Overload.file
            | .Sname => some Dhcp.Overload.sname
            | .Both => some Dhcp.Overload.both) ∧
          rd.msg.msgType = some (match recv.reading.kind with
            | .Discover => .discover | .Offer => .offer | .Request => .request
            | .Decline => .decline | .Ack => .ack | .Nak => .nak
            | .Release => .release | .Inform => .inform) ∧
          rd.msg.op = (if recv.reading.header.op = 1#u8 then .bootRequest else .bootReply) ∧
          rd.msg.htype = ⟨recv.reading.header.htype.bv⟩ ∧
          rd.msg.hlen = ⟨recv.reading.header.hlen.bv⟩ ∧
          rd.msg.hops = ⟨recv.reading.header.hops.bv⟩ ∧
          rd.msg.xid = UInt32.ofNat recv.reading.header.xid.val ∧
          rd.msg.secs = UInt16.ofNat recv.reading.header.secs.val ∧
          rd.msg.broadcast = decide (32768 ≤ recv.reading.header.flags.val) ∧
          rd.msg.reservedFlags = UInt16.ofNat (recv.reading.header.flags.val % 32768) ∧
          rd.msg.ciaddr = UInt32.ofNat recv.reading.header.ciaddr.val ∧
          rd.msg.yiaddr = UInt32.ofNat recv.reading.header.yiaddr.val ∧
          rd.msg.siaddr = UInt32.ofNat recv.reading.header.siaddr.val ∧
          rd.msg.giaddr = UInt32.ofNat recv.reading.header.giaddr.val
      | none =>
        (∃ e, Dhcp.decode (specBytes sl.val) = .error e) ∨
        (∃ rd, Dhcp.decode (specBytes sl.val) = .ok rd ∧
          Dhcp.Deviation.opMismatch ∈ rd.deviations) := by
  have hrun := DhcpEffect.received_new_effect asRef payload
  obtain ⟨r, hr, hdec⟩ := DhcpRfc.decode_rfc sl
  cases r with
  | Err e =>
    refine ⟨none, (hrun _).mpr (.undecoded href hr), Or.inl ⟨_, hdec⟩⟩
  | Ok m =>
    obtain ⟨rd, hrd, hov, ⟨hmt, hop, hht, ⟨hhl, hho, hxid, ⟨hsecs, hbc, hrf, ⟨hci, hyi, hsi, hgi⟩⟩⟩⟩⟩ := hdec
    obtain ⟨rd', ok?, hrd', ⟨hdir, hdirIff⟩⟩ := DhcpRfc.direction_rfc sl m hr
    rw [hrd, Except.ok.injEq] at hrd'
    subst hrd'
    cases ok? with
    | true =>
      refine ⟨_, (hrun _).mpr (.built href hr hdir), rfl, ⟨hr, rd, hrd, ⟨hdirIff.mp rfl,
        hov, hmt, ⟨hop, hht, hhl, ⟨hho, hxid, hsecs, ⟨hbc, hrf, hci, ⟨hyi, hsi, hgi⟩⟩⟩⟩⟩⟩⟩
    | false =>
      refine ⟨none, (hrun _).mpr (.wrong_way href hr hdir), Or.inr ⟨rd, hrd, ?_⟩⟩
      by_contra hnot
      exact Bool.false_ne_true (hdirIff.mpr hnot)

/-! ## 2. Configuration option codes (`values.configuration_code`) -/

/-- `values.configuration_code` identifies every RFC 2132 configuration parameter code
excluding the timer-control options 58 (T1) and 59 (T2), which the engine handles
separately via `Facts.renewal` and `Facts.rebinding`. -/
theorem configuration_code_spec (code : U8) :
    values.configuration_code code =
      ok (Dhcp.isConfigParam ⟨code.bv⟩ && ((⟨code.bv⟩ : UInt8) != 58) &&
        ((⟨code.bv⟩ : UInt8) != 59)) := by
  unfold values.configuration_code Dhcp.isConfigParam
  have htoNat : (⟨code.bv⟩ : UInt8).toNat = code.val := rfl
  have heq0 : (code = 0#u8) ↔ code.val = 0 := by rw [DhcpArea.u8_eq_iff]; rfl
  have heq255 : (code = 255#u8) ↔ code.val = 255 := by rw [DhcpArea.u8_eq_iff]; rfl
  have hlt50 : (code < 50#u8) ↔ code.val < 50 := by
    change code.val < (50#u8).val ↔ code.val < 50; rfl
  have hgt61 : (code > 61#u8) ↔ code.val > 61 := by
    change (61#u8).val < code.val ↔ code.val > 61; rfl
  rw [htoNat, uint8_bne_decide code 0, uint8_bne_decide code 255,
    uint8_bne_decide code 58, uint8_bne_decide code 59,
    uint8_beq_decide code 58, uint8_beq_decide code 59]
  by_cases h0 : code = 0#u8
  · simp [h0]
  · have hv0 : code.val ≠ 0 := fun h => h0 (heq0.mpr h)
    by_cases h255 : code = 255#u8
    · simp [h255]
    · have hv255 : code.val ≠ 255 := fun h => h255 (heq255.mpr h)
      by_cases h50 : code < 50#u8
      · have hv50 := hlt50.mp h50
        simp only [h0, h255, h50, ↓reduceIte, Result.ok.injEq]
        have h2 : code.val ≠ 58 := by omega
        have h3 : code.val ≠ 59 := by omega
        simp [hv0, hv255, h2, h3]
        omega
      · have hv50 : ¬ code.val < 50 := fun h => h50 (hlt50.mpr h)
        simp only [h0, h255, h50, ↓reduceIte, Result.ok.injEq]
        by_cases h61 : code > 61#u8
        · have hv61 := hgt61.mp h61
          have h2 : code.val ≠ 58 := by omega
          have h3 : code.val ≠ 59 := by omega
          simp [h61, hv0, hv255, h2, h3]
          omega
        · have hv61 : ¬ code.val > 61 := fun h => h61 (hgt61.mpr h)
          have h50le : 50 ≤ code.val := by omega
          have hle61 : code.val ≤ 61 := by omega
          by_cases h58 : code.val = 58
          · simp [h61, h58]
          · by_cases h59 : code.val = 59
            · simp [h61, h59]
            · simp [h61, h50le, hle61, h58, h59]

theorem configuration_code_eq_isConfigParam (code : U8)
    (h58 : code ≠ 58#u8) (h59 : code ≠ 59#u8) :
    values.configuration_code code = ok (Dhcp.isConfigParam ⟨code.bv⟩) := by
  rw [configuration_code_spec]
  have h1 : ((⟨code.bv⟩ : UInt8) != 58) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro heq
    apply h58
    rw [DhcpArea.u8_eq_iff]
    exact congrArg UInt8.toNat heq
  have h2 : ((⟨code.bv⟩ : UInt8) != 59) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro heq
    apply h59
    rw [DhcpArea.u8_eq_iff]
    exact congrArg UInt8.toNat heq
  simp [h1, h2]

theorem configuration_code_imp_isConfigParam (code : U8)
    (h : values.configuration_code code = ok true) :
    Dhcp.isConfigParam ⟨code.bv⟩ = true := by
  rw [configuration_code_spec, Result.ok.injEq] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1


end DhcpEngineValues
