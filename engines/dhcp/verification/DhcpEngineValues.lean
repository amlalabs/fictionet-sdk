import FictionetEngineDhcp
import DhcpRfc
import DhcpBehavior

/-! # Foundational engine value, address, codec, and lease-timing proofs

Relates the foundational pure helpers of `engines/dhcp` (`Received.new`,
`values.configuration_code`, `values.valid`, `host_address`, `unsubnetted_mask`,
`reserved_host`, `reserved_network`, `usable`, `duration_of`, `dur_le`, `lt_t`,
`reached`, `deadline`, `after`, `relative_timer`, `Client.times`, `Client.fuzz`)
to the RFC specification (`DhcpProtoSpec`, `DhcpBehavior`) and codec theorems
(`DhcpRfc`, `DhcpDecode`, `DhcpIndex`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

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
  server := UInt32.ofNat t.server.val
  t1 := t.t1.map UScalar.val
  t2 := t.t2.map UScalar.val
  expiry := t.expires.map UScalar.val

/-- The engine's `Facts` match the corresponding decoded options of `ack`. -/
def FactsMatch (facts : Facts) (ack : Dhcp.Message) : Prop :=
  facts.server_id.map (fun s => UInt32.ofNat s.val) = ack.serverId ∧
  facts.lease_time.map specDuration = ack.durationOpt 51 ∧
  facts.renewal.map specDuration = ack.durationOpt 58 ∧
  facts.rebinding.map specDuration = ack.durationOpt 59 ∧
  facts.mask.map (fun m => UInt32.ofNat m.val) = ack.addrOpt 1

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

private theorem uint8_beq_decide (x : U8) (k : UInt8) :
    ((⟨x.bv⟩ : UInt8) == k) = decide (x.val = k.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt8.ext_iff]
  rfl

private theorem uint8_bne_decide (x : U8) (k : UInt8) :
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
  unfold Received.new
  rw [href, bind_ok]
  obtain ⟨r, hr, hdec⟩ := DhcpRfc.decode_rfc sl
  rw [hr, bind_ok]
  cases r with
  | Err e =>
    refine ⟨none, rfl, Or.inl ⟨_, hdec⟩⟩
  | Ok m =>
    dsimp only
    obtain ⟨rd, hrd, hov, hmt, hop, hht, hhl, hho, hxid, hsecs, hbc, hrf, hci, hyi, hsi, hgi⟩ := hdec
    obtain ⟨rd', ok?, hrd', hdir, hdirIff⟩ := DhcpRfc.direction_rfc sl m hr
    rw [hrd, Except.ok.injEq] at hrd'
    subst hrd'
    rw [hdir, bind_ok]
    cases ok? with
    | true =>
      simp only [↓reduceIte]
      refine ⟨some { payload, reading := m }, rfl, rfl, rfl, rd, hrd, hdirIff.mp rfl,
        hov, hmt, hop, hht, hhl, hho, hxid, hsecs, hbc, hrf, hci, hyi, hsi, hgi⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, Or.inr ⟨rd, hrd, ?_⟩⟩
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

/-! ## 3. Option value validation (`values.valid` and helpers) -/

theorem values_be16_spec (value : Slice U8) (pos : Usize)
    (h : pos.val + 1 < value.val.length) :
    ∃ r, values.be16 value pos = ok r ∧ r.val = DhcpDecode.w16 value.val pos.val := by
  unfold values.be16
  rw [DhcpArea.idx value pos (by omega), bind_ok]
  simp only [lift, bind_ok]
  have h0 := DhcpArea.u8_lt value.val[pos.val]
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (U16.mul_spec (x := UScalar.cast .U16 value.val[pos.val]) (y := 256#u16)
      (by rw [DhcpDecode.cast16]; scalar_tac))
  have hi2v' : i2.val = value.val[pos.val].val * 256 := by
    rw [hi2v, DhcpDecode.cast16]; rfl
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have hi3v' : i3.val = pos.val + 1 := by simpa using hi3v
  rw [hi3, bind_ok]
  have hi3l : i3.val < value.val.length := by omega
  rw [DhcpArea.idx value i3 hi3l, bind_ok]
  have h1 := DhcpArea.u8_lt value.val[i3.val]
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (U16.add_spec (x := i2) (y := UScalar.cast .U16 value.val[i3.val])
      (by rw [DhcpDecode.cast16, hi2v']; scalar_tac))
  refine ⟨r, hr, ?_⟩
  rw [hrv, DhcpDecode.cast16, hi2v', ← DhcpDecode.getD_eq _ _ hi3l, hi3v',
    DhcpDecode.w16, DhcpDecode.getD_eq value.val pos.val (by omega)]

theorem values_be32_spec (value : Slice U8) (pos : Usize)
    (h : pos.val + 3 < value.val.length) :
    ∃ r, values.be32 value pos = ok r ∧ r.val = DhcpDecode.w32 value.val pos.val := by
  unfold values.be32
  obtain ⟨a, ha, hav⟩ := values_be16_spec value pos (by omega)
  rw [ha, bind_ok]
  simp only [lift, bind_ok]
  have ha16 := DhcpDecode.w16_lt value.val pos.val
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (U32.mul_spec (x := UScalar.cast .U32 a) (y := 65536#u32)
      (by rw [DhcpDecode.cast32, hav]; scalar_tac))
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
  rw [hi3, bind_ok]
  obtain ⟨c, hc, hcv⟩ := values_be16_spec value i3 (by simp at hi3v; omega)
  rw [hc, bind_ok]
  have hc16 := DhcpDecode.w16_lt value.val i3.val
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (U32.add_spec (x := i2) (y := UScalar.cast .U32 c)
      (by rw [DhcpDecode.cast32, hcv]; rw [DhcpDecode.cast32, hav] at hi2v; scalar_tac))
  refine ⟨r, hr, ?_⟩
  rw [DhcpDecode.cast32] at hi2v hrv
  simp at hi3v
  rw [hrv, hi2v, hav, hcv, DhcpDecode.w32, hi3v]
  simp

theorem values_host_char_spec (x : U8) :
    values.host_char x =
      ok (Dhcp.isLetter ⟨x.bv⟩ || Dhcp.isDigit ⟨x.bv⟩ ||
        ((⟨x.bv⟩ : UInt8) == 45) || ((⟨x.bv⟩ : UInt8) == 46)) := by
  unfold values.host_char Dhcp.isLetter Dhcp.isDigit
  have htoNat : (⟨x.bv⟩ : UInt8).toNat = x.val := rfl
  rw [htoNat, uint8_beq_decide x 45, uint8_beq_decide x 46]
  have h45 : (x = 45#u8) ↔ x.val = 45 := by rw [DhcpArea.u8_eq_iff]; rfl
  have h46 : (x = 46#u8) ↔ x.val = 46 := by rw [DhcpArea.u8_eq_iff]; rfl
  have hlt48 : (x < 48#u8) ↔ x.val < 48 := by change x.val < (48#u8).val ↔ _; rfl
  have hle57 : (x <= 57#u8) ↔ x.val ≤ 57 := by change x.val ≤ (57#u8).val ↔ _; rfl
  have hlt65 : (x < 65#u8) ↔ x.val < 65 := by change x.val < (65#u8).val ↔ _; rfl
  have hle90 : (x <= 90#u8) ↔ x.val ≤ 90 := by change x.val ≤ (90#u8).val ↔ _; rfl
  have hlt97 : (x < 97#u8) ↔ x.val < 97 := by change x.val < (97#u8).val ↔ _; rfl
  have hle122 : (x <= 122#u8) ↔ x.val ≤ 122 := by change x.val ≤ (122#u8).val ↔ _; rfl
  by_cases c45 : x = 45#u8
  · simp [c45]
  by_cases c46 : x = 46#u8
  · simp [c46]
  by_cases c48 : x < 48#u8
  · have := hlt48.mp c48; have n45 : x.val ≠ 45 := fun h => c45 (h45.mpr h)
    have n46 : x.val ≠ 46 := fun h => c46 (h46.mpr h)
    simp only [c45, c46, c48, ↓reduceIte, Result.ok.injEq]
    have h1 : ¬ (65 ≤ x.val) := by omega
    have h2 : ¬ (97 ≤ x.val) := by omega
    have h3 : ¬ (48 ≤ x.val) := by omega
    simp [h1, h2, h3, n45, n46]
  have ge48 : 48 ≤ x.val := by have := mt hlt48.mpr c48; omega
  by_cases c57 : x <= 57#u8
  · have := hle57.mp c57; simp [c45, c46, c48, c57, ge48, this]
  have gt57 : 57 < x.val := by have := mt hle57.mpr c57; omega
  by_cases c65 : x < 65#u8
  · have := hlt65.mp c65
    simp only [c45, c46, c48, c57, c65, ↓reduceIte, Result.ok.injEq]
    have h1 : ¬ (65 ≤ x.val) := by omega
    have h2 : ¬ (97 ≤ x.val) := by omega
    have h3 : ¬ (x.val ≤ 57) := by omega
    have h4 : x.val ≠ 45 := by omega
    have h5 : x.val ≠ 46 := by omega
    simp [h1, h2, h3, h4, h5]
  have ge65 : 65 ≤ x.val := by have := mt hlt65.mpr c65; omega
  by_cases c90 : x <= 90#u8
  · have := hle90.mp c90; simp [c45, c46, c48, c57, c65, c90, ge65, this]
  have gt90 : 90 < x.val := by have := mt hle90.mpr c90; omega
  by_cases c97 : x < 97#u8
  · have := hlt97.mp c97
    simp only [c45, c46, c48, c57, c65, c90, c97, ↓reduceIte, Result.ok.injEq]
    have h1 : ¬ (x.val ≤ 90) := by omega
    have h2 : ¬ (97 ≤ x.val) := by omega
    have h3 : ¬ (x.val ≤ 57) := by omega
    have h4 : x.val ≠ 45 := by omega
    have h5 : x.val ≠ 46 := by omega
    simp [h1, h2, h3, h4, h5]
  have ge97 : 97 ≤ x.val := by have := mt hlt97.mpr c97; omega
  simp only [c45, c46, c48, c57, c65, c90, c97, ↓reduceIte, Result.ok.injEq]
  have h1 : ¬ (x.val ≤ 90) := by omega
  have h3 : ¬ (x.val ≤ 57) := by omega
  have h4 : x.val ≠ 45 := by omega
  have h5 : x.val ≠ 46 := by omega
  by_cases c122 : x <= 122#u8
  · have := hle122.mp c122; simp [c122, ge97, this]
  · have gt122 : ¬ x.val ≤ 122 := fun h => c122 (hle122.mpr h)
    simp [c122, h1, gt122, h3, h4, h5]

private theorem drop_take_cons {α : Type _} (l : List α) (i n : Nat)
    (hi : i < n) (hn : n ≤ l.length) :
    (l.take n).drop i = l[i]'(by omega) :: (l.take n).drop (i + 1) := by
  have hlen : i < (l.take n).length := by rw [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hlen]
  congr 1
  exact List.getElem_take

private theorem values_host_chars_loop_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    ∀ k (ok1 : Bool) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      values.host_chars_loop value n ok1 i =
        ok (ok1 && Dhcp.hostNameCharsOk (specBytes ((value.val.take n.val).drop i.val))) := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hk hi
    have heq : i.val = n.val := by omega
    rw [values.host_chars_loop]
    have hnot : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : (value.val.take n.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_take]; omega
    simp [hdrop, Dhcp.hostNameCharsOk]
  | succ k ih =>
    intro ok1 i hk hi
    have hlt : i.val < n.val := by omega
    have hlt_u : i < n := hlt
    rw [values.host_chars_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i (by omega), bind_ok]
    rw [values_host_char_spec, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok]
    rw [ih _ i2 (by omega) (by omega)]
    rw [drop_take_cons value.val i.val n.val hlt hn]
    simp [Dhcp.hostNameCharsOk, hi2v', Bool.and_assoc]

theorem values_host_chars_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    values.host_chars value n =
      ok (Dhcp.hostNameCharsOk (specBytes (value.val.take n.val))) := by
  unfold values.host_chars
  have h := values_host_chars_loop_spec value n hn n.val true 0#usize (by simp) (by simp)
  simpa using h

private theorem values_ascii_loop_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    ∀ k (ok1 : Bool) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      values.ascii_loop value n ok1 i =
        ok (ok1 && (specBytes ((value.val.take n.val).drop i.val)).all
          (fun x => x != 0 && x.toNat < 128)) := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hk hi
    rw [values.ascii_loop]
    have hnot : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : (value.val.take n.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_take]; omega
    simp [hdrop]
  | succ k ih =>
    intro ok1 i hk hi
    have hlt : i.val < n.val := by omega
    have hlt_u : i < n := hlt
    rw [values.ascii_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i (by omega), bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok]
    rw [ih _ i2 (by omega) (by omega)]
    rw [drop_take_cons value.val i.val n.val hlt hn]
    have hgt0 : decide (value.val[i.val] > 0#u8) = ((⟨value.val[i.val].bv⟩ : UInt8) != 0) := by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, bne_iff_ne]
      change (0 < value.val[i.val].val) ↔ (⟨value.val[i.val].bv⟩ : UInt8) ≠ 0
      constructor
      · intro h0 heq
        have hval : (⟨value.val[i.val].bv⟩ : UInt8).toNat = 0 := by rw [heq]; rfl
        change value.val[i.val].val = 0 at hval
        omega
      · intro hne
        by_contra hle
        have hv0 : value.val[i.val].val = 0 := by omega
        apply hne
        apply UInt8.toNat.inj
        exact hv0
    simp only [hi2v', specBytes, List.map_cons, List.all_cons, Bool.and_assoc, hgt0]
    rfl

theorem values_ascii_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    values.ascii value n =
      ok ((specBytes (value.val.take n.val)).all (fun x => x != 0 && x.toNat < 128)) := by
  unfold values.ascii
  have h := values_ascii_loop_spec value n hn n.val true 0#usize (by simp) (by simp)
  simpa using h

private theorem stripTrailingNul_append_zero (s : Dhcp.Bytes) :
    Dhcp.stripTrailingNul (s ++ [0]) = Dhcp.stripTrailingNul s := by
  simp [Dhcp.stripTrailingNul]

private theorem stripTrailingNul_append_nonzero (s : Dhcp.Bytes) (x : UInt8) (hx : x ≠ 0) :
    Dhcp.stripTrailingNul (s ++ [x]) = s ++ [x] := by
  have hne : (x == 0) = false := beq_false_of_ne hx
  simp [Dhcp.stripTrailingNul, hne]

private theorem take_succ_eq_append {α : Type _} (l : List α) (i : Nat) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ_eq_append_getElem hi]

private theorem values_stripped_loop_spec (value : Slice U8) :
    ∀ k (n i : Usize), value.val.length - i.val = k → i.val ≤ value.val.length →
      n.val ≤ i.val →
      specBytes (value.val.take n.val) = Dhcp.stripTrailingNul (specBytes (value.val.take i.val)) →
      ∃ res, values.stripped_loop value n i = ok res ∧
        res.val ≤ value.val.length ∧
        specBytes (value.val.take res.val) = Dhcp.stripTrailingNul (specBytes value.val) := by
  intro k
  induction k with
  | zero =>
    intro n i hk hi hni hinv
    have heq : i.val = value.val.length := by omega
    rw [values.stripped_loop]
    have hnot : ¬ (i < Slice.len value) := by
      change ¬ (i.val < value.val.length); omega
    simp only [hnot, ↓reduceIte]
    refine ⟨n, rfl, by omega, ?_⟩
    rw [hinv, heq, List.take_length]
  | succ k ih =>
    intro n i hk hi hni hinv
    have hlt : i.val < value.val.length := by omega
    have hlt_u : i < Slice.len value := hlt
    rw [values.stripped_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i hlt, bind_ok]
    obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    have htake : specBytes (value.val.take i3.val) =
        specBytes (value.val.take i.val) ++ [(⟨(value.val[i.val]'hlt).bv⟩ : UInt8)] := by
      unfold specBytes
      rw [hi3v', take_succ_eq_append value.val i.val hlt, List.map_append, List.map_singleton]
    cases hnz : ((value.val[i.val]'hlt) != 0#u8) with
    | true =>
      simp only [↓reduceIte, hi3, bind_ok]
      have hne0 : (⟨(value.val[i.val]'hlt).bv⟩ : UInt8) ≠ 0 := by
        intro h
        have hval : (value.val[i.val]'hlt).val = 0 := congrArg UInt8.toNat h
        have heq0 : (value.val[i.val]'hlt) = 0#u8 := (DhcpArea.u8_eq_iff _ _).mpr hval
        simp [heq0] at hnz
      apply ih i3 i3 (by omega) (by omega) (by omega)
      rw [htake, stripTrailingNul_append_nonzero _ _ hne0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi3]
      have h0 : (⟨(value.val[i.val]'hlt).bv⟩ : UInt8) = 0 := by
        have heq0 : (value.val[i.val]'hlt) = 0#u8 := by simpa using hnz
        exact UInt8.ext (by rw [heq0]; rfl)
      apply ih n i3 (by omega) (by omega) (by omega)
      rw [htake, h0, stripTrailingNul_append_zero, hinv]

theorem values_stripped_spec (value : Slice U8) :
    ∃ n, values.stripped value = ok n ∧
      n.val ≤ value.val.length ∧
      specBytes (value.val.take n.val) = Dhcp.stripTrailingNul (specBytes value.val) := by
  unfold values.stripped
  exact values_stripped_loop_spec value value.val.length 0#usize 0#usize
    (by simp) (by simp) (by simp) (by simp [Dhcp.stripTrailingNul])

private theorem values_netbios_loop_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    ∀ k (label : Usize) (ok1 : Bool) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      label.val ≤ i.val →
      ∃ lbl ok2, values.netbios_loop value n label ok1 i = ok (lbl, ok2) ∧
        (lbl.val, ok2) = (specBytes ((value.val.take n.val).drop i.val)).foldl
          (fun (st : Nat × Bool) c =>
            if c == 46 then (0, st.2 && 0 < st.1 && st.1 ≤ 63) else (st.1 + 1, st.2))
          (label.val, ok1) := by
  intro k
  induction k with
  | zero =>
    intro label ok1 i hk hi hlbl
    rw [values.netbios_loop]
    have hnot : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : (value.val.take n.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_take]; omega
    exact ⟨label, ok1, rfl, by simp [hdrop]⟩
  | succ k ih =>
    intro label ok1 i hk hi hlbl
    have hlt : i.val < n.val := by omega
    have hlt_u : i < n := hlt
    rw [values.netbios_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i (by omega), bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [drop_take_cons value.val i.val n.val hlt hn]
    dsimp only [specBytes]
    rw [List.map_cons, List.foldl_cons]
    have h46 : (value.val[i.val] = 46#u8) ↔ ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = true := by
      simp only [beq_iff_eq, UInt8.ext_iff, DhcpArea.u8_eq_iff]; rfl
    by_cases hdot : value.val[i.val] = 46#u8
    · simp only [hdot, ↓reduceIte, bind_ok, hi2]
      have hgt0 : decide (label > 0#usize) = decide (0 < label.val) := by
        change decide ((0#usize).val < label.val) = _; rfl
      have hle63 : decide (label <= 63#usize) = decide (label.val ≤ 63) := by
        change decide (label.val ≤ (63#usize).val) = _; rfl
      obtain ⟨lbl, ok2, hres, hfold⟩ :=
        ih 0#usize (ok1 && (decide (label > 0#usize) && decide (label <= 63#usize))) i2
          (by omega) (by omega) (by simp)
      refine ⟨lbl, ok2, hres, ?_⟩
      simpa [hi2v', hgt0, hle63, Bool.and_assoc] using hfold
    · have hdot' : ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = false := by
        cases h : ((⟨value.val[i.val].bv⟩ : UInt8) == 46)
        · rfl
        · exact absurd (h46.mpr h) hdot
      simp only [hdot, hdot', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨label2, hlbl2, hlbl2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := label) (y := 1#usize) (by scalar_tac))
      have hlbl2v' : label2.val = label.val + 1 := by simpa using hlbl2v
      simp only [hlbl2, bind_ok, hi2]
      obtain ⟨lbl, ok2, hres, hfold⟩ :=
        ih label2 ok1 i2 (by omega) (by omega) (by omega)
      refine ⟨lbl, ok2, hres, ?_⟩
      simpa [hi2v', hlbl2v'] using hfold

theorem values_netbios_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) (hroom : n.val + 35 ≤ Usize.max) :
    values.netbios value n =
      ok (Dhcp.netbiosScopeOk (specBytes (value.val.take n.val))) := by
  unfold values.netbios Dhcp.netbiosScopeOk
  rw [values_host_chars_spec value n hn, bind_ok]
  cases hhc : Dhcp.hostNameCharsOk (specBytes (value.val.take n.val)) with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    obtain ⟨lbl, ok1, hloop, hfold⟩ :=
      values_netbios_loop_spec value n hn n.val 0#usize true 0#usize (by simp) (by simp) (by simp)
    rw [hloop, bind_ok]
    change (if ok1 = true then
        if lbl > 63#usize then ok false
        else if n = 0#usize then ok true
        else do
          let i ← n - 1#usize
          let i1 ← Slice.index_usize value i
          let dot ← if i1 = 46#u8 then ok 1#usize else ok 0#usize
          let i2 ← n + 35#usize
          let i3 ← i2 - dot
          ok (decide (i3 <= 255#usize))
      else ok false) = _
    have h0val : (0#usize).val = 0 := rfl
    rw [h0val, List.drop_zero] at hfold
    have hfold1 : lbl.val =
        ((specBytes (value.val.take n.val)).foldl
          (fun (st : Nat × Bool) c =>
            if c == 46 then (0, st.2 && 0 < st.1 && st.1 ≤ 63) else (st.1 + 1, st.2))
          (0, true)).1 := congrArg Prod.fst hfold
    have hfold2 : ok1 =
        ((specBytes (value.val.take n.val)).foldl
          (fun (st : Nat × Bool) c =>
            if c == 46 then (0, st.2 && 0 < st.1 && st.1 ≤ 63) else (st.1 + 1, st.2))
          (0, true)).2 := congrArg Prod.snd hfold
    rw [← hfold1, ← hfold2]
    cases ok1 with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      have hgt63 : (lbl > 63#usize) ↔ 63 < lbl.val := by
        change (63#usize).val < lbl.val ↔ _; rfl
      by_cases h63 : lbl > 63#usize
      · have hv := hgt63.mp h63
        have hnot : ¬ (lbl.val ≤ 63) := by omega
        simp [h63, hnot]
      · have hle63 : lbl.val ≤ 63 := by have := mt hgt63.mpr h63; omega
        simp only [h63, hle63, ↓reduceIte, decide_true, Bool.true_and]
        have hlen : (specBytes (value.val.take n.val)).length = n.val := by
          simp [List.length_take, Nat.min_eq_left hn]
        by_cases hn0 : n = 0#usize
        · simp [hn0]
        · have hnpos : 0 < n.val := by
            have : n.val ≠ 0 := fun h => hn0 ((usize_eq_iff _ _).mpr h)
            omega
          simp only [hn0, ↓reduceIte]
          have hne_empty : (specBytes (value.val.take n.val)).isEmpty = false := by
            cases h : specBytes (value.val.take n.val) with
            | nil => rw [h] at hlen; simp at hlen; omega
            | cons _ _ => rfl
          rw [hne_empty, Bool.false_or]
          obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
            (Usize.sub_spec (x := n) (y := 1#usize) (by change 1 ≤ n.val; omega))
          have hiv' : i.val = n.val - 1 := by
            have h1 := hiv.1
            change i.val = n.val - 1 at h1
            exact h1
          rw [hi, bind_ok, DhcpArea.idx value i (by omega), bind_ok]
          have hlast : (specBytes (value.val.take n.val)).getLast? =
              some (⟨value.val[i.val].bv⟩ : UInt8) := by
            rw [List.getLast?_eq_getElem?]
            rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]
            simp [List.getElem_map, List.getElem_take, hiv', Nat.min_eq_left hn]
          rw [hlast]
          obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
            (Usize.add_spec (x := n) (y := 35#usize) (by change n.val + 35 ≤ Usize.max; omega))
          have hi2v' : i2.val = n.val + 35 := by
            change i2.val = n.val + 35 at hi2v
            exact hi2v
          have h46 : (value.val[i.val] = 46#u8) ↔
              ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = true := by
            simp only [beq_iff_eq, UInt8.ext_iff, DhcpArea.u8_eq_iff]; rfl
          have hopt_beq : (some (⟨value.val[i.val].bv⟩ : UInt8) == some 46) =
              ((⟨value.val[i.val].bv⟩ : UInt8) == 46) := rfl
          rw [hopt_beq]
          by_cases hdot : value.val[i.val] = 46#u8
          · have hdot' : ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = true := h46.mp hdot
            rw [hdot']
            simp only [hdot, ↓reduceIte, bind_ok, hi2]
            obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
              (Usize.sub_spec (x := i2) (y := 1#usize) (by change 1 ≤ i2.val; omega))
            have hi3v' : i3.val = n.val + 35 - 1 := by
              have h1 := hi3v.1
              change i3.val = i2.val - 1 at h1
              omega
            rw [hi3, bind_ok, Result.ok.injEq, hlen]
            change decide (i3.val ≤ (255#usize).val) = decide (n.val + 35 - 1 ≤ 255)
            rw [hi3v']; rfl
          · have hdot' : ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = false := by
              cases h : ((⟨value.val[i.val].bv⟩ : UInt8) == 46)
              · rfl
              · exact absurd (h46.mpr h) hdot
            rw [hdot']
            simp only [hdot, Bool.false_eq_true, ↓reduceIte, bind_ok, hi2]
            obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
              (Usize.sub_spec (x := i2) (y := 0#usize) (by change 0 ≤ i2.val; omega))
            have hi3v' : i3.val = n.val + 35 := by
              have h1 := hi3v.1
              change i3.val = i2.val - 0 at h1
              omega
            rw [hi3, bind_ok, Result.ok.injEq, hlen]
            change decide (i3.val ≤ (255#usize).val) = decide (n.val + 35 - 0 ≤ 255)
            rw [hi3v']; rfl

private theorem be16_eq_w16 (value : Slice U8) (pos : Nat) (h : pos + 1 < value.val.length) :
    Dhcp.be16 (⟨value.val[pos].bv⟩ : UInt8) (⟨value.val[pos + 1].bv⟩ : UInt8) =
      UInt16.ofNat (DhcpDecode.w16 value.val pos) := by
  have hb := DhcpDecode.be16_wire value pos h
  rw [DhcpDecode.byteAt_wire value pos (by omega),
    DhcpDecode.byteAt_wire value (pos + 1) h] at hb
  exact hb

private theorem be32_eq_w32 (value : Slice U8) (pos : Nat) (h : pos + 3 < value.val.length) :
    Dhcp.be32 (⟨value.val[pos].bv⟩ : UInt8) (⟨value.val[pos + 1].bv⟩ : UInt8)
      (⟨value.val[pos + 2].bv⟩ : UInt8) (⟨value.val[pos + 3].bv⟩ : UInt8) =
      UInt32.ofNat (DhcpDecode.w32 value.val pos) := by
  have hw := DhcpDecode.word32_wire value pos h
  unfold Dhcp.word32 at hw
  rw [DhcpDecode.byteAt_wire value pos (by omega),
    DhcpDecode.byteAt_wire value (pos + 1) (by omega),
    DhcpDecode.byteAt_wire value (pos + 2) (by omega),
    DhcpDecode.byteAt_wire value (pos + 3) h] at hw
  exact hw

private theorem u16sOf_drop_step (value : Slice U8) (pos : Nat)
    (h : pos + 1 < value.val.length) :
    Dhcp.u16sOf (specBytes (value.val.drop pos)) =
      UInt16.ofNat (DhcpDecode.w16 value.val pos) ::
        Dhcp.u16sOf (specBytes (value.val.drop (pos + 2))) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  simp only [List.map_cons, Dhcp.u16sOf]
  rw [be16_eq_w16 value pos h]

private theorem addrsOf_drop_step4 (value : Slice U8) (pos : Nat)
    (h : pos + 3 < value.val.length) :
    Dhcp.addrsOf (specBytes (value.val.drop pos)) =
      UInt32.ofNat (DhcpDecode.w32 value.val pos) ::
        Dhcp.addrsOf (specBytes (value.val.drop (pos + 4))) := by
  rw [List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons h]
  simp only [List.map_cons, Dhcp.addrsOf]
  rw [be32_eq_w32 value pos h]

private theorem pairsOf_addrsOf_drop_step8 (value : Slice U8) (pos : Nat)
    (h : pos + 7 < value.val.length) :
    Dhcp.pairsOf (Dhcp.addrsOf (specBytes (value.val.drop pos))) =
      (UInt32.ofNat (DhcpDecode.w32 value.val pos),
       UInt32.ofNat (DhcpDecode.w32 value.val (pos + 4))) ::
        Dhcp.pairsOf (Dhcp.addrsOf (specBytes (value.val.drop (pos + 8)))) := by
  rw [addrsOf_drop_step4 value pos (by omega),
    addrsOf_drop_step4 value (pos + 4) (by omega)]
  rfl

private theorem values_routes_loop_spec (value : Slice U8)
    (hroom : value.val.length + 8 ≤ Usize.max) :
    ∀ k (ok1 : Bool) (pos : Usize), (value.val.length - pos.val) / 8 = k →
      pos.val ≤ value.val.length →
      values.routes_loop value ok1 pos =
        ok (ok1 && (Dhcp.pairsOf (Dhcp.addrsOf (specBytes (value.val.drop pos.val)))).all
          (fun p => p.1 != 0)) := by
  intro k
  induction k with
  | zero =>
    intro ok1 pos hk hpos
    have hlt8 : value.val.length - pos.val < 8 := by omega
    rw [values.routes_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 8#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 8 := by simpa using hiv
    rw [hi, bind_ok]
    have hnot : ¬ (i <= Slice.len value) := by
      change ¬ (i.val ≤ value.val.length); omega
    simp only [hnot, ↓reduceIte]
    have hrem : (specBytes (value.val.drop pos.val)).length < 8 := by
      simp [List.length_drop]; omega
    have hnil : Dhcp.pairsOf (Dhcp.addrsOf (specBytes (value.val.drop pos.val))) = [] := by
      generalize specBytes (value.val.drop pos.val) = l at hrem ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, t⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals (simp [Dhcp.addrsOf, Dhcp.pairsOf] at hrem ⊢; try omega)
    rw [hnil]
    simp
  | succ k ih =>
    intro ok1 pos hk hpos
    have hge8 : pos.val + 8 ≤ value.val.length := by omega
    rw [values.routes_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 8#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 8 := by simpa using hiv
    rw [hi, bind_ok]
    have hle : i <= Slice.len value := by
      change i.val ≤ value.val.length; omega
    simp only [hle, ↓reduceIte]
    obtain ⟨w, hw, hwv⟩ := values_be32_spec value pos (by omega)
    rw [hw, bind_ok]
    rw [ih _ i (by omega) (by omega)]
    rw [pairsOf_addrsOf_drop_step8 value pos.val (by omega)]
    have hne : (w != 0#u32) = (UInt32.ofNat (DhcpDecode.w32 value.val pos.val) != 0) := by
      rw [← hwv, Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
      rfl
    simp [hiv', hne, Bool.and_assoc]

theorem values_routes_spec (value : Slice U8)
    (hroom : value.val.length + 8 ≤ Usize.max) :
    values.routes value =
      ok ((Dhcp.pairsOf (Dhcp.addrsOf (specBytes value.val))).all (fun p => p.1 != 0)) := by
  unfold values.routes
  have h := values_routes_loop_spec value hroom (value.val.length / 8) true 0#usize
    (by simp) (by simp)
  simpa using h

/-- All elements of `l` are at least `68`, nondecreasing, and the first (if any) is at least `prev`. -/
private def plateauTail (prev : Nat) : List UInt16 → Bool
  | [] => true
  | x :: rest => decide (68 ≤ x.toNat) && decide (prev ≤ x.toNat) && plateauTail x.toNat rest

private theorem plateauTail_zero (l : List UInt16) :
    plateauTail 0 l = (l.all (fun x => 68 ≤ x.toNat) && Dhcp.sortedNondecreasing l) := by
  cases l with
  | nil => rfl
  | cons x rest =>
    suffices h : ∀ (a : UInt16) (xs : List UInt16),
        plateauTail a.toNat xs =
          (xs.all (fun y => 68 ≤ y.toNat) && Dhcp.sortedNondecreasing (a :: xs)) by
      simp [plateauTail, h, Bool.and_assoc]
    intro a xs
    induction xs generalizing a with
    | nil => simp [plateauTail, Dhcp.sortedNondecreasing]
    | cons y ys ih =>
      simp only [plateauTail, List.all_cons, Dhcp.sortedNondecreasing, ih y]
      cases decide (68 ≤ y.toNat) <;> cases decide (a.toNat ≤ y.toNat) <;> simp

private theorem values_plateau_loop_spec (value : Slice U8)
    (hroom : value.val.length + 2 ≤ Usize.max) :
    ∀ k (ok1 : Bool) (prev : U16) (pos : Usize), (value.val.length - pos.val) / 2 = k →
      pos.val ≤ value.val.length →
      values.plateau_loop value ok1 prev pos =
        ok (ok1 && plateauTail prev.val (Dhcp.u16sOf (specBytes (value.val.drop pos.val)))) := by
  intro k
  induction k with
  | zero =>
    intro ok1 prev pos hk hpos
    have hlt2 : value.val.length - pos.val < 2 := by omega
    rw [values.plateau_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 2 := by simpa using hiv
    rw [hi, bind_ok]
    have hnot : ¬ (i <= Slice.len value) := by
      change ¬ (i.val ≤ value.val.length); omega
    simp only [hnot, ↓reduceIte]
    have hrem : (specBytes (value.val.drop pos.val)).length < 2 := by
      simp [List.length_drop]; omega
    have hnil : Dhcp.u16sOf (specBytes (value.val.drop pos.val)) = [] := by
      generalize specBytes (value.val.drop pos.val) = l at hrem ⊢
      rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [Dhcp.u16sOf] at hrem ⊢
    rw [hnil]
    simp [plateauTail]
  | succ k ih =>
    intro ok1 prev pos hk hpos
    have hge2 : pos.val + 2 ≤ value.val.length := by omega
    rw [values.plateau_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 2 := by simpa using hiv
    rw [hi, bind_ok]
    have hle : i <= Slice.len value := by
      change i.val ≤ value.val.length; omega
    simp only [hle, ↓reduceIte]
    obtain ⟨sz, hsz, hszv⟩ := values_be16_spec value pos (by omega)
    rw [hsz, bind_ok]
    rw [ih _ sz i (by omega) (by omega)]
    rw [u16sOf_drop_step value pos.val (by omega)]
    have hszNat : (UInt16.ofNat (DhcpDecode.w16 value.val pos.val)).toNat = sz.val := by
      rw [← hszv]; exact u16_ofNat_toNat sz
    simp [plateauTail, hiv', hszNat, Bool.and_assoc]

theorem values_plateau_spec (value : Slice U8)
    (hroom : value.val.length + 2 ≤ Usize.max) :
    values.plateau value =
      ok ((Dhcp.u16sOf (specBytes value.val)).all (fun x => 68 ≤ x.toNat) &&
        Dhcp.sortedNondecreasing (Dhcp.u16sOf (specBytes value.val))) := by
  unfold values.plateau
  have h := values_plateau_loop_spec value hroom (value.val.length / 2) true 0#u16 0#usize
    (by simp) (by simp)
  simpa [plateauTail_zero] using h

/-- Pure mirror of `values.kind` used to prove agreement with `Dhcp.kindOf` in one step. -/
private def kindExpected (c : Nat) : values.Kind :=
  match c with
  | 1 => .SubnetMask
  | 2 => .Word
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => .Addrs 4#usize
  | 12 => .HostName
  | 13 => .U16Min 0#u16
  | 14 => .Text true
  | 15 => .Text false
  | 16 => .Addr
  | 17 => .Text true
  | 18 => .Text false
  | 19 | 20 => .Flag
  | 21 => .Pairs
  | 22 => .U16Min 576#u16
  | 23 => .U8Min 1#u8
  | 24 => .Word
  | 25 => .Plateau
  | 26 => .U16Min 68#u16
  | 27 => .Flag
  | 28 => .Addr
  | 29 | 30 | 31 => .Flag
  | 32 => .Addr
  | 33 => .Routes
  | 34 => .Flag
  | 35 => .Word
  | 36 => .Flag
  | 37 => .U8Min 1#u8
  | 38 => .Word
  | 39 => .Flag
  | 40 => .Text true
  | 41 | 42 => .Addrs 4#usize
  | 43 => .Opaque 1#usize
  | 44 | 45 => .Addrs 4#usize
  | 46 => .NodeType
  | 47 => .Netbios
  | 48 | 49 => .Addrs 4#usize
  | 64 => .Text true
  | 65 => .Addrs 4#usize
  | 66 | 67 => .Text false
  | 68 => .Addrs 0#usize
  | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 => .Addrs 4#usize
  | n => if 128 ≤ n ∧ n ≤ 254 then .Opaque 0#usize else .Undefined

private theorem values_kind_eq (code : U8) :
    values.kind code = ok (kindExpected code.val) := by
  by_cases h77 : 77 ≤ code.val
  · have h3 : 3#u8 <= code := by change 3 ≤ code.val; omega
    have h11 : ¬ (code <= 11#u8) := by change ¬ (code.val ≤ 11); omega
    have h29 : 29#u8 <= code := by change 29 ≤ code.val; omega
    have h31 : ¬ (code <= 31#u8) := by change ¬ (code.val ≤ 31); omega
    have h69 : 69#u8 <= code := by change 69 ≤ code.val; omega
    have h76 : ¬ (code <= 76#u8) := by change ¬ (code.val ≤ 76); omega
    have h128 : (128#u8 <= code) ↔ 128 ≤ code.val := by change 128 ≤ code.val ↔ _; rfl
    have h254 : (code <= 254#u8) ↔ code.val ≤ 254 := by change code.val ≤ 254 ↔ _; rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h77
    unfold values.kind
    split
    all_goals first
      | (exfalso; exact absurd h77 (by decide))
      | (
        simp only [h3, h11, h29, h31, h69, h76, h128, h254, ↓reduceIte]
        rw [hk]
        by_cases c128 : 128 ≤ k + 77
        · by_cases c254 : k + 77 ≤ 254
          · simp [kindExpected, c128, c254]
          · simp [kindExpected, c128, c254]
        · simp [kindExpected, c128]
      )
  · have hlt77 : code.val < 77 := by omega
    have hcode : code = ⟨BitVec.ofNat 8 code.val⟩ := by
      apply UScalar.eq_of_val_eq
      show code.val = (BitVec.ofNat 8 code.val).toNat
      simp
    rw [hcode]
    have hval : (⟨BitVec.ofNat 8 code.val⟩ : U8).val = code.val := by
      show (BitVec.ofNat 8 code.val).toNat = code.val
      simp
    rw [hval]
    generalize code.val = n at hlt77
    have hcases :
        (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
         n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19) ∨
        (n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨
         n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39) ∨
        (n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨
         n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59) ∨
        (n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨
         n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76) := by omega
    rcases hcases with h | h | h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Agreement between `kindExpected` and `(isConfigParam && ≠ 58 && ≠ 59, Dhcp.kindOf)`. -/
private def kindRel (k : values.Kind) (cfg : Bool) (ok' : Option Dhcp.Kind) : Prop :=
  match k with
  | .Undefined => cfg = false ∨ ok' = none
  | .SubnetMask => cfg = true ∧ ok' = some .subnetMask
  | .Addr => cfg = true ∧ ok' = some .addr
  | .Addrs m => cfg = true ∧ ok' = some (.addrs m.val)
  | .Pairs => cfg = true ∧ ok' = some .addrMaskPairs
  | .Routes => cfg = true ∧ ok' = some .staticRoutes
  | .Word => cfg = true ∧ (ok' = some .i32 ∨ ok' = some .u32)
  | .U16Min lo => cfg = true ∧ ok' = some (.u16Min lo.val)
  | .U8Min lo => cfg = true ∧ ok' = some (.u8Min lo.val)
  | .Flag => cfg = true ∧ ok' = some .flag
  | .Text nvt => cfg = true ∧ ok' = some (.text nvt)
  | .Opaque m => cfg = true ∧ ok' = some (.opaque m.val)
  | .Plateau => cfg = true ∧ ok' = some .plateau
  | .NodeType => cfg = true ∧ ok' = some .nodeType
  | .HostName => cfg = true ∧ ok' = some .hostName
  | .Netbios => cfg = true ∧ ok' = some .netbiosScope

private def kindRelAt (n : Nat) : Prop :=
  kindRel (kindExpected n)
    ((!(decide (50 ≤ n) && decide (n ≤ 61)) || decide (n = 58) || decide (n = 59)) &&
      decide (n ≠ 0) && decide (n ≠ 255) && decide (n ≠ 58) && decide (n ≠ 59))
    (match n with
      | 1 => some .subnetMask | 2 => some .i32
      | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => some (.addrs 4)
      | 12 => some .hostName | 13 => some (.u16Min 0)
      | 14 => some (.text true) | 15 => some (.text false)
      | 16 => some .addr | 17 => some (.text true) | 18 => some (.text false)
      | 19 | 20 => some .flag | 21 => some .addrMaskPairs
      | 22 => some (.u16Min 576) | 23 => some (.u8Min 1) | 24 => some .u32
      | 25 => some .plateau | 26 => some (.u16Min 68) | 27 => some .flag
      | 28 => some .addr | 29 | 30 | 31 => some .flag | 32 => some .addr
      | 33 => some .staticRoutes | 34 => some .flag | 35 => some .u32
      | 36 => some .flag | 37 => some (.u8Min 1) | 38 => some .u32
      | 39 => some .flag | 40 => some (.text true) | 41 | 42 => some (.addrs 4)
      | 43 => some (.opaque 1) | 44 | 45 => some (.addrs 4)
      | 46 => some .nodeType | 47 => some .netbiosScope | 48 | 49 => some (.addrs 4)
      | 50 => some .addr | 51 => some .duration | 52 => some .overload
      | 53 => some .messageType | 54 => some .addr | 55 => some .codes
      | 56 => some (.text true) | 57 => some (.u16Min 576)
      | 58 | 59 => some .duration | 60 => some (.opaque 1) | 61 => some .clientId
      | 64 => some (.text true) | 65 => some (.addrs 4)
      | 66 => some (.text false) | 67 => some (.text false) | 68 => some (.addrs 0)
      | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 => some (.addrs 4)
      | n => if 128 ≤ n ∧ n ≤ 254 then some (.opaque 0) else none)

private theorem kindRelAt_lo (n : Nat) (h : n < 40) : kindRelAt n := by
  have hcases :
      (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
       n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19) ∨
      (n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨
       n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39) := by
    omega
  rcases hcases with h | h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kindRelAt, kindExpected, kindRel]
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kindRelAt, kindExpected, kindRel]

private theorem kindRelAt_40_59 (n : Nat) (hlo : 40 ≤ n) (hhi : n < 60) : kindRelAt n := by
  have hcases :
      n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨
      n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindRelAt, kindExpected, kindRel]

private theorem kindRelAt_60_67 (n : Nat) (hlo : 60 ≤ n) (hhi : n < 68) : kindRelAt n := by
  have hcases :
      n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindRelAt, kindExpected, kindRel]

private theorem kindRelAt_68_76 (n : Nat) (hlo : 68 ≤ n) (hhi : n < 77) : kindRelAt n := by
  have hcases :
      n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindRelAt, kindExpected, kindRel]

private theorem kindExpected_rel (code : U8) :
    kindRel (kindExpected code.val)
      (Dhcp.isConfigParam ⟨code.bv⟩ && ((⟨code.bv⟩ : UInt8) != 58) &&
        ((⟨code.bv⟩ : UInt8) != 59))
      (Dhcp.kindOf ⟨code.bv⟩) := by
  have htoNat : (⟨code.bv⟩ : UInt8).toNat = code.val := rfl
  unfold Dhcp.isConfigParam Dhcp.kindOf
  rw [htoNat, uint8_bne_decide code 58, uint8_bne_decide code 59,
    uint8_bne_decide code 0, uint8_bne_decide code 255,
    uint8_beq_decide code 58, uint8_beq_decide code 59]
  change kindRelAt code.val
  generalize code.val = n
  by_cases h77 : 77 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h77
    unfold kindRelAt
    by_cases h128 : 128 ≤ k + 77 ∧ k + 77 ≤ 254
    · have hne255' : k + 77 ≠ 255 := by omega
      have hne58' : k + 77 ≠ 58 := by omega
      have hne59' : k + 77 ≠ 59 := by omega
      simp [kindExpected, kindRel, h128, hne255', hne58', hne59']
    · simp only [kindExpected, h128, ↓reduceIte, kindRel]
      right
      trivial
  · by_cases h40 : n < 40
    · exact kindRelAt_lo n h40
    · by_cases h60 : n < 60
      · exact kindRelAt_40_59 n (by omega) h60
      · by_cases h68 : n < 68
        · exact kindRelAt_60_67 n (by omega) h68
        · exact kindRelAt_68_76 n (by omega) (by omega)

/-- `values.valid` checks that `code` is a non-timer configuration option code (not 0, 255, or
50..61) and that `value` satisfies the RFC 2132 length and value rules (`Dhcp.Kind.decode`). -/
theorem values_valid_spec (code : U8) (value : Slice U8)
    (hroom : value.val.length + 35 ≤ Usize.max) :
    values.valid code value =
      ok ((Dhcp.isConfigParam ⟨code.bv⟩ && ((⟨code.bv⟩ : UInt8) != 58) &&
          ((⟨code.bv⟩ : UInt8) != 59)) &&
        ((Dhcp.kindOf ⟨code.bv⟩).bind
          (fun k => k.decode (specBytes value.val))).isSome) := by
  unfold values.valid
  rw [values_kind_eq code, bind_ok]
  have hrel := kindExpected_rel code
  have hlen : (specBytes value.val).length = value.val.length := List.length_map _
  have hslen : (Slice.len value).val = value.val.length := rfl
  generalize hcfg : (Dhcp.isConfigParam ⟨code.bv⟩ && ((⟨code.bv⟩ : UInt8) != 58) &&
    ((⟨code.bv⟩ : UInt8) != 59)) = cfg at hrel ⊢
  generalize hko : Dhcp.kindOf ⟨code.bv⟩ = ko at hrel ⊢
  cases hk : kindExpected code.val with
  | Undefined =>
    rw [hk] at hrel
    rcases hrel with hfalse | hnone
    · simp [hfalse]
    · simp [hnone]
  | SubnetMask =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq4 : (Slice.len value = 4#usize) ↔ value.val.length = 4 := by
      rw [usize_eq_iff]; rfl
    by_cases h4 : value.val.length = 4
    · simp only [heq4.mpr h4, h4, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      obtain ⟨w, hw, hwv⟩ := values_be32_spec value 0#usize (by simp; omega)
      rw [hw, bind_ok]
      simp only [lift, bind_ok, Result.ok.injEq]
      have hw_eq : (⟨w.bv⟩ : UInt32) = Dhcp.word32 (specBytes value.val) 0 := by
        show UInt32.ofBitVec w.bv = Dhcp.word32 (DhcpDecode.wire value) 0
        rw [DhcpDecode.word32_wire value 0 (by omega)]
        apply UInt32.toNat.inj
        have hlt : w.val < 2 ^ 32 := u32_lt w
        have : w.val = DhcpDecode.w32 value.val 0 := hwv
        simp only [UInt32.toNat_ofBitVec, UInt32.toNat_ofNat']
        change w.val = DhcpDecode.w32 value.val 0 % 2 ^ 32
        rw [← this, Nat.mod_eq_of_lt hlt]
      rw [← hw_eq]
      have hne0 : (w != 0#u32) = ((⟨w.bv⟩ : UInt32) != 0) := by
        rw [Bool.eq_iff_iff]
        simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff]
        rfl
      have hand0 :
          decide (((~~~ w) &&& (core.num.U32.wrapping_add (~~~ w) 1#u32)) = 0#u32) =
          (((~~~ (⟨w.bv⟩ : UInt32)) &&& ((~~~ (⟨w.bv⟩ : UInt32)) + 1)) == 0) := by
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, beq_iff_eq]
        constructor
        · intro h
          apply UInt32.eq_of_toBitVec_eq
          exact congrArg UScalar.bv h
        · intro h
          apply UScalar.eq_of_val_eq
          exact congrArg (fun u : UInt32 => u.toBitVec.toNat) h
      rw [hne0, hand0]
      cases (((⟨w.bv⟩ : UInt32) != 0) &&
        (((~~~ (⟨w.bv⟩ : UInt32)) &&& ((~~~ (⟨w.bv⟩ : UInt32)) + 1)) == 0)) <;> rfl
    · simp [mt heq4.mp h4, h4]
  | Addr =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
      Result.ok.injEq]
    have heq : (Slice.len value = 4#usize) ↔ value.val.length = 4 := by
      rw [usize_eq_iff]; rfl
    by_cases h4 : value.val.length = 4
    · simp [heq.mpr h4, h4]
    · simp [mt heq.mp h4, h4]
  | Addrs m =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    dsimp only
    obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
      (Usize.rem_spec (x := Slice.len value) (y := 4#usize) (by scalar_tac))
    rw [hrem, bind_ok]
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
      Result.ok.injEq]
    have hremv' : rem.val = value.val.length % 4 := by simpa [hslen] using hremv
    have hge : decide (Slice.len value >= m) = decide (m.val ≤ value.val.length) := by
      change decide (m.val ≤ (Slice.len value).val) = _; rw [hslen]
    have hmod : decide (rem = 0#usize) = (value.val.length % 4 == 0) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff, hremv']
    rw [hge, hmod]
    cases (decide (m.val ≤ value.val.length) && (value.val.length % 4 == 0)) <;> rfl
  | Pairs =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    dsimp only
    obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
      (Usize.rem_spec (x := Slice.len value) (y := 8#usize) (by scalar_tac))
    rw [hrem, bind_ok]
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
      Result.ok.injEq]
    have hremv' : rem.val = value.val.length % 8 := by simpa [hslen] using hremv
    have hge : decide (Slice.len value >= 8#usize) = decide (8 ≤ value.val.length) := by
      change decide ((8#usize).val ≤ (Slice.len value).val) = _; rw [hslen]; rfl
    have hmod : decide (rem = 0#usize) = (value.val.length % 8 == 0) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff, hremv']
    rw [hge, hmod]
    cases (decide (8 ≤ value.val.length) && (value.val.length % 8 == 0)) <;> rfl
  | Routes =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    dsimp only
    obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
      (Usize.rem_spec (x := Slice.len value) (y := 8#usize) (by scalar_tac))
    rw [hrem, bind_ok]
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have hremv' : rem.val = value.val.length % 8 := by simpa [hslen] using hremv
    have hge : decide (Slice.len value >= 8#usize) = decide (8 ≤ value.val.length) := by
      change decide ((8#usize).val ≤ (Slice.len value).val) = _; rw [hslen]; rfl
    have hmod : decide (rem = 0#usize) = (value.val.length % 8 == 0) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff, hremv']
    rw [hge, hmod]
    cases hok : (decide (8 ≤ value.val.length) && (value.val.length % 8 == 0)) with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [values_routes_spec value (by omega), Result.ok.injEq]
      cases (Dhcp.pairsOf (Dhcp.addrsOf (specBytes value.val))).all (fun p => p.1 != 0) <;> rfl
  | Word =>
    rw [hk] at hrel
    obtain ⟨rfl, hword⟩ := hrel
    have heq : (Slice.len value = 4#usize) ↔ value.val.length = 4 := by
      rw [usize_eq_iff]; rfl
    rcases hword with rfl | rfl
    · simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
        Result.ok.injEq]
      by_cases h4 : value.val.length = 4
      · simp [heq.mpr h4, h4]
      · simp [mt heq.mp h4, h4]
    · simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
        Result.ok.injEq]
      by_cases h4 : value.val.length = 4
      · simp [heq.mpr h4, h4]
      · simp [mt heq.mp h4, h4]
  | U16Min lo =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq2 : (Slice.len value = 2#usize) ↔ value.val.length = 2 := by
      rw [usize_eq_iff]; rfl
    by_cases h2 : value.val.length = 2
    · simp only [heq2.mpr h2, h2, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      obtain ⟨w, hw, hwv⟩ := values_be16_spec value 0#usize (by simp; omega)
      rw [hw, bind_ok, Result.ok.injEq]
      have hbw := DhcpDecode.be16_wire value 0 (by omega)
      change decide (w >= lo) = _
      have hwnat : (Dhcp.be16 (Dhcp.byteAt (specBytes value.val) 0)
          (Dhcp.byteAt (specBytes value.val) 1)).toNat = w.val := by
        show (Dhcp.be16 (Dhcp.byteAt (DhcpDecode.wire value) 0)
          (Dhcp.byteAt (DhcpDecode.wire value) 1)).toNat = w.val
        have hwv' : w.val = DhcpDecode.w16 value.val 0 := hwv
        rw [hbw, ← hwv']; exact u16_ofNat_toNat w
      rw [hwnat]
      have hge : decide (w >= lo) = decide (lo.val ≤ w.val) := by
        change decide (lo.val ≤ w.val) = _; rfl
      rw [hge]
      by_cases hlo : lo.val ≤ w.val <;> simp [hlo]
    · simp [mt heq2.mp h2, h2]
  | U8Min lo =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq1 : (Slice.len value = 1#usize) ↔ value.val.length = 1 := by
      rw [usize_eq_iff]; rfl
    by_cases h1 : value.val.length = 1
    · simp only [heq1.mpr h1, h1, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      have h0lt : (0#usize).val < value.val.length := by change 0 < _; omega
      rw [DhcpArea.idx value 0#usize h0lt, bind_ok, Result.ok.injEq]
      have hb0 : (Dhcp.byteAt (specBytes value.val) 0).toNat = value.val[0].val := by
        show (Dhcp.byteAt (DhcpDecode.wire value) 0).toNat = _
        rw [DhcpDecode.byteAt_wire value 0 (by omega)]; rfl
      rw [hb0]
      have hge : decide ((value.val[(0#usize).val]'h0lt) >= lo) = decide (lo.val ≤ value.val[0].val) := by
        change decide (lo.val ≤ value.val[0].val) = _; rfl
      rw [hge]
      by_cases hlo : lo.val ≤ value.val[0].val <;> simp [hlo]
    · simp [mt heq1.mp h1, h1]
  | Flag =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq1 : (Slice.len value = 1#usize) ↔ value.val.length = 1 := by
      rw [usize_eq_iff]; rfl
    by_cases h1 : value.val.length = 1
    · simp only [heq1.mpr h1, h1, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      have h0lt : (0#usize).val < value.val.length := by change 0 < _; omega
      rw [DhcpArea.idx value 0#usize h0lt, bind_ok, Result.ok.injEq]
      have hb0 : (Dhcp.byteAt (specBytes value.val) 0).toNat = value.val[0].val := by
        show (Dhcp.byteAt (DhcpDecode.wire value) 0).toNat = _
        rw [DhcpDecode.byteAt_wire value 0 (by omega)]; rfl
      rw [hb0]
      have hle1 : decide ((value.val[(0#usize).val]'h0lt) <= 1#u8) = decide (value.val[0].val ≤ 1) := by
        change decide (value.val[0].val ≤ (1#u8).val) = _; rfl
      rw [hle1]
      rcases hv : value.val[0].val with _ | _ | k <;> simp
    · simp [mt heq1.mp h1, h1]
  | Text nvt =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    obtain ⟨s, hs, hsle, hstrip⟩ := values_stripped_spec value
    rw [hs, bind_ok]
    have hslen' : (Dhcp.stripTrailingNul (specBytes value.val)).length = s.val := by
      rw [← hstrip, List.length_map, List.length_take]; omega
    have h0iff : (s = 0#usize) ↔ s.val = 0 := by rw [usize_eq_iff]; rfl
    by_cases hs0 : s.val = 0
    · simp only [h0iff.mpr hs0, ↓reduceIte, Result.ok.injEq]
      have hempty : (Dhcp.stripTrailingNul (specBytes value.val)).isEmpty = true := by
        rw [List.isEmpty_iff_length_eq_zero, hslen', hs0]
      by_cases hlen0 : 1 ≤ value.val.length
      · simp [hlen0, hempty]
      · simp [hlen0]
    · have hge1 : 1 ≤ value.val.length := by omega
      have hne : (Dhcp.stripTrailingNul (specBytes value.val)).isEmpty = false := by
        cases h : Dhcp.stripTrailingNul (specBytes value.val) with
        | nil => rw [h] at hslen'; simp at hslen'; omega
        | cons _ _ => rfl
      simp only [mt h0iff.mp hs0, hge1, hne, ↓reduceIte, decide_true, Bool.not_true,
        Bool.false_eq_true]
      cases nvt with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        rw [values_ascii_spec value s hsle, hstrip, Result.ok.injEq]
        have hpred : (fun x : UInt8 => x != 0 && x.toNat < 128) =
            (fun x : UInt8 => decide (0 < x.toNat) && decide (x.toNat < 128)) := by
          funext x
          have h0 : (x != 0) = decide (0 < x.toNat) := by
            rw [Bool.eq_iff_iff]
            simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, UInt8.ext_iff]
            change x.toNat ≠ 0 ↔ 0 < x.toNat
            omega
          rw [h0]
        rw [hpred]
        cases (Dhcp.stripTrailingNul (specBytes value.val)).all
          (fun x => decide (0 < x.toNat) && decide (x.toNat < 128)) <;> rfl
  | Opaque m =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
      Result.ok.injEq]
    have hge : decide (Slice.len value >= m) = decide (m.val ≤ value.val.length) := by
      change decide (m.val ≤ (Slice.len value).val) = _; rw [hslen]
    rw [hge]
    cases decide (m.val ≤ value.val.length) <;> rfl
  | Plateau =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    dsimp only
    obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
      (Usize.rem_spec (x := Slice.len value) (y := 2#usize) (by scalar_tac))
    rw [hrem, bind_ok]
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have hremv' : rem.val = value.val.length % 2 := by simpa [hslen] using hremv
    have hge : decide (Slice.len value >= 2#usize) = decide (2 ≤ value.val.length) := by
      change decide ((2#usize).val ≤ (Slice.len value).val) = _; rw [hslen]; rfl
    have hmod : decide (rem = 0#usize) = (value.val.length % 2 == 0) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff, hremv']
    rw [hge, hmod]
    cases hok : (decide (2 ≤ value.val.length) && (value.val.length % 2 == 0)) with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [values_plateau_spec value (by omega), Result.ok.injEq]
      cases ((Dhcp.u16sOf (specBytes value.val)).all (fun x => 68 ≤ x.toNat) &&
        Dhcp.sortedNondecreasing (Dhcp.u16sOf (specBytes value.val))) <;> rfl
  | NodeType =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq1 : (Slice.len value = 1#usize) ↔ value.val.length = 1 := by
      rw [usize_eq_iff]; rfl
    by_cases h1 : value.val.length = 1
    · simp only [heq1.mpr h1, h1, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      have h0lt : (0#usize).val < value.val.length := by change 0 < _; omega
      rw [DhcpArea.idx value 0#usize h0lt, bind_ok, Result.ok.injEq]
      have hb0 : (Dhcp.byteAt (specBytes value.val) 0).toNat = value.val[0].val := by
        show (Dhcp.byteAt (DhcpDecode.wire value) 0).toNat = _
        rw [DhcpDecode.byteAt_wire value 0 (by omega)]; rfl
      rw [hb0]
      have he1 : ((value.val[(0#usize).val]'h0lt) = 1#u8) ↔ value.val[0].val = 1 := by
        rw [DhcpArea.u8_eq_iff]; rfl
      have he2 : ((value.val[(0#usize).val]'h0lt) = 2#u8) ↔ value.val[0].val = 2 := by
        rw [DhcpArea.u8_eq_iff]; rfl
      have he4 : ((value.val[(0#usize).val]'h0lt) = 4#u8) ↔ value.val[0].val = 4 := by
        rw [DhcpArea.u8_eq_iff]; rfl
      have he8 : ((value.val[(0#usize).val]'h0lt) = 8#u8) ↔ value.val[0].val = 8 := by
        rw [DhcpArea.u8_eq_iff]; rfl
      simp only [he1, he2, he4, he8]
      rcases hv : value.val[0].val with
        _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
    · simp [mt heq1.mp h1, h1]
  | HostName =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    obtain ⟨s, hs, hsle, hstrip⟩ := values_stripped_spec value
    rw [hs, bind_ok]
    have hslen' : (Dhcp.stripTrailingNul (specBytes value.val)).length = s.val := by
      rw [← hstrip, List.length_map, List.length_take]; omega
    have h0iff : (s = 0#usize) ↔ s.val = 0 := by rw [usize_eq_iff]; rfl
    by_cases hs0 : s.val = 0
    · simp only [h0iff.mpr hs0, ↓reduceIte, Result.ok.injEq]
      have hempty : (Dhcp.stripTrailingNul (specBytes value.val)).isEmpty = true := by
        rw [List.isEmpty_iff_length_eq_zero, hslen', hs0]
      by_cases hlen0 : 1 ≤ value.val.length
      · simp [hlen0, hempty]
      · simp [hlen0]
    · have hge1 : 1 ≤ value.val.length := by omega
      have hne : (Dhcp.stripTrailingNul (specBytes value.val)).isEmpty = false := by
        cases h : Dhcp.stripTrailingNul (specBytes value.val) with
        | nil => rw [h] at hslen'; simp at hslen'; omega
        | cons _ _ => rfl
      simp only [mt h0iff.mp hs0, hge1, hne, ↓reduceIte, decide_true, Bool.not_true,
        Bool.false_eq_true]
      rw [values_host_chars_spec value s hsle, hstrip, Result.ok.injEq]
      cases Dhcp.hostNameCharsOk (Dhcp.stripTrailingNul (specBytes value.val)) <;> rfl
  | Netbios =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq0 : (Slice.len value = 0#usize) ↔ value.val.length = 0 := by
      rw [usize_eq_iff]; rfl
    by_cases h0 : value.val.length = 0
    · simp [heq0.mpr h0, h0]
    · have hge1 : 1 ≤ value.val.length := by omega
      simp only [mt heq0.mp h0, hge1, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
      obtain ⟨n, hn, hnle, hstrip⟩ := values_stripped_spec value
      rw [hn, bind_ok, values_netbios_spec value n hnle (by omega), hstrip, Result.ok.injEq]
      cases Dhcp.netbiosScopeOk (Dhcp.stripTrailingNul (specBytes value.val)) <;> rfl

/-- Specialization of `values_valid_spec` for any DHCP-sized slice (`length ≤ 65507`). -/
theorem values_valid_spec_dhcp (code : U8) (value : Slice U8) (h : value.val.length ≤ 65507) :
    values.valid code value =
      ok ((Dhcp.isConfigParam ⟨code.bv⟩ && ((⟨code.bv⟩ : UInt8) != 58) &&
          ((⟨code.bv⟩ : UInt8) != 59)) &&
        ((Dhcp.kindOf ⟨code.bv⟩).bind
          (fun k => k.decode (specBytes value.val))).isSome) := by
  apply values_valid_spec
  scalar_tac

/-- If `values.valid` accepts `(code, value)`, then `code` is a configuration parameter
code and `value` decodes cleanly under `Dhcp.kindOf` / `Dhcp.Kind.decode`. -/
theorem values_valid_imp_decode (code : U8) (value : Slice U8)
    (hroom : value.val.length + 35 ≤ Usize.max)
    (hv : values.valid code value = ok true) :
    Dhcp.isConfigParam ⟨code.bv⟩ = true ∧
      ((Dhcp.kindOf ⟨code.bv⟩).bind (fun k => k.decode (specBytes value.val))).isSome = true := by
  rw [values_valid_spec code value hroom, Result.ok.injEq] at hv
  simp only [Bool.and_eq_true] at hv
  exact ⟨hv.1.1.1, hv.2⟩

/-! ## 4. Address usability (`host_address`, `unsubnetted_mask`, `reserved_host`, `reserved_network`, `usable`) -/

private theorem u32_shr_24 (a : U32) :
    ∃ r, a >>> 24#i32 = ok r ∧ UInt32.ofNat r.val = UInt32.ofNat a.val >>> 24 := by
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := a) (y := 24#i32) (by scalar_tac) (by scalar_tac))
  refine ⟨r, hr, ?_⟩
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofNat_toBitVec]
  apply BitVec.eq_of_toNat_eq
  have h1 : r.val = a.val / 2 ^ 24 := by simpa [Nat.shiftRight_eq_div_pow] using hrv.1
  have h2 : (UInt32.ofNat a.val >>> 24).toNat = a.val / 2 ^ 24 := by
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  exact h1.trans h2.symm

private theorem u32_shr_28 (a : U32) :
    ∃ r, a >>> 28#i32 = ok r ∧ UInt32.ofNat r.val = UInt32.ofNat a.val >>> 28 := by
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := a) (y := 28#i32) (by scalar_tac) (by scalar_tac))
  refine ⟨r, hr, ?_⟩
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofNat_toBitVec]
  apply BitVec.eq_of_toNat_eq
  have h1 : r.val = a.val / 2 ^ 28 := by simpa [Nat.shiftRight_eq_div_pow] using hrv.1
  have h2 : (UInt32.ofNat a.val >>> 28).toNat = a.val / 2 ^ 28 := by
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  exact h1.trans h2.symm

theorem host_address_spec (a : U32) :
    host_address a = ok (Dhcp.hostAddress (UInt32.ofNat a.val)) := by
  unfold host_address Dhcp.hostAddress
  obtain ⟨r24, hr24, hr24v⟩ := u32_shr_24 a
  obtain ⟨r28, hr28, hr28v⟩ := u32_shr_28 a
  rw [hr24, bind_ok, hr28, bind_ok, Result.ok.injEq, ← hr24v, ← hr28v]
  have h0 : (r24 != 0#u32) = (UInt32.ofNat r24.val != 0) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
    rfl
  have h127 : (r24 != 127#u32) = (UInt32.ofNat r24.val != 127) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
    rfl
  have h14 : decide (r28 < 14#u32) = decide (UInt32.ofNat r28.val < 14) := by
    change decide (r28.val < (14#u32).val) = decide ((UInt32.ofNat r28.val).toNat < (14 : UInt32).toNat)
    rw [u32_ofNat_toNat]; rfl
  rw [h0, h127, h14]

theorem unsubnetted_mask_spec (a : U32) :
    ∃ r, unsubnetted_mask a = ok r ∧
      UInt32.ofNat r.val = Dhcp.unsubnettedMask (UInt32.ofNat a.val) := by
  unfold unsubnetted_mask Dhcp.unsubnettedMask Dhcp.classMask
  have h1 : (a < 2147483648#u32) ↔ UInt32.ofNat a.val < 0x80000000 := by
    change a.val < (2147483648#u32).val ↔ (UInt32.ofNat a.val).toNat < (0x80000000 : UInt32).toNat
    rw [u32_ofNat_toNat]; rfl
  have h2 : (a < 3221225472#u32) ↔ UInt32.ofNat a.val < 0xC0000000 := by
    change a.val < (3221225472#u32).val ↔ (UInt32.ofNat a.val).toNat < (0xC0000000 : UInt32).toNat
    rw [u32_ofNat_toNat]; rfl
  have h3 : (a < 3758096384#u32) ↔ UInt32.ofNat a.val < 0xE0000000 := by
    change a.val < (3758096384#u32).val ↔ (UInt32.ofNat a.val).toNat < (0xE0000000 : UInt32).toNat
    rw [u32_ofNat_toNat]; rfl
  by_cases c1 : a < 2147483648#u32
  · simp [c1, h1.mp c1]
  · by_cases c2 : a < 3221225472#u32
    · simp [c1, mt h1.mpr c1, c2, h2.mp c2]
    · by_cases c3 : a < 3758096384#u32
      · simp [c1, mt h1.mpr c1, c2, mt h2.mpr c2, c3, h3.mp c3]
      · simp [c1, mt h1.mpr c1, c2, mt h2.mpr c2, c3, mt h3.mpr c3]

private theorem u32_not_eq (m : U32) :
    UInt32.ofNat (~~~ m).val = ~~~ (UInt32.ofNat m.val) := by
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofNat_toBitVec]
  show (~~~ m).bv = ~~~ (UInt32.ofNat m.val).toBitVec
  rw [u32_ofNat_toBitVec]
  rfl

private theorem u32_and_eq (x y : U32) :
    UInt32.ofNat (x &&& y).val = UInt32.ofNat x.val &&& UInt32.ofNat y.val := by
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofNat_toBitVec, UInt32.toBitVec_and, u32_ofNat_toBitVec, u32_ofNat_toBitVec]
  rfl

theorem reserved_host_spec (a mask : U32) :
    reserved_host a mask = ok (Dhcp.reservedHost (UInt32.ofNat a.val) (UInt32.ofNat mask.val)) := by
  unfold reserved_host Dhcp.reservedHost
  simp only [lift, bind_ok]
  set host : U32 := ~~~ mask
  have hhost : ~~~ (UInt32.ofNat mask.val) = UInt32.ofNat host.val := (u32_not_eq mask).symm
  rw [hhost]
  by_cases h0 : host = 0#u32
  · simp [h0]
  · have hpos : 0 < host.val := by
      have : host.val ≠ 0 := fun h => h0 ((u32_eq_iff _ _).mpr h)
      omega
    have hne0 : (UInt32.ofNat host.val != 0) = true := by
      simp only [bne_iff_ne, ne_eq, UInt32.ext_iff, u32_ofNat_toNat]
      change host.val ≠ 0; omega
    simp only [h0, ↓reduceIte, hne0, Bool.true_and]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (U32.sub_spec (x := host) (y := 1#u32) (by scalar_tac))
    have hiv' : i.val = host.val - 1 := by simpa using hiv.1
    have hi_eq : UInt32.ofNat i.val = UInt32.ofNat host.val - 1 := by
      apply UInt32.ext
      rw [u32_ofNat_toNat, hiv', UInt32.toNat_sub_of_le]
      · rw [u32_ofNat_toNat]; rfl
      · change (1 : UInt32).toNat ≤ (UInt32.ofNat host.val).toNat
        rw [u32_ofNat_toNat]; exact hpos
    rw [hi, bind_ok, Result.ok.injEq]
    have h1 : ((host &&& i) != 0#u32) = ((UInt32.ofNat host.val &&& (UInt32.ofNat host.val - 1)) != 0) := by
      rw [← hi_eq, ← u32_and_eq, Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
      rfl
    have h2 : decide ((a &&& host) = host) = ((UInt32.ofNat a.val &&& UInt32.ofNat host.val) == UInt32.ofNat host.val) := by
      rw [← u32_and_eq, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
    have h3 : decide ((a &&& host) = 0#u32) = ((UInt32.ofNat a.val &&& UInt32.ofNat host.val) == 0) := by
      rw [← u32_and_eq, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
      rfl
    rw [h1, h2, h3]

theorem reserved_network_spec (a mask : U32) :
    reserved_network a mask =
      ok (Dhcp.reservedNetwork (UInt32.ofNat a.val) (UInt32.ofNat mask.val)) := by
  unfold reserved_network Dhcp.reservedNetwork
  simp only [lift, bind_ok, Result.ok.injEq]
  rw [← u32_and_eq]
  have h1 : decide ((a &&& mask) = 0#u32) = (UInt32.ofNat (a &&& mask).val == 0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
    rfl
  have h2 : decide ((a &&& mask) = mask) = (UInt32.ofNat (a &&& mask).val == UInt32.ofNat mask.val) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
  rw [h1, h2]

theorem usable_spec (a : U32) (mask : Option U32) :
    usable a mask =
      ok (Dhcp.usableAddress (UInt32.ofNat a.val) (mask.map (fun m => UInt32.ofNat m.val))) := by
  unfold usable Dhcp.usableAddress
  rw [host_address_spec, bind_ok]
  cases Dhcp.hostAddress (UInt32.ofNat a.val) with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    cases mask with
    | none =>
      obtain ⟨m, hm, hmv⟩ := unsubnetted_mask_spec a
      rw [hm, bind_ok, reserved_host_spec, bind_ok]
      simp only [Option.map_none, Option.getD_none, ← hmv]
      cases Dhcp.reservedHost (UInt32.ofNat a.val) (UInt32.ofNat m.val) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        rw [reserved_network_spec, bind_ok]
        simp
    | some m =>
      simp only [bind_ok, Option.map_some, Option.getD_some]
      rw [reserved_host_spec, bind_ok]
      cases Dhcp.reservedHost (UInt32.ofNat a.val) (UInt32.ofNat m.val) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        rw [reserved_network_spec, bind_ok]
        simp

/-! ## 5. Duration and timer helpers -/

theorem duration_of_spec (word : U32) :
    ∃ d, duration_of word = ok d ∧
      specDuration d = Dhcp.Duration.ofWord (UInt32.ofNat word.val) := by
  unfold duration_of Dhcp.Duration.ofWord
  have hiff : (word = 4294967295#u32) ↔ UInt32.ofNat word.val = 0xFFFFFFFF := by
    simp only [u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]; rfl
  by_cases h : word = 4294967295#u32
  · refine ⟨.Infinity, by simp [h], by simp [specDuration, hiff.mp h]⟩
  · refine ⟨.Seconds word, by simp [h], by simp [specDuration, mt hiff.mpr h]⟩

theorem dur_le_spec (a b : fictionet_engine_dhcp.Duration) :
    dur_le a b = ok (Dhcp.durLe (specDuration a) (specDuration b)) := by
  cases a <;> cases b <;> simp [dur_le, specDuration, Dhcp.durLe]

theorem lt_t_spec (a b : Option U64) :
    lt_t a b = ok (Dhcp.ltT (a.map UScalar.val) (b.map UScalar.val)) := by
  cases a <;> cases b <;> simp [lt_t, Dhcp.ltT]

theorem reached_spec (now : U64) (target : Option U64) :
    reached now target = ok (!Dhcp.ltT (some now.val) (target.map UScalar.val)) := by
  cases target with
  | none => simp [reached, Dhcp.ltT]
  | some t =>
    simp only [reached, Option.map_some, Dhcp.ltT, Result.ok.injEq]
    change decide (t.val ≤ now.val) = !decide (now.val < t.val)
    by_cases h : t.val ≤ now.val
    · have h' : ¬ now.val < t.val := by omega
      simp [h, h']
    · have h' : now.val < t.val := by omega
      simp [h, h']

theorem deadline_spec (origin : U64) (d : fictionet_engine_dhcp.Duration)
    (h : origin.val + 1000 * 4294967295 ≤ U64.max) :
    ∃ r, deadline origin d = ok r ∧
      r.map UScalar.val =
        match specDuration d with
        | .seconds n => some (origin.val + 1000 * n)
        | .infinity => none := by
  unfold deadline
  cases d with
  | Infinity => exact ⟨none, rfl, rfl⟩
  | Seconds n =>
    have hn : n.val ≤ 4294967295 := by have := u32_lt n; omega
    simp only [lift, bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
        (by rw [cast_u32_u64]; scalar_tac))
    have hi1v' : i1.val = 1000 * n.val := by
      rw [hi1v, cast_u32_u64]; rfl
    rw [hi1, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (U64.add_spec (x := origin) (y := i1) (by rw [hi1v']; scalar_tac))
    rw [hi2, bind_ok]
    exact ⟨some i2, rfl, by simp [specDuration, hi2v, hi1v']⟩

theorem after_spec (origin : U64) (offset : Option U64)
    (h : ∀ t, offset = some t → origin.val + t.val ≤ U64.max) :
    ∃ r, after origin offset = ok r ∧
      r.map UScalar.val = offset.map (fun t => origin.val + t.val) := by
  unfold after
  cases offset with
  | none => exact ⟨none, rfl, rfl⟩
  | some t =>
    dsimp only
    have ht := h t rfl
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (U64.add_spec (x := origin) (y := t) (by scalar_tac))
    rw [hi, bind_ok]
    exact ⟨some i, rfl, by simp [hiv]⟩

theorem relative_timer_spec (lease : fictionet_engine_dhcp.Duration)
    (explicit : Option fictionet_engine_dhcp.Duration) (num den : U64)
    (hden : 0 < den.val) (hnum : 1000 * 4294967295 * num.val ≤ U64.max) :
    ∃ r, relative_timer lease explicit num den = ok r ∧
      r.map UScalar.val =
        match explicit with
        | some (.Seconds n) => some (1000 * n.val)
        | some .Infinity => none
        | none =>
          match lease with
          | .Seconds n => some (1000 * n.val * num.val / den.val)
          | .Infinity => none := by
  unfold relative_timer
  cases explicit with
  | none =>
    cases lease with
    | Infinity => exact ⟨none, rfl, rfl⟩
    | Seconds n =>
      have hn : n.val ≤ 4294967295 := by have := u32_lt n; omega
      have hmul_le : 1000 * n.val * num.val ≤ 1000 * 4294967295 * num.val :=
        Nat.mul_le_mul_right num.val (Nat.mul_le_mul_left 1000 hn)
      simp only [lift, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
          (by rw [cast_u32_u64]; scalar_tac))
      have hi1v' : i1.val = 1000 * n.val := by rw [hi1v, cast_u32_u64]; rfl
      rw [hi1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (U64.mul_spec (x := i1) (y := num) (by rw [hi1v']; scalar_tac))
      have hi2v' : i2.val = 1000 * n.val * num.val := by rw [hi2v, hi1v']
      rw [hi2, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
        (U64.div_spec (x := i2) (y := den) (by scalar_tac))
      rw [hi3, bind_ok]
      exact ⟨some i3, rfl, by simp [hi3v, hi2v']⟩
  | some d =>
    cases d with
    | Infinity => exact ⟨none, rfl, rfl⟩
    | Seconds n =>
      have hn : n.val ≤ 4294967295 := by have := u32_lt n; omega
      simp only [lift, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
          (by rw [cast_u32_u64]; scalar_tac))
      have hi1v' : i1.val = 1000 * n.val := by rw [hi1v, cast_u32_u64]; rfl
      rw [hi1, bind_ok]
      exact ⟨some i1, rfl, by simp [hi1v']⟩

/-! ## 6. Lease timing computation (`Client.times`) -/

private theorem ltT_shift (base : Nat) (a b : Option Nat) :
    Dhcp.ltT (a.map (base + ·)) (b.map (base + ·)) = Dhcp.ltT a b := by
  cases a <;> cases b <;> simp [Dhcp.ltT]

private theorem leaseTimesOk_shift (base : Nat) (t1 t2 exp : Option Nat) :
    Dhcp.LeaseTimesOk (t1.map (base + ·)) (t2.map (base + ·)) (exp.map (base + ·)) ↔
      Dhcp.LeaseTimesOk t1 t2 exp := by
  unfold Dhcp.LeaseTimesOk
  rw [ltT_shift, ltT_shift]
  cases t1 <;> cases t2 <;> cases exp <;> simp

/-- `times_ok` answers whether its three moments are in order the way
`Dhcp.LeaseTimesOk` states (RFC 2131 §4.4.5). -/
theorem times_ok_spec (a b c : Option U64) :
    ∃ r, times_ok a b c = ok r ∧
      (r = true ↔
        Dhcp.LeaseTimesOk (a.map UScalar.val) (b.map UScalar.val) (c.map UScalar.val)) := by
  unfold times_ok
  rw [lt_t_spec, bind_ok, lt_t_spec, bind_ok]
  cases a <;> cases b <;> cases c <;> simp [Dhcp.LeaseTimesOk, Dhcp.ltT]

/-- `lease_timers` against RFC 2131 §4.4.5 (`Dhcp.LeaseTimers`): the given T1
and T2 when they are in order; else each the given or the default, in order;
the lease's end for both only when even the defaults are out of order. -/
theorem lease_timers_spec (g1 g2 d1 d2 e : Option U64) :
    ∃ r1 r2, lease_timers g1 g2 d1 d2 e = ok (r1, r2) ∧
      (Dhcp.LeaseTimesOk (g1.map UScalar.val) (g2.map UScalar.val) (e.map UScalar.val) →
        r1 = g1 ∧ r2 = g2) ∧
      (r1 = g1 ∨ r1 = d1 ∨ r1 = e) ∧ (r2 = g2 ∨ r2 = d2 ∨ r2 = e) ∧
      (Dhcp.LeaseTimesOk (r1.map UScalar.val) (r2.map UScalar.val) (e.map UScalar.val) ∨
        (¬ Dhcp.LeaseTimesOk (d1.map UScalar.val) (d2.map UScalar.val) (e.map UScalar.val) ∧
          r1 = e ∧ r2 = e)) := by
  unfold lease_timers
  obtain ⟨b, hb, hbiff⟩ := times_ok_spec g1 g2 e
  rw [hb, bind_ok]
  cases b with
  | true =>
    simp only [↓reduceIte]
    exact ⟨g1, g2, rfl, fun _ => ⟨rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl (hbiff.mp rfl)⟩
  | false =>
    have hno : ¬ Dhcp.LeaseTimesOk (g1.map UScalar.val) (g2.map UScalar.val)
        (e.map UScalar.val) := fun h => absurd (hbiff.mpr h) (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte]
    have tail : ∀ t1 t2 : Option U64, (t1 = g1 ∨ t1 = d1) → (t2 = g2 ∨ t2 = d2) →
        ∃ r1 r2, (do
            let b3 ← times_ok t1 t2 e
            if b3 = true then ok (t1, t2)
            else do
              let b4 ← times_ok d1 d2 e
              if b4 = true then ok (d1, d2) else ok (e, e)) = ok (r1, r2) ∧
          (r1 = g1 ∨ r1 = d1 ∨ r1 = e) ∧ (r2 = g2 ∨ r2 = d2 ∨ r2 = e) ∧
          (Dhcp.LeaseTimesOk (r1.map UScalar.val) (r2.map UScalar.val) (e.map UScalar.val) ∨
            (¬ Dhcp.LeaseTimesOk (d1.map UScalar.val) (d2.map UScalar.val)
                (e.map UScalar.val) ∧ r1 = e ∧ r2 = e)) := by
      intro t1 t2 h1 h2
      obtain ⟨b3, hb3, hb3iff⟩ := times_ok_spec t1 t2 e
      obtain ⟨b4, hb4, hb4iff⟩ := times_ok_spec d1 d2 e
      rw [hb3, bind_ok]
      cases b3 with
      | true =>
        simp only [↓reduceIte]
        refine ⟨t1, t2, rfl, ?_, ?_, Or.inl (hb3iff.mp rfl)⟩
        · rcases h1 with h | h <;> simp [h]
        · rcases h2 with h | h <;> simp [h]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hb4, bind_ok]
        cases b4 with
        | true =>
          simp only [↓reduceIte]
          exact ⟨d1, d2, rfl, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inl (hb4iff.mp rfl)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨e, e, rfl, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl),
            Or.inr ⟨fun h => absurd (hb4iff.mpr h) (by simp), rfl, rfl⟩⟩
    rw [lt_t_spec, bind_ok]
    cases h2 : Dhcp.ltT (g2.map UScalar.val) (e.map UScalar.val) with
    | true =>
      simp only [↓reduceIte, bind_ok]
      rw [lt_t_spec, bind_ok]
      cases h1 : Dhcp.ltT (g1.map UScalar.val) (g2.map UScalar.val) with
      | true =>
        simp only [↓reduceIte, bind_ok]
        obtain ⟨r1, r2, hr, hm1, hm2, hc⟩ := tail g1 g2 (Or.inl rfl) (Or.inl rfl)
        exact ⟨r1, r2, hr, fun h => absurd h hno, hm1, hm2, hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        obtain ⟨r1, r2, hr, hm1, hm2, hc⟩ := tail d1 g2 (Or.inr rfl) (Or.inl rfl)
        exact ⟨r1, r2, hr, fun h => absurd h hno, hm1, hm2, hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      rw [lt_t_spec, bind_ok]
      cases h1 : Dhcp.ltT (g1.map UScalar.val) (d2.map UScalar.val) with
      | true =>
        simp only [↓reduceIte, bind_ok]
        obtain ⟨r1, r2, hr, hm1, hm2, hc⟩ := tail g1 d2 (Or.inl rfl) (Or.inr rfl)
        exact ⟨r1, r2, hr, fun h => absurd h hno, hm1, hm2, hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        obtain ⟨r1, r2, hr, hm1, hm2, hc⟩ := tail d1 d2 (Or.inr rfl) (Or.inr rfl)
        exact ⟨r1, r2, hr, fun h => absurd h hno, hm1, hm2, hc⟩

/-- A timer `relative_timer` computes for `code` (58 or 59), moved to
`sentAt`, is the spec's `givenTimer` with its `defaultTimer`. -/
private theorem given_shift (sentAt : Nat) (ack : Dhcp.Message) (code : UInt8)
    (d : fictionet_engine_dhcp.Duration) (ren : Option fictionet_engine_dhcp.Duration)
    (num den : U64) (o : Option U64)
    (hov : o.map UScalar.val =
      match ren with
      | some (.Seconds n) => some (1000 * n.val)
      | some .Infinity => none
      | none => match d with
        | .Seconds n => some (1000 * n.val * num.val / den.val)
        | .Infinity => none)
    (hren : ren.map specDuration = ack.durationOpt code) :
    (o.map UScalar.val).map (sentAt + ·) =
      Dhcp.givenTimer sentAt ack code
        (Dhcp.defaultTimer sentAt num.val den.val (specDuration d)) := by
  unfold Dhcp.givenTimer
  rw [← hren, hov]
  cases ren with
  | none => cases d <;> simp [specDuration, Dhcp.defaultTimer]
  | some r => cases r <;> simp [specDuration]

/-- The default timer `relative_timer` computes, moved to `sentAt`. -/
private theorem default_shift (sentAt : Nat) (d : fictionet_engine_dhcp.Duration) (num den : U64)
    (o : Option U64)
    (hov : o.map UScalar.val =
      match (none : Option fictionet_engine_dhcp.Duration) with
      | some (.Seconds n) => some (1000 * n.val)
      | some .Infinity => none
      | none => match d with
        | .Seconds n => some (1000 * n.val * num.val / den.val)
        | .Infinity => none) :
    (o.map UScalar.val).map (sentAt + ·) =
      Dhcp.defaultTimer sentAt num.val den.val (specDuration d) := by
  rw [hov]; cases d <;> simp [specDuration, Dhcp.defaultTimer]

/-- The given timer of an option the ACK carries is its value, whatever the
fallback. -/
private theorem given_present (sentAt : Nat) (ack : Dhcp.Message) (code : UInt8)
    (f : Option Nat) (x : Dhcp.Duration) (hx : ack.durationOpt code = some x) :
    Dhcp.givenTimer sentAt ack code f = Dhcp.givenTimer sentAt ack code none := by
  unfold Dhcp.givenTimer; rw [hx]; cases x <;> rfl

/-- Every moment `relative_timer` computes for T1 (1/2) or T2 (7/8) is at most
1000 * 4294967295 milliseconds. -/
private theorem rel_timer_le (d : fictionet_engine_dhcp.Duration)
    (ren : Option fictionet_engine_dhcp.Duration) (num den : U64)
    (hnd : (num.val = 1 ∧ den.val = 2) ∨ (num.val = 7 ∧ den.val = 8)) (o : Option U64)
    (hov : o.map UScalar.val =
      match ren with
      | some (.Seconds n) => some (1000 * n.val)
      | some .Infinity => none
      | none => match d with
        | .Seconds n => some (1000 * n.val * num.val / den.val)
        | .Infinity => none) :
    ∀ t, o = some t → t.val ≤ 1000 * 4294967295 := by
  intro t ht
  subst ht
  cases ren with
  | none =>
    cases d with
    | Infinity => simp at hov
    | Seconds n =>
      have := u32_lt n
      simp only [Option.map_some, Option.some.injEq] at hov
      rcases hnd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hov <;> omega
  | some r =>
    cases r with
    | Infinity => simp at hov
    | Seconds n =>
      have := u32_lt n
      simp only [Option.map_some, Option.some.injEq] at hov
      omega

private theorem map_shift (base : Nat) (o : Option U64) :
    o.map (fun t => base + t.val) = (o.map UScalar.val).map (base + ·) := by
  cases o <;> rfl

/-- `lease_at_least`: a lease of `n` seconds below `min` becomes `min` seconds;
any other lease is kept. -/
def atLeast (d : fictionet_engine_dhcp.Duration) (m : U32) : fictionet_engine_dhcp.Duration :=
  match d with
  | .Seconds n => if n < m then .Seconds m else .Seconds n
  | .Infinity => .Infinity

theorem lease_at_least_spec (d : fictionet_engine_dhcp.Duration) (m : U32) :
    lease_at_least d m = ok (atLeast d m) := by
  cases d with
  | Infinity => rfl
  | Seconds n =>
    unfold lease_at_least
    by_cases h : n < m <;> simp [h, atLeast]

/-- `Client.times` always terminates when `self.request_at ≤ 2^62` (`LIMIT`).
When it returns `some t` and the ACK's lease time is at least the configured
minimum (`config.lease_seconds_min`, dhcpcd's `DHCP_MIN_LEASE`), `leaseOf
yiaddr t` satisfies `Dhcp.LeaseFrom` (its T1 and T2 the server's when in
order, else the defaults, RFC 2131 §4.4.5) and `Dhcp.LeaseTimesShould 0`; a
lease time below that minimum is raised to it, so the lease expires
`1000 * lease_seconds_min` after `self.request_at`. All timestamps stay below
`self.request_at + 1000 * 4294967295`. When it returns `none`, the ACK lacks a
lease time or a server identifier, or its `yiaddr` is not usable. -/
theorem times_spec {B M V D W S : Type _} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (yiaddr : U32) (facts : Facts) (ack : Dhcp.Message)
    (hreq : self.request_at.val ≤ 2 ^ 62)
    (hyi : UInt32.ofNat yiaddr.val = ack.yiaddr)
    (hfacts : FactsMatch facts ack) :
    ∃ r, Client.times asRef cloneB inst self yiaddr facts = ok r ∧
      match r with
      | some t =>
        ((∀ n, ack.durationOpt 51 = some (.seconds n) → self.config.lease_seconds_min.val ≤ n) →
          Dhcp.LeaseFrom self.request_at.val ack (leaseOf yiaddr t) ∧
          Dhcp.LeaseTimesShould 0 self.request_at.val ack (leaseOf yiaddr t)) ∧
        (∀ n, ack.durationOpt 51 = some (.seconds n) → n < self.config.lease_seconds_min.val →
          (leaseOf yiaddr t).expiry =
            some (self.request_at.val + 1000 * self.config.lease_seconds_min.val)) ∧
        (∀ x, t.t1 = some x → x.val ≤ self.request_at.val + 1000 * 4294967295) ∧
        (∀ x, t.t2 = some x → x.val ≤ self.request_at.val + 1000 * 4294967295) ∧
        (∀ x, t.expires = some x → x.val ≤ self.request_at.val + 1000 * 4294967295)
      | none =>
        ¬ (ack.durationOpt 51 ≠ none ∧
          (∃ sid, ack.serverId = some sid ∧ Dhcp.hostAddress sid = true) ∧
          Dhcp.usableAddress ack.yiaddr (ack.addrOpt 1) = true) := by
  obtain ⟨hsid, hlt51, hren58, hreb59, hmask1⟩ := hfacts
  unfold Client.times
  cases hlt : facts.lease_time with
  | none =>
    rw [hlt] at hlt51
    exact ⟨none, rfl, fun ⟨h, _⟩ => h hlt51.symm⟩
  | some d =>
    rw [hlt] at hlt51
    dsimp only
    obtain ⟨dur, hla, hdur⟩ : ∃ dur, lease_at_least d self.config.lease_seconds_min = ok dur ∧
        atLeast d self.config.lease_seconds_min = dur :=
      ⟨_, lease_at_least_spec d _, rfl⟩
    rw [hla, bind_ok]
    cases hsr : facts.server_id with
    | none =>
      rw [hsr] at hsid
      exact ⟨none, rfl, fun ⟨_, ⟨sid, h, _⟩, _⟩ => by rw [← hsid] at h; cases h⟩
    | some s =>
      rw [hsr] at hsid
      dsimp only
      rw [host_address_spec s, bind_ok]
      cases hh : Dhcp.hostAddress (UInt32.ofNat s.val) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨none, rfl, fun ⟨_, ⟨sid, h, hs'⟩, _⟩ => ?_⟩
        rw [← hsid] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [← h, hh] at hs'
        cases hs'
      | true =>
        simp only [↓reduceIte]
        rw [usable_spec yiaddr facts.mask, bind_ok, hyi, hmask1]
        cases hus : Dhcp.usableAddress ack.yiaddr (ack.addrOpt 1) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, fun ⟨_, _, h⟩ => h⟩
        | true =>
          simp only [↓reduceIte]
          set req := self.request_at.val with hreqdef
          obtain ⟨rel_end, hrel_end, hrel_endv⟩ := deadline_spec 0#u64 dur (by rw [U64.max_eq]; decide)
          obtain ⟨g1, hg1, hg1v⟩ := relative_timer_spec dur facts.renewal 1#u64 2#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨g2, hg2, hg2v⟩ := relative_timer_spec dur facts.rebinding 7#u64 8#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨d1, hd1, hd1v⟩ := relative_timer_spec dur none 1#u64 2#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨d2, hd2, hd2v⟩ := relative_timer_spec dur none 7#u64 8#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨r1, r2, hlts, hA, hm1, hm2, hC⟩ := lease_timers_spec g1 g2 d1 d2 rel_end
          rw [hrel_end, bind_ok, hg1, bind_ok, hg2, bind_ok, hd1, bind_ok, hd2, bind_ok, hlts,
            bind_ok]
          change ∃ r, (do
              let o4 ← after self.request_at r1
              let o5 ← after self.request_at r2
              let o6 ← after self.request_at rel_end
              ok (some ({ server := s, t1 := o4, t2 := o5, expires := o6 } : Times))) = ok r ∧ _
          -- Every relative moment is at most 1000 * 4294967295.
          have hrel_end_le : ∀ t, rel_end = some t → t.val ≤ 1000 * 4294967295 := by
            intro t ht
            rw [ht] at hrel_endv
            cases dur with
            | Infinity => simp [specDuration] at hrel_endv
            | Seconds n =>
              have := u32_lt n
              simp only [specDuration, Option.map_some, Option.some.injEq] at hrel_endv
              have h0 : (0#u64).val = 0 := rfl
              omega
          have hg1_le := rel_timer_le dur facts.renewal 1#u64 2#u64 (Or.inl ⟨rfl, rfl⟩) g1 hg1v
          have hg2_le := rel_timer_le dur facts.rebinding 7#u64 8#u64 (Or.inr ⟨rfl, rfl⟩) g2 hg2v
          have hd1_le := rel_timer_le dur none 1#u64 2#u64 (Or.inl ⟨rfl, rfl⟩) d1 hd1v
          have hd2_le := rel_timer_le dur none 7#u64 8#u64 (Or.inr ⟨rfl, rfl⟩) d2 hd2v
          have hr1_le : ∀ t, r1 = some t → t.val ≤ 1000 * 4294967295 := by
            rcases hm1 with h | h | h <;> rw [h]
            · exact hg1_le
            · exact hd1_le
            · exact hrel_end_le
          have hr2_le : ∀ t, r2 = some t → t.val ≤ 1000 * 4294967295 := by
            rcases hm2 with h | h | h <;> rw [h]
            · exact hg2_le
            · exact hd2_le
            · exact hrel_end_le
          have fits : ∀ (o : Option U64), (∀ t, o = some t → t.val ≤ 1000 * 4294967295) →
              ∀ t, o = some t → self.request_at.val + t.val ≤ U64.max := by
            intro o ho t ht
            have := ho t ht
            rw [U64.max_eq]; omega
          obtain ⟨t1, ht1, ht1v⟩ := after_spec self.request_at r1 (fits r1 hr1_le)
          obtain ⟨t2, ht2, ht2v⟩ := after_spec self.request_at r2 (fits r2 hr2_le)
          obtain ⟨te, hte, htev⟩ := after_spec self.request_at rel_end (fits rel_end hrel_end_le)
          rw [ht1, bind_ok, ht2, bind_ok, hte, bind_ok]
          rw [map_shift] at ht1v ht2v htev
          -- The spec's moments.
          have hG1 := given_shift req ack 58 dur facts.renewal 1#u64 2#u64 g1 hg1v hren58
          have hG2 := given_shift req ack 59 dur facts.rebinding 7#u64 8#u64 g2 hg2v hreb59
          have hD1 := default_shift req dur 1#u64 2#u64 d1 hd1v
          have hD2 := default_shift req dur 7#u64 8#u64 d2 hd2v
          have e1 : (1#u64).val = 1 := rfl
          have e2 : (2#u64).val = 2 := rfl
          have e7 : (7#u64).val = 7 := rfl
          have e8 : (8#u64).val = 8 := rfl
          rw [e1, e2] at hG1 hD1
          rw [e7, e8] at hG2 hD2
          have hE : (rel_end.map UScalar.val).map (req + ·) =
              match specDuration dur with
              | .seconds n => some (req + 1000 * n)
              | .infinity => none := by
            rw [hrel_endv]; cases dur <;> simp [specDuration]
          refine ⟨some { server := s, t1 := t1, t2 := t2, expires := te }, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · -- Not raised: the lease is the ACK's.
            intro hnr
            have hdd : dur = d := by
              rw [← hdur]
              unfold atLeast
              cases d with
              | Infinity => rfl
              | Seconds n =>
                have hle := hnr n.val (by rw [← hlt51]; rfl)
                have hnlt : ¬ n < self.config.lease_seconds_min := by
                  intro h; have : n.val < self.config.lease_seconds_min.val := h; omega
                simp only [hnlt, ↓reduceIte]
            have hlt51' : (some dur).map specDuration = ack.durationOpt 51 := by rw [hdd]; exact hlt51
            clear hdur hnr
            refine ⟨?_, ?_⟩
            · -- LeaseFrom
              refine ⟨hyi, hsid.symm, hus, ?_, ⟨specDuration dur, hlt51'.symm, ?_, ?_, ?_⟩, ?_⟩
              · simp only [leaseOf]
                rw [← hlt51', Option.map_some, htev, hE]
                cases dur <;> rfl
              · intro hok
                simp only [leaseOf] at hok ⊢
                rw [htev, ← hG1, ← hG2, leaseTimesOk_shift] at hok
                obtain ⟨hr1, hr2⟩ := hA hok
                refine ⟨fun x hx => ?_, fun x hx => ?_⟩
                · rw [ht1v, hr1, hG1, given_present req ack 58 _ x hx]
                · rw [ht2v, hr2, hG2, given_present req ack 59 _ x hx]
              · intro hinf
                have hdinf : dur = .Infinity := by cases dur <;> simp_all [specDuration]
                subst hdinf
                have hd1n : d1 = none := by
                  cases d1 with
                  | none => rfl
                  | some v => simp at hd1v
                have hd2n : d2 = none := by
                  cases d2 with
                  | none => rfl
                  | some v => simp at hd2v
                have hen : rel_end = none := by
                  cases rel_end with
                  | none => rfl
                  | some v => simp [specDuration] at hrel_endv
                refine ⟨fun h58 => ?_, fun h59 => ?_⟩
                · have hrn : facts.renewal = none := by
                    cases h : facts.renewal with
                    | none => rfl
                    | some r => rw [h] at hren58; rw [h58] at hren58; cases hren58
                  have hg1n : g1 = none := by
                    rw [hrn] at hg1v
                    cases g1 with
                    | none => rfl
                    | some v => simp at hg1v
                  have hr1n : r1 = none := by
                    rcases hm1 with h | h | h <;> rw [h] <;> assumption
                  simp only [leaseOf]
                  rw [ht1v, hr1n]; rfl
                · have hrn : facts.rebinding = none := by
                    cases h : facts.rebinding with
                    | none => rfl
                    | some r => rw [h] at hreb59; rw [h59] at hreb59; cases hreb59
                  have hg2n : g2 = none := by
                    rw [hrn] at hg2v
                    cases g2 with
                    | none => rfl
                    | some v => simp at hg2v
                  have hr2n : r2 = none := by
                    rcases hm2 with h | h | h <;> rw [h] <;> assumption
                  simp only [leaseOf]
                  rw [ht2v, hr2n]; rfl
              · simp only [leaseOf]
                rw [ht1v, ht2v, htev, ← hD1, ← hD2, leaseTimesOk_shift, leaseTimesOk_shift]
                rcases hC with hok | ⟨hno, he1, he2⟩
                · exact Or.inl hok
                · exact Or.inr ⟨hno, by rw [he1], by rw [he2]⟩
              · simpa [leaseOf] using hh
            · -- LeaseTimesShould 0
              unfold Dhcp.LeaseTimesShould
              rw [← hlt51']
              cases dur with
              | Infinity => trivial
              | Seconds n =>
                simp only [Option.map_some, specDuration]
                intro hok
                have hokr : Dhcp.LeaseTimesOk (g1.map UScalar.val) (g2.map UScalar.val)
                    (rel_end.map UScalar.val) := by
                  rw [← leaseTimesOk_shift req, hG1, hG2, hE]
                  exact hok
                obtain ⟨hr1, hr2⟩ := hA hokr
                simp only [leaseOf]
                rw [ht1v, ht2v, hr1, hr2]
                have hG1' := hG1
                have hG2' := hG2
                simp only [Option.map_map] at hG1' hG2' ⊢
                rw [hG1', hG2']
                have hok' := hok
                unfold Dhcp.givenTimer at hok' ⊢
                rw [← hren58, ← hreb59] at hok' ⊢
                constructor
                · cases hr : facts.renewal with
                  | none =>
                    refine ⟨req + 1000 * n.val * 1 / 2, ?_, ?_, ?_⟩ <;>
                      simp [Dhcp.defaultTimer, specDuration]
                  | some r =>
                    cases r with
                    | Infinity =>
                      rw [hr] at hok'
                      simp [specDuration, Dhcp.LeaseTimesOk, Dhcp.ltT] at hok'
                    | Seconds x =>
                      refine ⟨req + 1000 * x.val, ?_, ?_, ?_⟩ <;> simp [specDuration]
                · cases hr : facts.rebinding with
                  | none =>
                    refine ⟨req + 1000 * n.val * 7 / 8, ?_, ?_, ?_⟩ <;>
                      simp [Dhcp.defaultTimer, specDuration]
                  | some r =>
                    cases r with
                    | Infinity =>
                      rw [hr] at hok'
                      simp [specDuration, Dhcp.LeaseTimesOk, Dhcp.ltT] at hok'
                    | Seconds x =>
                      refine ⟨req + 1000 * x.val, ?_, ?_, ?_⟩ <;> simp [specDuration]
          · -- Raised: the lease runs for the minimum.
            intro n hn hlo
            rw [← hlt51] at hn
            cases d with
            | Infinity => cases hn
            | Seconds n' =>
              simp only [Option.map_some, specDuration, Option.some.injEq, Dhcp.Duration.seconds.injEq]
                at hn
              have hlt' : n' < self.config.lease_seconds_min := by
                show n'.val < _; omega
              simp only [atLeast, hlt', ↓reduceIte] at hdur
              subst hdur
              simp only [leaseOf]
              rw [htev, hE]
              rfl
          · intro x hx
            have hm : t1.map UScalar.val = some x.val := by simp only at hx; rw [hx]; rfl
            rw [ht1v] at hm
            cases hr : r1 with
            | none => rw [hr] at hm; cases hm
            | some y =>
              rw [hr] at hm
              simp only [Option.map_some, Option.some.injEq] at hm
              have := hr1_le y hr; omega
          · intro x hx
            have hm : t2.map UScalar.val = some x.val := by simp only at hx; rw [hx]; rfl
            rw [ht2v] at hm
            cases hr : r2 with
            | none => rw [hr] at hm; cases hm
            | some y =>
              rw [hr] at hm
              simp only [Option.map_some, Option.some.injEq] at hm
              have := hr2_le y hr; omega
          · intro x hx
            have hm : te.map UScalar.val = some x.val := by simp only at hx; rw [hx]; rfl
            rw [htev] at hm
            cases hr : rel_end with
            | none => rw [hr] at hm; cases hm
            | some y =>
              rw [hr] at hm
              simp only [Option.map_some, Option.some.injEq] at hm
              have := hrel_end_le y hr; omega

/-- Completeness companion to `times_spec`: when `Client.times` returns `none`, no
`Dhcp.Lease` satisfies `Dhcp.LeaseFrom`: the ACK lacks a lease time or a server
identifier, or its `yiaddr` is not usable. -/
theorem times_none_no_lease {B M V D W S : Type _} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (yiaddr : U32) (facts : Facts) (ack : Dhcp.Message)
    (hreq : self.request_at.val ≤ 2 ^ 62)
    (hyi : UInt32.ofNat yiaddr.val = ack.yiaddr)
    (hfacts : FactsMatch facts ack)
    (hnone : Client.times asRef cloneB inst self yiaddr facts = ok none) :
    ¬ ∃ l, Dhcp.LeaseFrom self.request_at.val ack l := by
  obtain ⟨r, hr, hspec⟩ := times_spec asRef cloneB inst self yiaddr facts ack hreq hyi hfacts
  rw [hnone, Result.ok.injEq] at hr
  subst hr
  rintro ⟨l, hl⟩
  obtain ⟨-, hsid, hus, hexp, -, hhost⟩ := hl
  apply hspec
  refine ⟨fun h => ?_, ⟨l.server, hsid, hhost⟩, hus⟩
  rw [h] at hexp
  exact hexp

/-! ## 7. Lease timer fuzzing (`Client.fuzz`) -/

private theorem draw_spec {E : Type _} (entInst : Entropy E) (entropy : E)
    (index upper : U64) (hbounded : ∃ x, entInst.bounded entropy index upper = ok x) :
    ∃ r, draw entInst entropy index upper = ok r ∧ r.val ≤ upper.val := by
  unfold draw
  obtain ⟨x, hx⟩ := hbounded
  rw [hx, bind_ok]
  by_cases hgt : x > upper
  · exact ⟨upper, by simp [hgt], Nat.le_refl _⟩
  · have hle : x.val ≤ upper.val := by
      change ¬ (upper.val < x.val) at hgt; omega
    exact ⟨x, by simp [hgt], hle⟩

/-- `Client.fuzz` always terminates when `Entropy.bounded` succeeds and `times` obeys
`Dhcp.LeaseTimesOk`. It preserves `server`, `expires`, `Dhcp.LeaseTimesOk`, and any
explicitly supplied T1/T2 timers, while shifting default T1/T2 forward by at most
`min (t2 - t1) (expires - t2) / 4`. -/
theorem fuzz_spec {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B) (inst : Memory M V D W S)
    (entInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (facts : Facts) (times : Times)
    (hbounded : ∀ u, ∃ x, entInst.bounded entropy self.entropy_index u = ok x)
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val)) :
    ∃ fuzzed, Client.fuzz asRef cloneB inst entInst self entropy facts times = ok fuzzed ∧
      fuzzed.server = times.server ∧
      fuzzed.expires = times.expires ∧
      Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
        (fuzzed.expires.map UScalar.val) ∧
      (facts.renewal ≠ none → fuzzed.t1 = times.t1) ∧
      (facts.rebinding ≠ none → fuzzed.t2 = times.t2) ∧
      (∀ a b c, times.t1 = some a → times.t2 = some b → times.expires = some c →
        let radius := min (b.val - a.val) (c.val - b.val) / 4
        ∃ a' b', fuzzed.t1 = some a' ∧ fuzzed.t2 = some b' ∧
          a.val ≤ a'.val ∧ a'.val ≤ a.val + radius ∧
          b.val ≤ b'.val ∧ b'.val ≤ b.val + radius) := by
  unfold Client.fuzz
  cases ht1 : times.t1 with
  | none =>
    refine ⟨times, rfl, rfl, rfl, hok, fun _ => ht1, fun _ => rfl,
      fun _ _ _ h => by cases h⟩
  | some a =>
    cases ht2 : times.t2 with
    | none =>
      refine ⟨times, rfl, rfl, rfl, hok, fun _ => ht1, fun _ => ht2,
        fun _ _ _ _ h => by cases h⟩
    | some b =>
      cases hexp : times.expires with
      | none =>
        refine ⟨times, rfl, rfl, hexp, hok, fun _ => ht1, fun _ => ht2,
          fun _ _ _ _ _ h => by cases h⟩
      | some c =>
        have habc : a.val < b.val ∧ b.val < c.val := by
          rw [ht1, ht2, hexp] at hok
          unfold Dhcp.LeaseTimesOk at hok
          rcases hok with ⟨h12, h23⟩ | ⟨hnone, _, _⟩
          · simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq] at h12 h23
            exact ⟨h12, h23⟩
          · simp at hnone
        obtain ⟨hab, hbc⟩ := habc
        have hba : b >= a := by change a.val ≤ b.val; omega
        have hcb : c >= b := by change b.val ≤ c.val; omega
        simp only [hba, hcb, ↓reduceIte]
        obtain ⟨first, hfirst, hfirstv⟩ := Library.ok_of_spec
          (U64.sub_spec (x := b) (y := a) (by scalar_tac))
        obtain ⟨second, hsecond, hsecondv⟩ := Library.ok_of_spec
          (U64.sub_spec (x := c) (y := b) (by scalar_tac))
        rw [hfirst, bind_ok, hsecond, bind_ok]
        have hfirstv' : first.val = b.val - a.val := by omega
        have hsecondv' : second.val = c.val - b.val := by omega
        set smaller : U64 := if first <= second then first else second
        have hsmaller_bind :
            (if first <= second then ok first else ok second) = ok smaller := by
          by_cases h : first <= second <;> simp [smaller, h]
        have hsmallerv : smaller.val = min (b.val - a.val) (c.val - b.val) := by
          by_cases h : first <= second
          · have hle : first.val ≤ second.val := h
            simp only [smaller, h, ↓reduceIte]; omega
          · have hgt : second.val < first.val := by
              change ¬ (first.val ≤ second.val) at h; omega
            simp only [smaller, h, ↓reduceIte]; omega
        rw [hsmaller_bind, bind_ok]
        obtain ⟨radius, hradius, hradiusv⟩ := Library.ok_of_spec
          (U64.div_spec (x := smaller) (y := 4#u64) (by scalar_tac))
        have hradiusv' : radius.val = min (b.val - a.val) (c.val - b.val) / 4 := by
          simpa [hsmallerv] using hradiusv
        rw [hradius, bind_ok]
        have hfuzz_ex :
            ∃ f : U64,
              (if radius = 0#u64 then ok 0#u64
               else do let i ← radius - 1#u64; draw entInst entropy self.entropy_index i) = ok f ∧
              f.val ≤ radius.val ∧
              f.val < min (b.val - a.val) (c.val - b.val) := by
          by_cases hr0 : radius = 0#u64
          · refine ⟨0#u64, by simp [hr0], by simp, ?_⟩
            have h0v : (0#u64).val = 0 := rfl
            omega
          · have hrpos : 0 < radius.val := by
              have : radius.val ≠ 0 := fun h => hr0 ((u64_eq_iff _ _).mpr h)
              omega
            obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
              (U64.sub_spec (x := radius) (y := 1#u64) (by scalar_tac))
            have hiv' : i.val = radius.val - 1 := by simpa using hiv.1
            obtain ⟨f, hf, hfv⟩ := draw_spec entInst entropy self.entropy_index i (hbounded i)
            refine ⟨f, by simp [hr0, hi, hf], by omega, by omega⟩
        obtain ⟨f, hf, hfle, hflt⟩ := hfuzz_ex
        rw [hf, bind_ok]
        have hcmax : c.val ≤ U64.max := by have := u64_lt c; rw [U64.max_eq]; omega
        have ha_add : a.val + f.val ≤ U64.max := by omega
        have hb_add : b.val + f.val ≤ U64.max := by omega
        have hstep : ∀ (a' : U64) (ren : Option fictionet_engine_dhcp.Duration),
            (ren ≠ none → a' = a) →
            a.val ≤ a'.val → a'.val ≤ a.val + f.val →
            ∃ (fuzzed : Times),
              (match facts.rebinding with
               | none => do
                 let new_t2 ← b + f
                 ok ({ server := times.server, t1 := some a', t2 := some new_t2, expires := some c } : Times)
               | some _ => ok ({ server := times.server, t1 := some a', t2 := some b, expires := some c } : Times)) = ok fuzzed ∧
              fuzzed.server = times.server ∧
              fuzzed.expires = some c ∧
              Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
                (fuzzed.expires.map UScalar.val) ∧
              (ren ≠ none → fuzzed.t1 = some a) ∧
              (facts.rebinding ≠ none → fuzzed.t2 = some b) ∧
              (∀ (a0 b0 c0 : U64), some a = some a0 → some b = some b0 → some c = some c0 →
                let radius := min (b0.val - a0.val) (c0.val - b0.val) / 4
                ∃ (a'' b'' : U64), fuzzed.t1 = some a'' ∧ fuzzed.t2 = some b'' ∧
                  a0.val ≤ a''.val ∧ a''.val ≤ a0.val + radius ∧
                  b0.val ≤ b''.val ∧ b''.val ≤ b0.val + radius) := by
          intro a' ren ha'some ha'lo ha'hi
          cases hreb : facts.rebinding with
          | none =>
            obtain ⟨b', hb', hb'v⟩ := Library.ok_of_spec
              (U64.add_spec (x := b) (y := f) (by scalar_tac))
            rw [hb', bind_ok]
            refine ⟨{ server := times.server, t1 := some a', t2 := some b', expires := some c },
              rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · left
              simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]
              omega
            · intro hne; rw [ha'some hne]
            · intro hne; exact absurd rfl hne
            · intro a0 b0 c0 ha0 hb0 hc0
              rw [Option.some.injEq] at ha0 hb0 hc0
              subst ha0 hb0 hc0
              exact ⟨a', b', rfl, rfl, ha'lo, by omega, by omega, by omega⟩
          | some _ =>
            refine ⟨{ server := times.server, t1 := some a', t2 := some b, expires := some c },
              rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · left
              simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]
              omega
            · intro hne; rw [ha'some hne]
            · intro _; rfl
            · intro a0 b0 c0 ha0 hb0 hc0
              rw [Option.some.injEq] at ha0 hb0 hc0
              subst ha0 hb0 hc0
              exact ⟨a', b, rfl, rfl, ha'lo, by omega, Nat.le_refl _, by omega⟩
        cases hren : facts.renewal with
        | none =>
          obtain ⟨a', ha', ha'v⟩ := Library.ok_of_spec
            (U64.add_spec (x := a) (y := f) (by scalar_tac))
          dsimp only
          rw [ha', bind_ok]
          exact hstep a' none (fun h => absurd rfl h) (by omega) (by omega)
        | some v =>
          dsimp only
          rw [bind_ok]
          exact hstep a (some v) (fun _ => rfl) (Nat.le_refl _) (by omega)

/-- End-to-end lease preservation for `Client.fuzz`: given a `Times` produced for `ack`
that satisfies `Dhcp.LeaseFrom` and `Dhcp.LeaseTimesShould 0`, with its timers in order,
`Client.fuzz` preserves `Dhcp.LeaseFrom` and `Dhcp.LeaseTimesOk`, and achieves
`Dhcp.LeaseTimesShould` within `radius := min (t2 - t1) (expires - t2) / 4`. -/
theorem fuzz_lease_spec {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B) (inst : Memory M V D W S)
    (entInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (yiaddr : U32) (facts : Facts) (times : Times) (sentAt : Nat) (ack : Dhcp.Message)
    (hbounded : ∀ u, ∃ x, entInst.bounded entropy self.entropy_index u = ok x)
    (hfacts : FactsMatch facts ack)
    (hfrom : Dhcp.LeaseFrom sentAt ack (leaseOf yiaddr times))
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val))
    (hshould0 : Dhcp.LeaseTimesShould 0 sentAt ack (leaseOf yiaddr times)) :
    let radius := match times.t1, times.t2, times.expires with
      | some a, some b, some c => min (b.val - a.val) (c.val - b.val) / 4
      | _, _, _ => 0
    ∃ fuzzed, Client.fuzz asRef cloneB inst entInst self entropy facts times = ok fuzzed ∧
      Dhcp.LeaseFrom sentAt ack (leaseOf yiaddr fuzzed) ∧
      Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
        (fuzzed.expires.map UScalar.val) ∧
      Dhcp.LeaseTimesShould radius sentAt ack (leaseOf yiaddr fuzzed) := by
  obtain ⟨_, _, hren58, hreb59, _⟩ := hfacts
  obtain ⟨haddr, hsid, hus, hexp, ⟨d, hd, hA, hB, -⟩, hhost⟩ := hfrom
  obtain ⟨fuzzed, hfz, hsrv, hfexp, hfok, hft1, hft2, hbounds⟩ :=
    fuzz_spec asRef cloneB inst entInst self entropy facts times hbounded hok
  have hsame_inf : times.expires = none → fuzzed = times := by
    intro hnil
    unfold Client.fuzz at hfz
    cases ht1 : times.t1 <;> cases ht2 : times.t2 <;>
      simp [ht1, ht2, hnil] at hfz <;> exact hfz.symm
  refine ⟨fuzzed, hfz, ?_, hfok, ?_⟩
  · -- LeaseFrom
    refine ⟨haddr, by simpa [leaseOf, hsrv] using hsid, hus, ?_, ⟨d, hd, ?_, ?_, Or.inl hfok⟩,
      by simpa [leaseOf, hsrv] using hhost⟩
    · simpa [leaseOf, hfexp] using hexp
    · intro hin
      have hin' : Dhcp.LeaseTimesOk
          (Dhcp.givenTimer sentAt ack 58 (Dhcp.defaultTimer sentAt 1 2 d))
          (Dhcp.givenTimer sentAt ack 59 (Dhcp.defaultTimer sentAt 7 8 d))
          (leaseOf yiaddr times).expiry := by
        simpa [leaseOf, hfexp] using hin
      obtain ⟨h1, h2⟩ := hA hin'
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hne : facts.renewal ≠ none := by
          intro h; rw [h] at hren58; rw [hx] at hren58; cases hren58
        simpa [leaseOf, hft1 hne] using h1 x hx
      · have hne : facts.rebinding ≠ none := by
          intro h; rw [h] at hreb59; rw [hx] at hreb59; cases hreb59
        simpa [leaseOf, hft2 hne] using h2 x hx
    · intro hinf
      subst hinf
      rw [hd] at hexp
      have hnil : times.expires = none := by
        simp only [leaseOf] at hexp; cases h : times.expires <;> simp_all
      rw [hsame_inf hnil]
      exact hB rfl
  · -- LeaseTimesShould
    unfold Dhcp.LeaseTimesShould at hshould0 ⊢
    rw [hd] at hshould0 hexp ⊢
    cases d with
    | infinity => trivial
    | seconds n =>
      intro hin
      obtain ⟨⟨x1, hx1, h1lo, h1hi⟩, ⟨x2, hx2, h2lo, h2hi⟩⟩ := hshould0 hin
      cases hta : times.t1 with
      | none => simp [leaseOf, hta] at hx1
      | some a =>
        cases htb : times.t2 with
        | none => simp [leaseOf, htb] at hx2
        | some b =>
          cases htc : times.expires with
          | none => simp [leaseOf, htc] at hexp
          | some c =>
            simp only [leaseOf, hta, Option.map_some, Option.some.injEq] at hx1
            simp only [leaseOf, htb, Option.map_some, Option.some.injEq] at hx2
            obtain ⟨a', b', ha', hb', hal, hah, hbl, hbh⟩ := hbounds a b c hta htb htc
            dsimp only
            refine ⟨⟨a'.val, by simp [leaseOf, ha'], by omega, by omega⟩,
              ⟨b'.val, by simp [leaseOf, hb'], by omega, by omega⟩⟩

end DhcpEngineValues
