import QuicPacketRoundTrip

/-!
# A long header packet a sender protects is the packet a receiver decodes

`QuicPacketRoundTrip` proves the round trip for 1-RTT packets. This file
proves it for the long header packets that carry a Packet Number: Initial,
0-RTT and Handshake (RFC 9000 17.2.2 to 17.2.4).

* `pnOffset_long`: the Packet Number offset a receiver reads from the
  protected packet (RFC 9001 5.4.2, `PnOffsetOf`) is the offset of the
  sender's unprotected image (`PacketImage`): header protection changes only
  the low bits of the first byte and the Packet Number field, and every byte
  the offset is read from lies between them.
* `long_decoded`: a receiver that holds the key generation the sender used
  and reconstructs the sender's packet number decodes the sender's packet
  and plaintext, for any header protection primitives and any packet
  protection function.
-/

namespace QuicSpec.LongRoundTrip

open QuicSpec QuicSpec.HeaderProtection QuicSpec.PacketWire QuicSpec.PacketRoundTrip

/-- RFC 9001 5.4.1: header protection keeps every byte after the first and
before the Packet Number field. -/
theorem hpApply_middle (mask : Bytes) {pnOff : Nat} (b0 : UInt8) (mid rest : Bytes)
    (len : mid.length + 1 = pnOff) :
    ∃ b0' rest', rest'.length = rest.length ∧
      hpApply mask pnOff (b0 :: (mid ++ rest)) = b0' :: (mid ++ rest') := by
  have hl := length_hpApply mask pnOff (b0 :: (mid ++ rest))
  generalize hw : hpApply mask pnOff (b0 :: (mid ++ rest)) = w at hl
  cases w with
  | nil => simp at hl
  | cons b0' tail =>
    refine ⟨b0', tail.drop mid.length, ?_, ?_⟩
    · simp only [List.length_cons, List.length_append] at hl
      simp only [List.length_drop]
      omega
    · congr 1
      apply List.ext_getElem?
      intro i
      by_cases hi : i < mid.length
      · have e := getElem?_hpApply mask pnOff (b0 :: (mid ++ rest)) (i := i + 1) (by omega)
          (.inl (by omega))
        rw [hw] at e
        simp only [List.getElem?_cons_succ] at e
        rw [e, List.getElem?_append_left hi, List.getElem?_append_left hi]
      · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
        congr 1
        omega

/-- A long header image is the same whatever the receiver's connection ID
length: only the short header reads it (17.3.1). -/
theorem image_cidLen_long {a b : Nat} {p : Packet} {bs : Bytes} {o : Nat}
    (np : ¬ ∃ spin r kp dcid pnLen pn payload, p = .oneRtt spin r kp dcid pnLen pn payload)
    (h : PacketImage a p bs o) : PacketImage b p bs o := by
  cases p with
  | oneRtt spin r kp dcid pnLen pn payload => exact absurd ⟨_, _, _, _, _, _, _, rfl⟩ np
  | _ => exact h

theorem ofWire_wire (v : Version) : Version.ofWire? v.wire = some v := by
  cases v <;> rfl

theorem ofBits_bits (v : Version) (t : LongType) : LongType.ofBits v (t.bits v) = t := by
  cases v <;> cases t <;> rfl

/-- The first byte of a long header with a Packet Number carries the Long
Packet Type in bits 4 and 5. -/
theorem longByte0_type {v : Version} {t : LongType} {r pnLen : Nat} (hr : r < 4) (h1 : 1 ≤ pnLen)
    (h4 : pnLen ≤ 4) : (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1)) / 16 % 4 = t.bits v := by
  have := bits_lt v t
  omega

/-- The protected form of a long header image with a Packet Number: the
receiver reads the Packet Number offset of the image from it. -/
theorem pnOffset_longPn (mask : Bytes) (cidLen : Nat) {v : Version} {t : LongType} {r : Nat}
    {dcid scid ts : Bytes} {pnLen pn : Nat} {payload img : Bytes} {pnOff : Nat}
    (h : LongPnImage v t r dcid scid ts pnLen pn payload img pnOff) (nr : t ≠ .retry)
    (tok : if t = .initial then
        ∃ tl tlen token, VarintEnc tlen tl ∧ token.length = tlen ∧ ts = tl ++ token
      else ts = []) :
    PnOffsetOf cidLen (hpApply mask pnOff img) pnOff := by
  obtain ⟨b0lt, hr, h1, h4, -, hd, hs, lenEnc, henc, himg, hoff⟩ := longPn_shape h
  set b0 := 0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1) with hb0
  have shape : img = UInt8.ofNat b0 ::
      ((beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++ dcid ++ [UInt8.ofNat scid.length] ++ scid ++
        ts ++ lenEnc) ++ (beBytes pnLen pn ++ payload)) := by
    rw [himg]
    simp only [longBytes, List.append_assoc, List.cons_append, List.nil_append]
  have offEq : pnOff = 7 + dcid.length + scid.length + ts.length + lenEnc.length := by
    rw [hoff]
    simp only [longBytes, List.length_append, List.length_cons, List.length_nil, length_beBytes]
    omega
  obtain ⟨b0', rest', -, hw⟩ := hpApply_middle mask (UInt8.ofNat b0)
    (beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++ dcid ++ [UInt8.ofNat scid.length] ++ scid ++
      ts ++ lenEnc) (beBytes pnLen pn ++ payload) (pnOff := pnOff) (by
        simp only [List.length_append, List.length_cons, List.length_nil, length_beBytes]
        omega)
  rw [← shape] at hw
  have pos : 0 < pnOff := by omega
  have imgLong : IsLong img := by
    rw [shape]
    unfold IsLong byte0
    simp only [List.headD_cons]
    rw [toNat_ofNat_lt b0lt]
    have := bits_lt v t
    omega
  have byte : byte0 (hpApply mask pnOff img) / 16 % 4 = t.bits v := by
    rw [longType_hpApply mask pnOff img pos imgLong, shape]
    unfold byte0
    simp only [List.headD_cons]
    rw [toNat_ofNat_lt b0lt]
    exact longByte0_type hr h1 h4
  have ver : longVersion (hpApply mask pnOff img) = v.wire := by
    rw [hw]
    unfold longVersion
    simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), beNat_beBytes,
      Nat.mod_eq_of_lt (by have := wire_lt v; simpa using this)]
  refine .inr ⟨v, dcid, scid, ts ++ lenEnc ++ rest', ts, lenEnc, pnLen + payload.length, rest',
    (isLong_hpApply mask pnOff img pos).mpr imgLong, by rw [ver, ofWire_wire], ?_, ?_, ?_, rfl,
    henc, ?_⟩
  · rw [byte, ofBits_bits]
    exact nr
  · refine ⟨b0', ?_, by omega, by omega, wire_lt v⟩
    rw [hw]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [byte, ofBits_bits]
    exact tok
  · rw [offEq]
    simp only [pnOffsetLong]
    omega

/-- RFC 9001 5.4.2: for an Initial, 0-RTT or Handshake packet, the Packet
Number offset a receiver reads from the protected packet is the offset of
the sender's unprotected image. -/
theorem pnOffset_long (mask : Bytes) (cidLen : Nat) {a : Nat} {p : Packet} {img : Bytes}
    {pnOff : Nat} {t : PacketType} (h : PacketImage a p img pnOff) (pt : p.packetType? = some t)
    (nt : t ≠ .oneRtt) : PnOffsetOf cidLen (hpApply mask pnOff img) pnOff := by
  cases p with
  | initial v r dcid scid token pnLen pn payload =>
    obtain ⟨tl, enc, h⟩ := h
    exact pnOffset_longPn mask cidLen h (by decide) (by simp; exact ⟨tl, token, enc, rfl⟩)
  | zeroRtt v r dcid scid pnLen pn payload =>
    exact pnOffset_longPn mask cidLen h (by decide) (by simp)
  | handshake v r dcid scid pnLen pn payload =>
    exact pnOffset_longPn mask cidLen h (by decide) (by simp)
  | oneRtt => simp [Packet.packetType?] at pt; exact absurd pt.symm nt
  | versionNegotiation => simp [Packet.packetType?] at pt
  | retry => simp [Packet.packetType?] at pt

/-- RFC 9000 12.3, 17.2.2 to 17.2.4, RFC 9001 5.3, 5.4: an Initial, 0-RTT
or Handshake packet a sender protects is decoded by a receiver that holds
the key generation the sender used and whose packet number reconstruction
gives the sender's full packet number: the receiver gets the sender's packet
and the plaintext the sender authenticated, and that plaintext is the
encoding of the frames the sender checked. The keys are those of the
packet's own version (RFC 9369 3.3.1), whatever version the receiver
negotiated, and the receiver's connection ID length plays no part. -/
theorem long_decoded {c : PacketSendCtx} {fc : SendCtx} {ss : SendState} {P : HpPrims}
    {hpKey : HpKeys} {aead : AeadOpen} {p : Packet} {full gen : Nat} {frames : List Frame}
    {wire : Bytes} {rc : RecvConn}
    (send : ProtectedPacketSendOk c fc ss P hpKey aead p full gen frames wire)
    (long : fc.pt ≠ .oneRtt)
    (keys : KeyGenAllowed rc p fc.pt gen)
    (pn : PnDecode (rc.expected fc.pt.space) p.pnLen p.truncPn full) :
    ∃ plain, PayloadSendOk fc ss frames plain ∧
      Decoded rc P c.suite hpKey aead wire p fc.pt full gen (some plain) := by
  obtain ⟨-, ptype, -, -, -, psend, -, -, -, -, plain, image, pnOff, payloadOk, img, opens, prot⟩ := send
  have hlt : full < 2 ^ 62 := by
    have := (psend.2.2.1 fc.pt ptype).1
    simp only [pnMax] at this
    omega
  have np : ¬ ∃ spin r kp dcid pnLen pn payload, p = .oneRtt spin r kp dcid pnLen pn payload := by
    rintro ⟨_, _, _, _, _, _, _, rfl⟩
    simp [Packet.packetType?] at ptype
    exact long ptype.symm
  have kv : p.keyVersion rc.negotiatedVersion = p.keyVersion c.negotiatedVersion := by
    cases p with
    | oneRtt => exact absurd ⟨_, _, _, _, _, _, _, rfl⟩ np
    | versionNegotiation => simp [Packet.packetType?] at ptype
    | retry => simp [Packet.packetType?] at ptype
    | _ => rfl
  have pos : 0 < pnOff := by
    rcases pnOffset_long [] rc.cidLen img ptype long with ⟨-, h⟩ | ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h⟩
    · omega
    · simp only [pnOffsetLong] at h
      omega
  obtain ⟨klen, sample, hwire⟩ := prot
  refine ⟨plain, payloadOk, ?_⟩
  have unprot := hpUnprotect_of_protected (P := P) (pt := fc.pt) (suite := c.suite)
    ⟨klen, sample, hwire⟩ pos
  refine ⟨by rw [kv]; exact klen, pnOff, ?_, ?_, ?_, ptype, pn, hlt, keys, ?_⟩
  · rw [hwire]
    exact pnOffset_long _ rc.cidLen img ptype long
  · unfold SampleComplete
    rw [hwire, length_hpApply]
    exact sample
  · rw [kv, unprot]
    exact image_cidLen_long np img
  · rw [kv, unprot]
    exact opens

#print axioms pnOffset_long
#print axioms long_decoded

end QuicSpec.LongRoundTrip
