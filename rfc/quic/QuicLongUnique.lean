import QuicLongRoundTrip

/-!
# A long header packet on the wire has one reading

`QuicPacketRoundTrip.short_decoded_unique` proves that the bytes of a short
header packet have one reading. This file proves the same for long headers
(RFC 9000 17.2; RFC 9001 5.4): the bytes of a long header packet have one
reading as a packet, packet type, full packet number and, for a key
generation, one result of removing packet protection (`long_decoded_unique`).

* `pnOffset_long_unique`: the Packet Number offset a receiver reads from a
  long header (RFC 9001 5.4.2) is fixed by the bytes: the Version, the two
  connection IDs after their lengths, the Token Length and Token of an
  Initial and the Length field each have one reading.
* `hpRemove_keeps`: removing header protection keeps the Long Packet Type
  bits and the Version field, so the version and packet type, and with them
  the keys, are fixed by the bytes on the wire.
-/

namespace QuicSpec.LongUnique

open QuicSpec QuicSpec.HeaderProtection QuicSpec.PacketWire QuicSpec.PacketRoundTrip
  QuicSpec.LongRoundTrip

/-! ## The Packet Number offset -/

/-- 17.2: the bytes before the type-specific fields of a long header have
one reading. -/
theorem longPrefix_unique {wire after after' d d' s s' : Bytes} {w w' : Nat}
    (h : LongPrefix wire w d s after) (h' : LongPrefix wire w' d' s' after') :
    w = w' ∧ d = d' ∧ s = s' ∧ after = after' := by
  obtain ⟨b0, rfl, hd, hs, hw⟩ := h
  obtain ⟨b0', e0, hd', hs', hw'⟩ := h'
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at e0
  obtain ⟨-, e1⟩ := e0
  obtain ⟨ev, e2⟩ := append_inj_len (a := beBytes 4 w) (b := beBytes 4 w') e1 (by simp)
  have pw : (2 : Nat) ^ 32 = 256 ^ 4 := by decide
  have wv := beBytes_inj (by rw [← pw]; exact hw) (by rw [← pw]; exact hw') ev
  obtain ⟨rfl, e3⟩ := lenPrefixed_inj (by omega) (by omega) e2
  obtain ⟨rfl, rfl⟩ := lenPrefixed_inj (by omega) (by omega) e3
  exact ⟨wv, rfl, rfl, rfl⟩

/-- RFC 9001 5.4.2: the Packet Number offset of a long header is fixed by the
bytes. -/
theorem pnOffset_long_unique {cidLen : Nat} {wire : Bytes} {o o' : Nat} (long : IsLong wire)
    (h : PnOffsetOf cidLen wire o) (h' : PnOffsetOf cidLen wire o') : o = o' := by
  rcases h with ⟨short, -⟩ | ⟨v, d, s, after, tok, lenEnc, len, rest, -, hv, -, pre, htok, hafter, henc, rfl⟩
  · exact absurd long short
  rcases h' with ⟨short, -⟩ | ⟨v', d', s', after', tok', lenEnc', len', rest', -, hv', -, pre', htok', hafter',
    henc', rfl⟩
  · exact absurd long short
  rw [hv] at hv'
  obtain rfl := Option.some.inj hv'
  obtain ⟨-, rfl, rfl, rfl⟩ := longPrefix_unique pre pre'
  have tl : tok = tok' ∧ lenEnc = lenEnc' := by
    rw [hafter] at hafter'
    simp only [List.append_assoc] at hafter'
    split at htok
    · rename_i isInit
      simp only [isInit, ↓reduceIte] at htok'
      obtain ⟨tl, tlen, token, enc, tlenEq, rfl⟩ := htok
      obtain ⟨tl', tlen', token', enc', tlenEq', rfl⟩ := htok'
      simp only [List.append_assoc] at hafter'
      obtain ⟨rfl, rfl, r1⟩ := varint_front enc enc' hafter'
      obtain ⟨rfl, r2⟩ := append_inj_len (a := token) (b := token') r1 (by rw [tlenEq, tlenEq'])
      obtain ⟨-, rfl, -⟩ := varint_front henc henc' r2
      exact ⟨rfl, rfl⟩
    · rename_i notInit
      simp only [notInit, ↓reduceIte] at htok'
      subst htok htok'
      obtain ⟨-, rfl, -⟩ := varint_front henc henc' hafter'
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := tl
  rfl

/-! ## What removing header protection keeps -/

/-- 17.2, RFC 9001 5.4.1: removing header protection from a long header keeps
the Long Packet Type bits of the first byte. -/
theorem longType_hpRemove (mask : Bytes) (pnOff : Nat) (wire : Bytes) (h : 0 < pnOff)
    (long : IsLong wire) : byte0 (hpRemove mask pnOff wire) / 16 = byte0 wire / 16 := by
  cases wire with
  | nil => simp [IsLong, byte0] at long
  | cons b rest =>
    have hb : (b &&& 0x80 == 0x80) = true := by
      simp only [IsLong, byte0, List.headD_cons] at long
      have : b.toNat / 2 ^ 7 = (b &&& 0x80).toNat / 2 ^ 7 :=
        div_and (fun j h1 h2 => by obtain rfl : j = 7 := (by omega); decide)
      have hlt : (b &&& 0x80).toNat ≤ 128 := by
        rw [UInt8.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
      have h128 : (b &&& 0x80).toNat = 128 := by
        simp only [show (2 : Nat) ^ 7 = 128 by rfl] at this; omega
      simp only [beq_iff_eq]
      exact UInt8.toNat_inj.mp h128
    have head : (hpRemove mask pnOff (b :: rest)).headD 0 = b ^^^ (mask.getD 0 0 &&& hpByte0Mask true) := by
      unfold hpRemove
      simp only [List.headD_cons]
      rw [headD_xorAt_pos _ _ _ h, headD_xorAt_zero _ _ (by simp), hb]
      rfl
    unfold byte0
    rw [head]
    exact toNat_div_of_and (k := 4) (byte0Mask_long_high _ _) f0_bits

/-- RFC 9001 5.4.1: removing header protection changes only the first byte
and the bytes from the Packet Number offset on. -/
theorem getElem?_hpRemove (mask : Bytes) (pnOff : Nat) (wire : Bytes) {i : Nat} (h0 : 0 < i)
    (h : i < pnOff) : (hpRemove mask pnOff wire)[i]? = wire[i]? := by
  unfold hpRemove
  simp only
  rw [getElem?_xorAt_out (.inl h), getElem?_xorAt_out (.inr (by simp; omega))]

/-- The Version field (bytes 1 to 4) survives the removal of header
protection when the Packet Number starts after it. -/
theorem version_hpRemove (mask : Bytes) (pnOff : Nat) (wire : Bytes) (h : 5 ≤ pnOff) :
    ((hpRemove mask pnOff wire).drop 1).take 4 = (wire.drop 1).take 4 := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  split
  · exact getElem?_hpRemove mask pnOff wire (by omega) (by omega)
  · rfl

/-! ## One reading -/

/-- The packet type of a packet with a Packet Number, as a Long Packet Type. -/
def longTypeOfPt : PacketType → LongType
  | .initial => .initial
  | .zeroRtt => .zeroRtt
  | .handshake => .handshake
  | .oneRtt => .retry

/-- A long header image with a Packet Number names its version and Long
Packet Type in its first five bytes. -/
theorem image_names {cidLen : Nat} {p : Packet} {pt : PacketType} {img : Bytes} {o : Nat}
    (h : PacketImage cidLen p img o) (pt' : p.packetType? = some pt) (long : IsLong img) :
    ∃ v, p.keyVersion v = p.keyVersion v ∧ typeOf? p = some (p.keyVersion .v1, longTypeOfPt pt) ∧
      byte0 img / 16 % 4 = (longTypeOfPt pt).bits (p.keyVersion .v1) ∧
      longVersion img = (p.keyVersion .v1).wire := by
  obtain ⟨b0lt, head, ver⟩ := image_head h
  have b0 : byte0 img = byte0Of p := by
    unfold byte0
    cases img with
    | nil => simp at head
    | cons x rest =>
      simp only [List.head?_cons, Option.some.injEq] at head
      simp only [List.headD_cons, head]
      exact toNat_ofNat_lt b0lt
  cases p with
  | initial v r dcid scid token pnLen pn payload =>
    simp only [Packet.packetType?, Option.some.injEq] at pt'
    subst pt'
    obtain ⟨tl, -, hl⟩ := h
    obtain ⟨-, hr, h1, h4, -⟩ := longPn_shape hl
    refine ⟨.v1, rfl, rfl, ?_, ?_⟩
    · rw [b0]
      exact longByte0_type hr h1 h4
    · unfold longVersion
      rw [ver v.wire rfl, beNat_beBytes, Nat.mod_eq_of_lt (by have := wire_lt v; simpa using this)]
      rfl
  | zeroRtt v r dcid scid pnLen pn payload =>
    simp only [Packet.packetType?, Option.some.injEq] at pt'
    subst pt'
    obtain ⟨-, hr, h1, h4, -⟩ := longPn_shape h
    refine ⟨.v1, rfl, rfl, ?_, ?_⟩
    · rw [b0]
      exact longByte0_type hr h1 h4
    · unfold longVersion
      rw [ver v.wire rfl, beNat_beBytes, Nat.mod_eq_of_lt (by have := wire_lt v; simpa using this)]
      rfl
  | handshake v r dcid scid pnLen pn payload =>
    simp only [Packet.packetType?, Option.some.injEq] at pt'
    subst pt'
    obtain ⟨-, hr, h1, h4, -⟩ := longPn_shape h
    refine ⟨.v1, rfl, rfl, ?_, ?_⟩
    · rw [b0]
      exact longByte0_type hr h1 h4
    · unfold longVersion
      rw [ver v.wire rfl, beNat_beBytes, Nat.mod_eq_of_lt (by have := wire_lt v; simpa using this)]
      rfl
  | oneRtt =>
    exact absurd long (oneRtt_image_short h).1
  | versionNegotiation => simp [Packet.packetType?] at pt'
  | retry => simp [Packet.packetType?] at pt'

theorem bits_inj {v : Version} {t t' : LongType} (h : t.bits v = t'.bits v) : t = t' := by
  cases v <;> cases t <;> cases t' <;> simp_all [LongType.bits]

theorem longTypeOfPt_inj {pt pt' : PacketType} (h : longTypeOfPt pt = longTypeOfPt pt')
    (n : pt ≠ .oneRtt) (n' : pt' ≠ .oneRtt) : pt = pt' := by
  cases pt <;> cases pt' <;> simp_all [longTypeOfPt]

theorem keyVersion_long {p : Packet} {v : Version} {pt : PacketType} (h : p.packetType? = some pt)
    (n : pt ≠ .oneRtt) : p.keyVersion v = p.keyVersion .v1 := by
  cases p <;> simp_all [Packet.packetType?, Packet.keyVersion]

/-- RFC 9000 17.2, RFC 9001 5.4: the bytes of a long header packet have one
reading: one packet, one packet type, one full packet number and, for each
key generation, one result of removing packet protection. -/
theorem long_decoded_unique {rc : RecvConn} {P : HpPrims} {suite : Aead} {hpKey : HpKeys}
    {aead : AeadOpen} {wire : Bytes} {p p' : Packet} {pt pt' : PacketType} {full full' gen gen' : Nat}
    {o o' : Option Bytes} (long : IsLong wire)
    (d : Decoded rc P suite hpKey aead wire p pt full gen o)
    (d' : Decoded rc P suite hpKey aead wire p' pt' full' gen' o') :
    p = p' ∧ pt = pt' ∧ full = full' ∧ (gen = gen' → o = o') := by
  obtain ⟨-, off, hoff, -, img, ptype, pnd, -, -, opens⟩ := d
  obtain ⟨-, off', hoff', -, img', ptype', pnd', -, -, opens'⟩ := d'
  obtain rfl := pnOffset_long_unique long hoff hoff'
  have off7 : 7 ≤ off := by
    rcases hoff with ⟨short, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact absurd long short
    · simp only [pnOffsetLong]
      omega
  -- Neither reading is a 1-RTT packet: the unprotected image keeps the
  -- Header Form bit of the wire, which is 1.
  have notOne : ∀ {q : Packet} {qt : PacketType} {bs : Bytes}, q.packetType? = some qt →
      PacketImage rc.cidLen q bs off → IsLong bs → qt ≠ .oneRtt := by
    intro q qt bs qtype qimg lb e
    subst e
    cases q <;> simp [Packet.packetType?] at qtype
    exact (oneRtt_image_short qimg).1 lb
  have keep : ∀ (c : HpCipher) (k : Bytes), IsLong (hpUnprotect P c k off wire) ∧
      byte0 (hpUnprotect P c k off wire) / 16 = byte0 wire / 16 ∧
      longVersion (hpUnprotect P c k off wire) = longVersion wire := by
    intro c k
    unfold hpUnprotect
    refine ⟨(isLong_hpRemove _ _ _ (by omega)).mpr long, longType_hpRemove _ _ _ (by omega) long, ?_⟩
    unfold longVersion
    rw [version_hpRemove _ _ _ (by omega)]
  obtain ⟨l1, t1, ver1⟩ := keep (hpCipherFor pt suite) (hpKey pt (p.keyVersion rc.negotiatedVersion))
  obtain ⟨l2, t2, ver2⟩ := keep (hpCipherFor pt' suite) (hpKey pt' (p'.keyVersion rc.negotiatedVersion))
  have n1 := notOne ptype img l1
  have n2 := notOne ptype' img' l2
  obtain ⟨-, -, ty1, b1, v1⟩ := image_names img ptype l1
  obtain ⟨-, -, ty2, b2, v2⟩ := image_names img' ptype' l2
  rw [t1] at b1
  rw [t2] at b2
  rw [ver1] at v1
  rw [ver2] at v2
  have ev : p.keyVersion .v1 = p'.keyVersion .v1 := wire_inj (v1.symm.trans v2)
  rw [ev] at b1
  have et : pt = pt' := longTypeOfPt_inj (bits_inj (b1.symm.trans b2)) n1 n2
  subst et
  have kv : p.keyVersion rc.negotiatedVersion = p'.keyVersion rc.negotiatedVersion := by
    rw [keyVersion_long ptype n1, keyVersion_long ptype' n2, ev]
  rw [kv] at img opens
  obtain ⟨rfl, -⟩ := packetImage_unique img img'
  have ef : full = full' := pnd.trans pnd'.symm
  subst ef
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro rfl
  exact opens.symm.trans opens'

#print axioms pnOffset_long_unique
#print axioms long_decoded_unique

end QuicSpec.LongUnique
