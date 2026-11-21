import QuicPacketSatisfiable

/-!
# The receive-side AEAD integrity limit can be met, and binds

RFC 9001 6.6: "endpoints MUST count the number of received packets that fail
authentication during the lifetime of a connection. If the total number of
received packets that fail authentication within the connection, across all
keys, exceeds the integrity limit for the selected AEAD, the endpoint MUST
immediately close the connection with a connection error of type
AEAD_LIMIT_REACHED and not process any more packets."

The packet that fails authentication is the client's 1-RTT packet of
`QuicPacketSatisfiable` with one bit of its AEAD tag flipped by the network
(`forgedWire`). Its tag lies past the header protection sample, so header
protection still comes off as the sender applied it. The crypto
specification's AEAD_AES_128_GCM then refuses it: opening recovers the
plaintext and seals it again, and the sealed bytes are the original
ciphertext, not the forged one (`opens_forged`). Nothing about AES itself is
computed or assumed.

* `forged_fails_auth`: the forged packet fails authentication (`AuthFails`)
  at the server, whatever its count.
* `below_limit_discard`: with no failures counted, the server may discard it.
* `at_limit_close`: with 2^52 failures counted (the AEAD_AES_128_GCM limit),
  the forged packet takes the count past the limit (`IntegrityCrossed`), and
  the server may close with AEAD_LIMIT_REACHED.
* `at_limit_must_close`: it may not discard, buffer or accept the packet, or
  treat it as a Stateless Reset: closing is the only outcome left.
-/

namespace QuicSpec.IntegrityLimit

open QuicSpec QuicSpec.KeySchedule QuicSpec.KeyProperties QuicSpec.HeaderProtection
  QuicSpec.PacketWire QuicSpec.PacketRoundTrip QuicSpec.Satisfiable QuicSpec.PacketSatisfiable

/-! ## The forged packet -/

/-- The protected payload with the last bit of its tag flipped. -/
def forgedCt (first : Wire.Bytes) : Bytes := (ct first).take 22 ++ ((ct first).drop 22).map (· ^^^ 1)

theorem length_forgedCt (first : Wire.Bytes) : (forgedCt first).length = 23 := by
  simp [forgedCt, length_ct]

theorem take_forgedCt (first : Wire.Bytes) (n : Nat) (h : n ≤ 22) :
    (forgedCt first).take n = (ct first).take n := by
  rw [forgedCt, List.take_append_of_le_length (by simp [length_ct]; omega), List.take_take,
    Nat.min_eq_left h]

theorem xor_one_ne (b : UInt8) : b ^^^ 1 ≠ b := by
  intro h
  have h2 := congrArg (fun x : UInt8 => x.toNat.testBit 0) h
  simp only [UInt8.toNat_xor, Nat.testBit_xor] at h2
  revert h2
  cases b.toNat.testBit 0 <;> decide

theorem forgedCt_ne (first : Wire.Bytes) : forgedCt first ≠ ct first := by
  intro h
  have one : ((ct first).drop 22).length = 1 := by simp [length_ct]
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp one
  have e : (ct first).take 22 ++ ((ct first).drop 22).map (· ^^^ 1) =
      (ct first).take 22 ++ (ct first).drop 22 := by
    rw [List.take_append_drop]
    exact h
  rw [List.append_cancel_left_eq, hy] at e
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  exact xor_one_ne y e

def forgedImage (first : Wire.Bytes) : Bytes := header ++ forgedCt first

def forgedPacket (first : Wire.Bytes) : Packet := .oneRtt false 0 false serverCid 1 0 (forgedCt first)

/-- The network flips one bit of the tag of the client's packet; the
header protection mask, computed from the sample, is unchanged. -/
@[irreducible] def forgedWire (P : HpPrims) (first : Wire.Bytes) : Bytes :=
  hpApply (hpMask P .aes128 (hpKeys first .oneRtt .v1) (hpSample 9 (forgedImage first))) 9
    (forgedImage first)

theorem length_forgedImage (first : Wire.Bytes) : (forgedImage first).length = 33 := by
  simp [forgedImage, length_forgedCt, length_header]

theorem length_forgedWire (P : HpPrims) (first : Wire.Bytes) : (forgedWire P first).length = 33 := by
  rw [forgedWire, length_hpApply, length_forgedImage]

/-- RFC 9001 5.4.2: the sample, bytes 13 to 28, lies before the flipped
byte 32. -/
theorem sample_of_take (x : Bytes) : hpSample 9 x = ((x.take 32).drop 13).take 16 := by
  simp only [hpSample, hpSampleLen, List.drop_take, List.take_take]
  rfl

theorem sample_same (first : Wire.Bytes) : hpSample 9 (forgedImage first) = hpSample 9 (image first) := by
  rw [sample_of_take, sample_of_take]
  congr 2
  rw [forgedImage, image, List.take_append, List.take_append,
    take_forgedCt first _ (by simp [length_header])]

theorem forgedImage_eq (first : Wire.Bytes) :
    forgedImage first = 0x40 :: (serverCid ++ 0 :: forgedCt first) := by
  simp [forgedImage, header]

theorem forged_protected (P : HpPrims) (first : Wire.Bytes) :
    HpProtected P .oneRtt .aes128gcm (hpKeys first .oneRtt .v1) 9 (forgedImage first) (forgedWire P first) :=
  ⟨length_hpKey _ _ _, by unfold SampleComplete; rw [length_forgedImage]; decide, by rw [forgedWire]; rfl⟩

theorem forged_unprotect (P : HpPrims) (first : Wire.Bytes) :
    hpUnprotect P (hpCipherFor .oneRtt .aes128gcm) (hpKeys first .oneRtt .v1) 9 (forgedWire P first) =
      forgedImage first :=
  hpUnprotect_of_protected (forged_protected P first) (by decide)

theorem forged_short (P : HpPrims) (first : Wire.Bytes) : ¬ IsLong (forgedWire P first) := by
  rw [forgedWire, isLong_hpApply _ _ _ (by decide), forgedImage_eq]
  simp [IsLong, byte0]

theorem forged_fixed (P : HpPrims) (first : Wire.Bytes) : FixedBit (forgedWire P first) := by
  rw [forgedWire, fixedBit_hpApply _ _ _ (by decide), forgedImage_eq]
  simp [FixedBit, byte0]

theorem forged_longType (P : HpPrims) (first : Wire.Bytes) : longTypeOf? (forgedWire P first) = none := by
  have := forged_short P first
  unfold IsLong at this
  simp [longTypeOf?, this]

theorem forged_dcid (P : HpPrims) (first : Wire.Bytes) : WireDcid 8 (forgedWire P first) serverCid := by
  refine .inr ⟨forged_short P first, by rw [length_forgedWire]; decide, ?_⟩
  have : ((forgedImage first).drop 1).take 8 = serverCid := by
    rw [forgedImage_eq]
    simp [serverCid]
  rw [← this]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  split
  · rw [forgedWire, getElem?_hpApply _ _ _ (by omega) (by omega)]
  · rfl

/-! ## AEAD_AES_128_GCM refuses it -/

theorem toWire_inj {a b : Bytes} (h : toWire a = toWire b) : a = b := by
  have := congrArg fromWire h
  rwa [fromWire_toWire, fromWire_toWire] at this

/-- The crypto specification's AEAD_AES_128_GCM refuses the forged
ciphertext: opening recovers the client's plaintext from the unchanged
ciphertext bytes, and sealing that plaintext again gives the original
ciphertext, which is not the forged one. -/
theorem opens_forged (first : Wire.Bytes) :
    opens first .oneRtt .v1 0 header 0 (forgedCt first) = none := by
  have hseal : toWire (ct first) =
      CryptoSpec.gcmSeal CryptoSpec.aes128 (key first) (nonce first 0) (toWire plain) (toWire header) := by
    rw [ct, protect, toWire_fromWire]
  have hrec := (CryptoSpec.gcmSeal_length_recover CryptoSpec.aes128
    (fun k b => CryptoSpec.length_aesCipher k b) (key first) (nonce first 0) (toWire plain)
    (toWire header)).2
  rw [← hseal] at hrec
  have hl : (toWire plain).length = 7 := by simp [toWire, plain_eq]
  have pre : (toWire (forgedCt first)).take ((toWire (forgedCt first)).length - 16) =
      (toWire (ct first)).take (toWire plain).length := by
    rw [hl]
    simp only [toWire, List.length_map, length_forgedCt, ← List.map_take]
    rw [take_forgedCt first 7 (by decide)]
  simp only [opens, openOf, CryptoSpec.aes128GcmRef, CryptoSpec.aeadOf]
  rw [show CryptoSpec.quicKey CryptoSpec.sha256 (cryptoVersion .v1) (secretAt CryptoSpec.sha256 .v1 first 0)
      CryptoSpec.AeadAlg.aes128Gcm.params.keyLen = key first from rfl]
  rw [show CryptoSpec.xorNonce (CryptoSpec.quicIv CryptoSpec.sha256 (cryptoVersion .v1)
      (secretAt CryptoSpec.sha256 .v1 first 0) CryptoSpec.AeadAlg.aes128Gcm.params) 0 = nonce first 0 from rfl]
  simp only [CryptoSpec.AeadAlg.tagLen] at pre ⊢
  simp only [pre, hrec, ← hseal]
  split
  · rename_i h
    exact absurd (toWire_inj h.2.symm) (forgedCt_ne first)
  · rfl

/-! ## The server -/

/-- The server of `QuicPacketSatisfiable` with `n` packets that failed
authentication counted. -/
def serverAt (w : Bytes) (n : Nat) : RecvConn := { serverConn w with authFailures := n }

theorem serverAt_ok (w : Bytes) (n : Nat) : RecvConnOk (serverAt w n) := serverConn_ok w

theorem forged_key_gen (w : Bytes) (n : Nat) (first : Wire.Bytes) :
    KeyGenAllowed (serverAt w n) (forgedPacket first) .oneRtt 0 :=
  ⟨⟨rfl, rfl, by decide⟩, rfl, .inl rfl⟩

theorem forged_decoded (P : HpPrims) (first : Wire.Bytes) (n : Nat) :
    Decoded (serverAt (forgedWire P first) n) P .aes128gcm (hpKeys first) (opens first)
      (forgedWire P first) (forgedPacket first) .oneRtt 0 0 none := by
  have unprot := forged_unprotect P first
  refine ⟨length_hpKey _ _ _, 9, .inl ⟨forged_short P first, rfl⟩, ?_, ?_, rfl, pn_decode,
    by decide, forged_key_gen _ _ first, ?_⟩
  · unfold SampleComplete
    rw [length_forgedWire]
    decide
  · show PacketImage 8 (forgedPacket first)
      (hpUnprotect P (hpCipherFor .oneRtt .aes128gcm) (hpKeys first .oneRtt .v1) 9 (forgedWire P first)) 9
    rw [unprot]
    refine ⟨by decide, by decide, by decide, by decide, rfl, by decide, by rw [length_forgedCt]; decide,
      rfl, ?_⟩
    rfl
  · show opens first .oneRtt .v1 0
      ((hpUnprotect P (hpCipherFor .oneRtt .aes128gcm) (hpKeys first .oneRtt .v1) 9
        (forgedWire P first)).take (9 + 1)) 0
      (forgedCt first) = none
    rw [unprot]
    have : (forgedImage first).take 10 = header := by
      rw [forgedImage, List.take_append_of_le_length (by simp [length_header])]
      rfl
    rw [this]
    exact opens_forged first

/-- Every reading of the forged packet is the one above, with key generation
0 (the server holds generations 0 and 1, and the Key Phase bit 0 rules out
generation 1). -/
theorem forged_readings (P : HpPrims) (first : Wire.Bytes) (n : Nat) {p : Packet} {pt : PacketType}
    {full gen : Nat} {o : Option Bytes}
    (d : Decoded (serverAt (forgedWire P first) n) P .aes128gcm (hpKeys first) (opens first)
      (forgedWire P first) p pt full gen o) :
    p = forgedPacket first ∧ pt = .oneRtt ∧ full = 0 ∧ gen = 0 ∧ o = none := by
  obtain ⟨rfl, rfl, rfl, same⟩ := short_decoded_unique (forged_short P first) (forged_decoded P first n) d
  obtain ⟨-, -, -, -, -, -, -, -, ⟨⟨-, -, held⟩, phase, -⟩, -⟩ := d
  have g : gen = 0 := by
    have hg : gen ≤ 1 := held
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg with h | h
    · exact h
    · subst h
      simp [keyPhaseOf, forgedPacket, Packet.keyPhase] at phase
  subst g
  exact ⟨rfl, rfl, rfl, rfl, (same rfl).symm⟩

theorem no_header_discard_forged (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) (n : Nat) :
    ¬ MustDiscardHeader (serverAt (forgedWire P first) n) gcm (forgedWire P first) := by
  have short := forged_short P first
  have lt := forged_longType P first
  have fixed := forged_fixed P first
  have dcm : DcidMatches (serverAt (forgedWire P first) n) (forgedWire P first) :=
    ⟨serverCid, forged_dcid P first, .inl ⟨by decide, by simp [serverAt, serverConn]⟩⟩
  unfold MustDiscardHeader
  simp only [dcm, not_true, false_or]
  simp [lt, short, fixed, serverAt, serverConn]

/-- RFC 9001 6.6: the forged packet fails authentication. -/
theorem forged_fails_auth (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) (n : Nat) :
    AuthFails (serverAt (forgedWire P first) n) gcm P .aes128gcm (hpKeys first) (opens first)
      (forgedWire P first) :=
  ⟨no_header_discard_forged gcm P first n, ⟨_, _, _, _, forged_decoded P first n⟩,
    fun ⟨_, _, _, _, _, d⟩ => by cases (forged_readings P first n d).2.2.2.2⟩

theorem not_reset (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) (n : Nat) :
    ¬ MustTreatAsReset (serverAt (forgedWire P first) n) gcm P .aes128gcm (hpKeys first) (opens first)
      (forgedWire P first) :=
  fun ⟨_, _, ⟨_, m⟩, _⟩ => by simp [serverAt, serverConn] at m

theorem dcid_seq (P : HpPrims) (first : Wire.Bytes) (n : Nat) :
    DcidMatches (serverAt (forgedWire P first) n) (forgedWire P first) →
      DcidSequenceMatches (serverAt (forgedWire P first) n) (forgedWire P first) (some 0) :=
  fun _ => ⟨serverCid, forged_dcid P first, by simp [serverAt, serverConn]⟩

/-- RFC 9001 6.6: with no failure counted yet, the server may discard the
forged packet ("the removal of packet protection is unsuccessful", RFC 9000
5.2). -/
theorem below_limit_discard (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    RecvAllowed (serverAt (forgedWire P first) 0) gcm P .aes128gcm (hpKeys first) (opens first)
      serverRecv (some 0) (forgedWire P first) .discard := by
  refine ⟨serverAt_ok _ _, server_recv_ok, rfl, dcid_seq P first 0, not_reset gcm P first 0, ?_,
    .inr (.inr (.inl ⟨forgedPacket first, .oneRtt, 0, ⟨0, forged_decoded P first 0⟩,
      fun gen o _ d => (forged_readings P first 0 d).2.2.2.2⟩))⟩
  rintro ⟨-, -, h⟩
  exact h (by simp [IntegWithin, serverAt, serverConn])

/-- The AEAD_AES_128_GCM integrity limit, 2^52 packets (RFC 9001 6.6). -/
def limit : Nat := 2 ^ 52

theorem crossed (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    IntegrityCrossed (serverAt (forgedWire P first) limit) gcm P .aes128gcm (hpKeys first) (opens first)
      (forgedWire P first) :=
  ⟨forged_fails_auth gcm P first limit, by simp [IntegWithin, serverAt, serverConn, limit],
    by simp [IntegWithin, serverAt, serverConn, limit]⟩

/-- RFC 9001 6.6: the failure that takes the count past 2^52 lets the server
close the connection with AEAD_LIMIT_REACHED. -/
theorem at_limit_close (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    RecvAllowed (serverAt (forgedWire P first) limit) gcm P .aes128gcm (hpKeys first) (opens first)
      serverRecv (some 0) (forgedWire P first) (.close .aeadLimitReached) :=
  ⟨serverAt_ok _ _, server_recv_ok, rfl, dcid_seq P first limit, trivial, .aeadLimitReached, .inl rfl,
    .inr (.inl ⟨not_reset gcm P first limit,
      .inr ⟨forged_fails_auth gcm P first limit, by simp [IntegWithin, serverAt, serverConn, limit]⟩,
      rfl⟩)⟩

/-- RFC 9001 6.6: "the endpoint MUST immediately close the connection with a
connection error of type AEAD_LIMIT_REACHED and not process any more
packets": at the limit the server may not discard, buffer or accept the
forged packet, or treat it as a Stateless Reset. -/
theorem at_limit_must_close (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    let recv := RecvAllowed (serverAt (forgedWire P first) limit) gcm P .aes128gcm (hpKeys first)
      (opens first) serverRecv (some 0) (forgedWire P first)
    ¬ recv .discard ∧ ¬ recv .buffer ∧ ¬ recv .statelessReset ∧
      ∀ p full frames, ¬ recv (.accept p full frames) := by
  intro recv
  refine ⟨fun ⟨_, _, _, _, _, nc, _⟩ => nc (crossed gcm P first),
    fun ⟨_, _, _, _, _, _, ne, _⟩ => ne (.inr ⟨forged_fails_auth gcm P first limit,
      by simp [IntegWithin, serverAt, serverConn, limit]⟩),
    fun ⟨_, _, _, _, _, m⟩ => by simp [serverAt, serverConn] at m, fun p full frames => ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, plain, d, _⟩
  cases (forged_readings P first limit d).2.2.2.2

#print axioms forged_fails_auth
#print axioms below_limit_discard
#print axioms at_limit_close
#print axioms at_limit_must_close

end QuicSpec.IntegrityLimit
