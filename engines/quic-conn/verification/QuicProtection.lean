import QuicConnProtocol
import QuicConnSerialEquivalence

/-! # Packet protection as contracts (RFC 9001 section 5)

The AEAD that protects packet payloads (RFC 9001 section 5.3) and the block
cipher or stream cipher that makes the header protection mask (section 5.4)
are cryptographic primitives. This file states what QUIC relies on from
them as named contracts, `AeadContract` and `HpContract`, and proves that
the protection boundary composes with packet number encoding and decoding,
which is core's serial arithmetic (core/verification/serial-spec,
`SerialArithmetic.Quic`). Secrecy and forgery resistance are not stated or
proved; they are assumptions on the primitives.

| RFC | Requirement | Definition or theorem |
| --- | --- | --- |
| 9001 5.3; RFC 5116 2 | Opening what was sealed returns the plaintext; what opens is a sealing; a 16-byte tag | `AeadContract` |
| 9001 5.4.3, 5.4.4 | AES-ECB of one block is one block; ChaCha20 keeps the length; the mask is 5 bytes | `HpContract`, `mask_length` |
| 9001 5.4.1, 5.4.2 | Header protection is removed by applying the same mask; the sample is unchanged by protection | `hp_roundtrip`, `hp_sample_same`, `unprotect_protect` |
| 9001 5.4.2 | A packet too short for a complete sample is discarded; the sender pads so the sample is complete | `unprotect`, `incomplete_sample_discarded`, `protection_roundtrip` (`padded`) |
| 9000 17.1, A.2, A.3 | A packet number sent under the encoding rule decodes to itself at a receiver within half a window | `pn_roundtrip`, `pn_roundtrip_appendix` |
| 9000 17.1; 9001 5.3, 5.4 | Sealing, header protection, header protection removal, packet number decoding and opening give back the packet number and plaintext | `protection_roundtrip` |
| 9000 17.1 (connection) | The connection's `NumberEncoding` and a receiver's `Expected` decode the sent number | `conn_number_roundtrip` |
-/

namespace QuicSpec.Protection

open QuicSpec

/-! ## Contracts -/

/-- RFC 9001 section 5.3: packet protection of one packet type, QUIC
version and 1-RTT key generation. The packet number is the nonce input (it is
XORed with the IV) and the header through the packet number is the
associated data. Arguments as `AeadOpen`: type, version, generation,
associated data, packet number, plaintext. -/
abbrev AeadSeal := PacketType → Version → Nat → Bytes → Nat → Bytes → Bytes

/-- RFC 9001 section 5.3 and RFC 5116 section 2: what packet protection
relies on from the AEAD (AEAD_AES_128_GCM, AEAD_AES_256_GCM,
AEAD_CHACHA20_POLY1305, AEAD_AES_128_CCM). -/
structure AeadContract (sealer : AeadSeal) (open_ : AeadOpen) : Prop where
  /-- RFC 5116 section 2.2: decryption with the key, nonce and associated
  data of the encryption returns the plaintext. -/
  opens : ∀ pt v g ad pn plain, open_ pt v g ad pn (sealer pt v g ad pn plain) = some plain
  /-- RFC 5116 section 2.2: these AEADs are deterministic for a key, nonce
  and associated data, so a ciphertext that opens is the sealing of what it
  opens to. -/
  sealed : ∀ pt v g ad pn c plain, open_ pt v g ad pn c = some plain → sealer pt v g ad pn plain = c
  /-- RFC 9001 section 5.3: "These cipher suites have a 16-byte
  authentication tag and produce an output 16 bytes larger than their
  input." -/
  expands : ∀ pt v g ad pn plain, (sealer pt v g ad pn plain).length = plain.length + 16

/-- RFC 9001 sections 5.4.3 and 5.4.4: what header protection relies on from
its primitives: AES-ECB maps a 16-byte block to a 16-byte block under a 16-
or 32-byte key, and ChaCha20 with a 32-byte key and 12-byte nonce keeps the
plaintext's length. -/
structure HpContract (P : HpPrims) : Prop where
  aes : ∀ key block, (key.length = 16 ∨ key.length = 32) → block.length = 16 →
    (P.aesEcb key block).length = 16
  chacha : ∀ key counter nonce plain, key.length = 32 → nonce.length = 12 →
    (P.chacha20 key counter nonce plain).length = plain.length

/-- RFC 9001 section 5.4.1: under the contract the mask has the five bytes
header protection uses: one for the first byte, four for the packet number. -/
theorem mask_length (hp : HpContract P) (c : HpCipher) (key sample : Bytes)
    (keyLength : key.length = c.keyLen) (sampleLength : sample.length = 16) :
    (hpMask P c key sample).length = 5 := by
  cases c with
  | aes128 =>
      simp only [hpMask, List.length_take]
      rw [hp.aes key sample (.inl keyLength) sampleLength]
      rfl
  | aes256 =>
      simp only [hpMask, List.length_take]
      rw [hp.aes key sample (.inr keyLength) sampleLength]
      rfl
  | chacha20 =>
      simp only [hpMask]
      rw [hp.chacha key _ _ _ keyLength (by simp [sampleLength])]
      rfl

/-! ## Header protection is removed by the same mask -/

theorem xor_and (a y c : UInt8) : (a ^^^ y) &&& c = (a &&& c) ^^^ (y &&& c) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_xor]
  ext i hi
  simp [Bool.and_xor_distrib_right]

theorem xor_cancel (a b : UInt8) : a ^^^ b ^^^ b = a := by
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- RFC 9001 section 5.4.1: the first-byte mask never touches the header
form bit. -/
theorem form_bit_kept (a m : UInt8) (long : Bool) :
    (a ^^^ (m &&& hpByte0Mask long)) &&& 0x80 = a &&& 0x80 := by
  rw [xor_and, UInt8.and_assoc]
  have zero : hpByte0Mask long &&& 0x80 = 0 := by cases long <;> decide
  rw [zero, UInt8.and_zero, UInt8.xor_zero]

theorem xorAt_getElem? (pkt : Bytes) (start : Nat) (m : Bytes) (i : Nat) :
    (xorAt pkt start m)[i]? = pkt[i]?.map (fun b =>
      if start ≤ i ∧ i < start + m.length then b ^^^ m.getD (i - start) 0 else b) := by
  unfold xorAt
  rw [List.getElem?_mapIdx]

theorem xorAt_length (pkt : Bytes) (start : Nat) (m : Bytes) : (xorAt pkt start m).length = pkt.length := by
  unfold xorAt
  rw [List.length_mapIdx]

/-- A byte at or past `start + m.length`, or before `start`, is untouched. -/
theorem xorAt_outside (pkt : Bytes) (start : Nat) (m : Bytes) (i : Nat)
    (outside : i < start ∨ start + m.length ≤ i) : (xorAt pkt start m)[i]? = pkt[i]? := by
  rw [xorAt_getElem?]
  cases pkt[i]? with
  | none => rfl
  | some b =>
      simp only [Option.map_some]
      rw [ite_eq_right (by omega)]

/-- Masking the first byte alone. -/
theorem xorAt_first (b : UInt8) (l : Bytes) (x : UInt8) : xorAt (b :: l) 0 [x] = (b ^^^ x) :: l := by
  apply List.ext_getElem?
  intro i
  rw [xorAt_getElem?]
  cases i with
  | zero => simp
  | succ j => simp

/-- Masking from a later offset leaves the first byte alone. -/
theorem xorAt_later (b : UInt8) (l : Bytes) (k : Nat) (m : Bytes) :
    xorAt (b :: l) (k + 1) m = b :: xorAt l k m := by
  apply List.ext_getElem?
  intro i
  rw [xorAt_getElem?]
  cases i with
  | zero => simp
  | succ j =>
      simp only [List.getElem?_cons_succ, xorAt_getElem?]
      cases l[j]? with
      | none => rfl
      | some c =>
          simp only [Option.map_some, Option.some.injEq]
          have same : (k + 1 ≤ j + 1 ∧ j + 1 < k + 1 + m.length) ↔ (k ≤ j ∧ j < k + m.length) := by
            omega
          by_cases inside : k ≤ j ∧ j < k + m.length
          · rw [ite_eq_left (same.mpr inside), ite_eq_left inside, Nat.add_sub_add_right]
          · rw [ite_eq_right (fun h => inside (same.mp h)), ite_eq_right inside]

/-- The same mask applied twice cancels. -/
theorem xorAt_twice (pkt : Bytes) (start : Nat) (m : Bytes) :
    xorAt (xorAt pkt start m) start m = pkt := by
  apply List.ext_getElem?
  intro i
  rw [xorAt_getElem?, xorAt_getElem?]
  cases pkt[i]? with
  | none => rfl
  | some b =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases inside : start ≤ i ∧ i < start + m.length
      · rw [ite_eq_left inside, ite_eq_left inside, xor_cancel]
      · rw [ite_eq_right inside, ite_eq_right inside]

/-- RFC 9001 sections 5.4.1 and 5.4.2: removing header protection with the
mask that applied it gives back the packet with the first byte's protected
bits and the packet number in the clear, whatever the mask. The packet
number field starts after the first byte. -/
theorem hp_roundtrip (mask : Bytes) (pnOff : Nat) (image : Bytes) (pos : 1 ≤ pnOff) :
    hpRemove mask pnOff (hpApply mask pnOff image) = image := by
  obtain ⟨k, rfl⟩ : ∃ k, pnOff = k + 1 := ⟨pnOff - 1, by omega⟩
  cases image with
  | nil => simp [hpApply, hpRemove, xorAt]
  | cons first rest =>
      simp only [hpApply, hpRemove, List.headD_cons, xorAt_first, xorAt_later, form_bit_kept,
        xor_cancel, xorAt_twice]

/-- The packet number length a first byte encodes is at most four. -/
theorem pn_length_le (b : UInt8) : (b &&& 0x03).toNat + 1 ≤ 4 := by
  have : (b &&& 0x03).toNat ≤ 3 := by
    rw [UInt8.toNat_and]
    exact Nat.and_le_right
  omega

/-- RFC 9001 section 5.4.2: the sample starts four bytes after the start of
the packet number field and header protection masks at most four packet
number bytes, so applying header protection leaves the sample unchanged. -/
theorem hp_sample_same (mask : Bytes) (pnOff : Nat) (image : Bytes) (pos : 1 ≤ pnOff) :
    hpSample pnOff (hpApply mask pnOff image) = hpSample pnOff image := by
  simp only [hpSample, hpApply]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop]
  have short : ((mask.drop 1).take (((image.headD 0) &&& 0x03).toNat + 1)).length ≤ 4 := by
    rw [List.length_take]
    have := pn_length_le (image.headD 0)
    omega
  rw [xorAt_outside _ _ _ _ (.inr (by omega)), xorAt_outside _ _ _ _ (.inr (by simp; omega))]
/-- RFC 9001 section 5.4: a receiver holding the sender's header protection
key computes the same mask from the same sample, and so recovers the
unprotected packet exactly. -/
theorem unprotect_protect (P : HpPrims) (c : HpCipher) (key : Bytes) (pnOff : Nat) (image : Bytes)
    (pos : 1 ≤ pnOff) :
    hpUnprotect P c key pnOff (hpApply (hpMask P c key (hpSample pnOff image)) pnOff image) = image := by
  unfold hpUnprotect
  rw [hp_sample_same _ _ _ pos, hp_roundtrip _ _ _ pos]

/-! ## Packet numbers: the sender's rule against the receiver's decoder -/

/-- Three-way case split on a nested conditional. -/
theorem ite_three {p q : Prop} [Decidable p] [Decidable q] {a b c r : Nat}
    (h1 : p → a = r) (h2 : ¬ p → q → b = r) (h3 : ¬ p → ¬ q → c = r) :
    (if p then a else if q then b else c) = r := by
  by_cases hp : p <;> by_cases hq : q <;> simp [*]

open SerialArithmetic.Quic in
/-- RFC 9000 Appendix A.3, arithmetic core: the sample decoder recovers a
packet number within half a window of the next expected number. -/
theorem appendix_exact (next full octets : Nat) (length : FieldLength octets)
    (lower : next < full + window octets / 2)
    (upper : full ≤ next + window octets / 2 ∨ (next < window octets ∧ full < window octets) ∨
      (next < 2 * window octets ∧ full < window octets))
    (bound : full < quicLimit) :
    appendixCandidate next octets (full % window octets) = full := by
  have lengths : octets = 1 ∨ octets = 2 ∨ octets = 3 ∨ octets = 4 := by
    unfold FieldLength at length; omega
  rcases lengths with rfl | rfl | rfl | rfl <;>
    simp only [appendixCandidate, window, quicLimit, Nat.reduceMul, Nat.reducePow] at * <;>
    apply ite_three <;> intros <;> omega

open SerialArithmetic.Quic in
/-- RFC 9000 sections 17.1 and Appendix A, bridge lemma between the
unbounded packet number and the truncated field. A number sent under the
encoding rule (`EncodingAllowed`, against the largest number the sender has
seen acknowledged) is recovered by the checked Appendix A.3 decoder at a
receiver that has received every acknowledged number (`heard`, which holds
because a receiver acknowledges only what it received, RFC 9000 section
13.1) and has not received a number at or past half a window beyond it
(`reorder`). The second is the condition under which the RFC's choice of
field length is enough; it is where the overflow of the truncated field
becomes visible. -/
theorem pn_roundtrip (largestAcked largestReceived : Option Nat) (full octets : Nat)
    (encoded : EncodingAllowed largestAcked full octets)
    (heard : ∀ a, largestAcked = some a → ∃ r, largestReceived = some r ∧ a ≤ r)
    (reorder : ∀ r, largestReceived = some r → r + 1 < full + window octets / 2)
    (valid : LargestValid largestReceived) :
    decode largestReceived octets (full % window octets) = some full := by
  obtain ⟨small, length, rule⟩ := encoded
  have positive : 0 < window octets := Nat.two_pow_pos _
  have exact_ : appendixCandidate (expected largestReceived) octets (full % window octets) = full := by
    apply appendix_exact _ _ _ length _ _ small
    · cases lr : largestReceived with
      | none =>
          simp only [expected]
          have big : 2 ^ 8 ≤ window octets :=
            Nat.pow_le_pow_right (by decide) (by unfold FieldLength at length; omega)
          omega
      | some r => simp only [expected]; exact reorder r lr
    · cases la : largestAcked with
      | none =>
          rw [la] at rule
          right
          cases lr : largestReceived with
          | none => left; simp only [expected]; exact ⟨positive, rule⟩
          | some r =>
              have := reorder r lr
              simp only [expected]
              by_cases near : r + 1 < window octets
              · left; exact ⟨near, rule⟩
              · right
                refine ⟨?_, rule⟩
                have half : window octets / 2 < window octets := Nat.div_lt_self positive (by decide)
                omega
      | some a =>
          rw [la] at rule
          obtain ⟨r, lr, heardA⟩ := heard a la
          left
          simp only [lr, expected]
          have : full - a < window octets / 2 + 1 := by
            have := rule.2
            have : window octets / 2 * 2 ≤ window octets := Nat.div_mul_le_self _ _
            omega
          omega
  unfold decode
  rw [ite_eq_left ⟨valid, length, Nat.mod_lt _ positive⟩]
  simp only [exact_, small, ite_true]

open SerialArithmetic.Quic in
/-- The same, as the protocol spec's `PnDecode` (used by the packet engine's
`Decoded`) and its range check. -/
theorem pn_roundtrip_appendix (largestAcked largestReceived : Option Nat) (full octets : Nat)
    (encoded : EncodingAllowed largestAcked full octets)
    (heard : ∀ a, largestAcked = some a → ∃ r, largestReceived = some r ∧ a ≤ r)
    (reorder : ∀ r, largestReceived = some r → r + 1 < full + window octets / 2)
    (valid : LargestValid largestReceived) :
    PnDecode (expected largestReceived) octets (full % window octets) full ∧ full < 2 ^ 62 := by
  have h := pn_roundtrip largestAcked largestReceived full octets encoded heard reorder valid
  unfold decode at h
  rw [ite_eq_left ⟨valid, encoded.2.1, Nat.mod_lt _ (Nat.two_pow_pos _)⟩] at h
  simp only at h
  split at h
  · exact ⟨(Option.some.inj h).symm, encoded.1⟩
  · cases h

/-! ## The protection boundary composed with packet numbers -/

/-- RFC 9000 section 17 and RFC 9001 sections 5.3 and 5.4: a protected
packet as a sender lays it out. `header` runs up to the Packet Number field
and its first byte holds the field length minus one in its two low bits;
the truncated packet number follows in `octets` bytes; then the payload
sealed with the full packet number, with the header and packet number as
associated data; then header protection over the result, with the mask from
the sample. -/
def protect (sealer : AeadSeal) (P : HpPrims) (c : HpCipher) (hpKey : Bytes) (pt : PacketType)
    (v : Version) (g : Nat) (header : Bytes) (full octets : Nat) (plain : Bytes) : Bytes :=
  let ad := header ++ beBytes octets (full % SerialArithmetic.Quic.window octets)
  let image := ad ++ sealer pt v g ad full plain
  hpApply (hpMask P c hpKey (hpSample header.length image)) header.length image

/-- RFC 9000 section 17.1 and RFC 9001 sections 5.3 and 5.4: what a receiver
recovers from `wire`: header protection removed with its key, the packet
number field length read from the unmasked first byte, the packet number
decoded against the largest it received (core's checked decoder), and the
payload opened with that number and the unprotected header. A packet too
short for a complete sample is discarded first (RFC 9001 section 5.4.2,
the protocol spec's `SampleComplete`). -/
def unprotect (open_ : AeadOpen) (P : HpPrims) (c : HpCipher) (hpKey : Bytes) (pt : PacketType)
    (v : Version) (g : Nat) (pnOff : Nat) (largest : Option Nat) (wire : Bytes) :
    Option (Nat × Bytes) :=
  if ¬ pnOff + 4 + hpSampleLen ≤ wire.length then none else
  let image := hpUnprotect P c hpKey pnOff wire
  let octets := ((image.headD 0) &&& 0x03).toNat + 1
  match SerialArithmetic.Quic.decode largest octets (beNat ((image.drop pnOff).take octets)) with
  | none => none
  | some full =>
      (open_ pt v g (image.take (pnOff + octets)) full (image.drop (pnOff + octets))).map
        (fun plain => (full, plain))

open SerialArithmetic.Quic in
/-- RFC 9001 sections 5.3 and 5.4 with RFC 9000 section 17.1: under the AEAD
contract, sealing, header protection, header protection removal, packet
number decoding by core's serial decoder and opening give back the sender's
packet number and plaintext, for a receiver within half a window. Header
protection needs no property of its primitives here: the receiver
recomputes the same mask from the unchanged sample. The sender pads so that
the sample is complete (RFC 9001 section 5.4.2: the packet number and the
payload together are at least four bytes, `padded`). -/
theorem protection_roundtrip (sealer : AeadSeal) (open_ : AeadOpen) (aead : AeadContract sealer open_)
    (P : HpPrims) (c : HpCipher) (hpKey : Bytes) (pt : PacketType) (v : Version) (g : Nat)
    (first : UInt8) (rest : Bytes) (full octets : Nat) (plain : Bytes)
    (lengthBits : (first &&& 0x03).toNat + 1 = octets) (padded : 4 ≤ octets + plain.length)
    (largestAcked largestReceived : Option Nat)
    (encoded : EncodingAllowed largestAcked full octets)
    (heard : ∀ a, largestAcked = some a → ∃ r, largestReceived = some r ∧ a ≤ r)
    (reorder : ∀ r, largestReceived = some r → r + 1 < full + window octets / 2)
    (valid : LargestValid largestReceived) :
    unprotect open_ P c hpKey pt v g (first :: rest).length largestReceived
      (protect sealer P c hpKey pt v g (first :: rest) full octets plain) = some (full, plain) := by
  have pos : 1 ≤ (first :: rest).length := by simp
  have decoded := pn_roundtrip largestAcked largestReceived full octets encoded heard reorder valid
  have pnLength : (beBytes octets (full % window octets)).length = octets :=
    QuicConnSpec.WireEncoding.bytes_length _ _
  have pnValue : beNat (beBytes octets (full % window octets)) = full % window octets := by
    rw [QuicConnSpec.WireEncoding.bytes_value]
    have : (256 : Nat) ^ octets = window octets := by
      unfold window; rw [Nat.pow_mul]
    rw [this, Nat.mod_mod]
  have opened := aead.opens pt v g ((first :: rest) ++ beBytes octets (full % window octets)) full plain
  have complete : (first :: rest).length + 4 + hpSampleLen ≤
      (protect sealer P c hpKey pt v g (first :: rest) full octets plain).length := by
    simp only [protect, hpApply, xorAt_length, List.length_append, aead.expands, pnLength,
      hpSampleLen]
    omega
  unfold unprotect
  simp only [complete, not_true_eq_false, ↓reduceIte]
  simp only [protect]
  rw [unprotect_protect P c hpKey _ _ pos]
  generalize sealer pt v g ((first :: rest) ++ beBytes octets (full % window octets)) full plain = sl
    at opened ⊢
  generalize beBytes octets (full % window octets) = pn at pnLength pnValue opened ⊢
  rw [List.append_assoc]
  have head : ((first :: rest) ++ (pn ++ sl)).headD 0 = first := rfl
  have dropHeader : ((first :: rest) ++ (pn ++ sl)).drop (first :: rest).length = pn ++ sl :=
    List.drop_left' rfl
  have takeAll : ((first :: rest) ++ (pn ++ sl)).take ((first :: rest).length + octets) =
      (first :: rest) ++ pn := by
    rw [← List.append_assoc]
    exact List.take_left' (by simp [pnLength]; omega)
  have dropAll : ((first :: rest) ++ (pn ++ sl)).drop ((first :: rest).length + octets) = sl := by
    rw [← List.append_assoc]
    exact List.drop_left' (by simp [pnLength]; omega)
  rw [head, lengthBits, dropHeader, List.take_left' pnLength, pnValue, decoded]
  simp only [takeAll, dropAll, opened, Option.map_some]


/-! ## The connection's packet numbers -/

open SerialArithmetic.Quic in
/-- RFC 9000 section 17.1, at the connection: a packet number the sender
encodes under `QuicConnSpec.NumberEncoding` (against `largest`, its largest
acknowledged number in the space, or none) is the number the receiver's
`QuicConnSpec.DecodeNumber` recovers from the truncated field against its
`Expected`, when the receiver has received every acknowledged number and is
less than half a window ahead. -/
theorem conn_number_roundtrip (sender receiver : QuicConnSpec.Machine) (space : QuicConnSpec.Space)
    (number bits truncated : Nat) (largest : Option Nat)
    (encoding : QuicConnSpec.NumberEncoding sender space number bits truncated)
    (isLargest : match largest with
      | none => ∀ k, sender.peerAcked space k = false
      | some a => sender.peerAcked space a = true ∧ ∀ k, sender.peerAcked space k = true → k ≤ a)
    (above : ∀ k, sender.peerAcked space k = true → k < number)
    (heard : ∀ k, sender.peerAcked space k = true →
      ∃ r, receiver.largestReceived space = some r ∧ k ≤ r)
    (reorder : ∀ r, receiver.largestReceived space = some r → r + 1 < number + 2 ^ bits / 2)
    (small : number < 2 ^ 62)
    (valid : LargestValid (receiver.largestReceived space)) :
    QuicConnSpec.DecodeNumber truncated bits (QuicConnSpec.Expected receiver space) = number := by
  obtain ⟨widths, value, noAck, acked⟩ := encoding
  have octets : 8 * (bits / 8) = bits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at widths
    omega
  have window_eq : window (bits / 8) = 2 ^ bits := by unfold window; rw [octets]
  have encoded : EncodingAllowed largest number (bits / 8) := by
    refine ⟨small, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at widths
      unfold FieldLength; omega
    · cases largest with
      | none => rw [window_eq]; exact noAck isLargest
      | some a =>
          obtain ⟨ackedA, all⟩ := isLargest
          exact ⟨above a ackedA, by rw [window_eq]; exact acked a ackedA all⟩
  have heard' : ∀ a, largest = some a → ∃ r, receiver.largestReceived space = some r ∧ a ≤ r := by
    intro a la
    rw [la] at isLargest
    exact heard a isLargest.1
  have reorder' : ∀ r, receiver.largestReceived space = some r → r + 1 < number + window (bits / 8) / 2 := by
    intro r lr; rw [window_eq]; exact reorder r lr
  obtain ⟨decoded, _⟩ := pn_roundtrip_appendix largest (receiver.largestReceived space) number
    (bits / 8) encoded heard' reorder' valid
  unfold PnDecode at decoded
  unfold QuicConnSpec.DecodeNumber
  have expected_same : QuicConnSpec.Expected receiver space = expected (receiver.largestReceived space) := by
    unfold QuicConnSpec.Expected expected
    cases receiver.largestReceived space <;> rfl
  rw [expected_same, value, ← window_eq]
  exact decoded.symm

/-! ## The contracts are satisfiable

An insecure stand-in AEAD (the plaintext followed by sixteen zero bytes,
opened by checking them) and identity header-protection primitives meet the
contracts, so no theorem above rests on a hypothesis nothing meets. They are
not cryptography. -/

/-- Sixteen zero bytes as the stand-in tag. -/
def zeroTag : Bytes := List.replicate 16 0

def standInSeal : AeadSeal := fun _ _ _ _ _ plain => plain ++ zeroTag

def standInOpen : AeadOpen := fun _ _ _ _ _ c =>
  if 16 ≤ c.length ∧ c.drop (c.length - 16) = zeroTag then some (c.take (c.length - 16)) else none

theorem standIn_contract : AeadContract standInSeal standInOpen where
  opens := by
    intro pt v g ad pn plain
    simp [standInSeal, standInOpen, zeroTag]
  sealed := by
    intro pt v g ad pn c plain h
    simp only [standInOpen] at h
    split at h
    · rename_i ok
      cases h
      simp only [standInSeal]
      rw [← ok.2, List.take_append_drop]
    · cases h
  expands := by
    intro pt v g ad pn plain
    simp [standInSeal, zeroTag]

def standInHp : HpPrims where
  aesEcb := fun _ block => block
  chacha20 := fun _ _ _ plain => plain

theorem standIn_hp : HpContract standInHp where
  aes := fun _ _ _ length => length
  chacha := fun _ _ _ _ _ _ => rfl

/-- The composed round trip at concrete values: a 1-RTT-style header
`0x40` (one packet number byte), packet number 6 after an acknowledgment of
5, received in order. -/
example : unprotect standInOpen standInHp .aes128 (List.replicate 16 1) .oneRtt Version.v1 0
    [0x40, 7, 7].length (some 5)
    (protect standInSeal standInHp .aes128 (List.replicate 16 1) .oneRtt Version.v1 0 [0x40, 7, 7]
      6 1 [1, 2, 3, 4]) = some (6, [1, 2, 3, 4]) :=
  protection_roundtrip standInSeal standInOpen standIn_contract standInHp .aes128 _ .oneRtt Version.v1 0
    0x40 [7, 7] 6 1 [1, 2, 3, 4] (by decide) (by decide) (some 5) (some 5)
    (by decide) (fun a h => ⟨5, rfl, by cases h; exact Nat.le_refl 5⟩)
    (fun r h => by cases h; decide) (by decide)

/-- RFC 9001 section 5.4.2: a packet whose sample would run past its end is
discarded before header protection is removed. -/
theorem incomplete_sample_discarded (open_ : AeadOpen) (P : HpPrims) (c : HpCipher) (hpKey : Bytes)
    (pt : PacketType) (v : Version) (g pnOff : Nat) (largest : Option Nat) (wire : Bytes)
    (short : ¬ SampleComplete pnOff wire) :
    unprotect open_ P c hpKey pt v g pnOff largest wire = none := by
  unfold unprotect
  simp only [show ¬ pnOff + 4 + hpSampleLen ≤ wire.length from short, not_false_eq_true, ↓reduceIte]

/-- The review's packet (RFC 9001 section 5.4.2): a one-byte packet number and
a one-byte PING sealed with a 16-byte tag leave 18 bytes from the packet
number, 14 of them after the sample offset. It is discarded; the same packet
with three more payload bytes (the sender's padding) opens. -/
example : unprotect standInOpen standInHp .aes128 (List.replicate 16 1) .oneRtt Version.v1 0
    [0x40, 7, 7].length (some 5)
    (protect standInSeal standInHp .aes128 (List.replicate 16 1) .oneRtt Version.v1 0 [0x40, 7, 7]
      6 1 [1]) = none :=
  incomplete_sample_discarded _ _ _ _ _ _ _ _ _ _ (by
    simp [SampleComplete, protect, hpApply, xorAt_length, standIn_contract.expands, hpSampleLen,
      QuicConnSpec.WireEncoding.bytes_length])

example : unprotect standInOpen standInHp .aes128 (List.replicate 16 1) .oneRtt Version.v1 0
    [0x40, 7, 7].length (some 5)
    (protect standInSeal standInHp .aes128 (List.replicate 16 1) .oneRtt Version.v1 0 [0x40, 7, 7]
      6 1 [1, 0, 0, 0]) = some (6, [1, 0, 0, 0]) :=
  protection_roundtrip standInSeal standInOpen standIn_contract standInHp .aes128 _ .oneRtt Version.v1 0
    0x40 [7, 7] 6 1 [1, 0, 0, 0] (by decide) (by decide) (some 5) (some 5)
    (by decide) (fun a h => ⟨5, rfl, by cases h; exact Nat.le_refl 5⟩)
    (fun r h => by cases h; decide) (by decide)


/-- A connection state to instantiate the connection bridge with. -/
def bridgeBase : QuicConnSpec.Machine :=
  QuicConnSpec.initial .client .aes128Gcm
    { maxIdleTimeout := 0, maxAckDelay := 25, activeIdLimit := 2, protocols := [],
      largeConfidentiality := false, smallPackets := false }
    [] (List.replicate 8 1) (List.replicate 8 1) [] ⟨[192, 0, 2, 1], 443⟩ false

/-- The hypotheses of `conn_number_roundtrip` are met: a sender whose only
acknowledged packet is 5 sends packet 6 with an 8-bit field, and the
receiver's largest received is 5. -/
example :
    QuicConnSpec.DecodeNumber 6 8
      (QuicConnSpec.Expected { bridgeBase with largestReceived := fun _ => some 5 } .application) = 6 :=
  conn_number_roundtrip { bridgeBase with peerAcked := fun _ k => k == 5 }
    { bridgeBase with largestReceived := fun _ => some 5 } .application 6 8 6 (some 5)
    ⟨by decide, by decide, fun none => by simp at none,
      fun largest acked all => by
        have : largest = 5 := by simpa using acked
        subst this; decide⟩
    ⟨by decide, fun k h => by simp at h; omega⟩
    (fun k h => by simp at h; omega)
    (fun k h => ⟨5, rfl, by simp at h; omega⟩)
    (fun r h => by cases h; decide)
    (by decide)
    (by decide)
#print axioms mask_length
#print axioms hp_roundtrip
#print axioms hp_sample_same
#print axioms unprotect_protect
#print axioms appendix_exact
#print axioms pn_roundtrip
#print axioms pn_roundtrip_appendix
#print axioms protection_roundtrip
#print axioms incomplete_sample_discarded
#print axioms conn_number_roundtrip
#print axioms standIn_contract
#print axioms standIn_hp

end QuicSpec.Protection
