import QuicProtection

/-!
# The seal at the protection boundary (review 1441 QUIC-H1)

`send_image` (QuicConnProtocol) gives the packet a send transmits a protocol
image of exactly the bytes it is charged, for any sealed payload of the right
length. This file puts the actual seal in that slot. RFC 9001 section 5.3:
the associated data is the header through the packet number, of the same
packet image; the long header's Length field depends only on the payload's
length, which `AeadContract.expands` fixes before sealing (`image_split`).
Then header protection over that image (RFC 9001 section 5.4,
`HpProtected`), and the receiver's removal, packet number decoding and
opening give back the full packet number and the plaintext
(`protection_roundtrip`).

* `image_split`: an image is a header, the packet number field and the
  payload, and the header stays when the payload is replaced by one of the
  same length (RFC 9000 sections 17.2 and 17.3.1).
* `image_protected`: the composition at the image level, with the full
  associated data, the nonce input, the generation and the opened plaintext.
* `number_encoding_allowed`: the connection's `NumberEncoding` is core's
  `EncodingAllowed`.
* `send_protected`: the composition at a `Step.send`.
* `odd_phase_protected`, `v2_handshake_protected`: the odd Key Phase and
  version 2 headers of QuicConnDutiesWitness, sealed with the stand-in AEAD
  and opened again.
-/

namespace QuicConnSpec

open QuicSpec.Protection
open SerialArithmetic.Quic

/-! ## The header of a packet image -/

/-- RFC 9000 section 17.2: the low two bits of a long header's first byte hold
the packet number length minus one. -/
theorem long_first_bits (b k : Nat) (hb : b < 4) (hk : 1 ≤ k ∧ k ≤ 4) :
    ((UInt8.ofNat (0xC0 + 16 * b + 4 * 0 + (k - 1))) &&& 0x03).toNat + 1 = k := by
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hb' with rfl | rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl | rfl <;> decide

/-- RFC 9000 section 17.3.1: the same for a short header. -/
theorem short_first_bits (spin kp : Bool) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4) :
    ((UInt8.ofNat (0x40 + 0x20 * spin.toNat + 8 * 0 + 4 * kp.toNat + (k - 1))) &&& 0x03).toNat + 1 =
      k := by
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  cases spin <;> cases kp <;> rcases hk' with rfl | rfl | rfl | rfl <;> decide

theorem long_bits_lt (v : QuicSpec.Version) (t : QuicSpec.LongType) : t.bits v < 4 := by
  cases v <;> cases t <;> decide

/-- RFC 9000 sections 17.2, 17.2.2, 17.2.4 and 17.3.1: the image of a packet
the connection sends is a header, the packet number field and the payload.
The header's first byte carries the packet number length, and the header
depends on the payload only through its length (the long header's Length
field), so it stays when the payload is replaced by one of the same length. -/
theorem image_split {cidLen : Nat} {space : Space} {v : QuicSpec.Version}
    {dcid scid token : List UInt8} {pnLen pn : Nat} {keyPhase spin : Bool}
    {payload bs : QuicSpec.Bytes} {pnOff : Nat}
    (h : QuicSpec.PacketImage cidLen
      (ImagePacket space v dcid scid token pnLen pn keyPhase spin payload) bs pnOff) :
    ∃ head : QuicSpec.Bytes, head ≠ [] ∧ ((head.headD 0) &&& 0x03).toNat + 1 = pnLen ∧
      bs = head ++ QuicSpec.beBytes pnLen pn ++ payload ∧ pnOff = head.length ∧
      ∀ other : QuicSpec.Bytes, other.length = payload.length →
        QuicSpec.PacketImage cidLen (ImagePacket space v dcid scid token pnLen pn keyPhase spin other)
          (head ++ QuicSpec.beBytes pnLen pn ++ other) pnOff := by
  cases space with
  | initial =>
      obtain ⟨tl, tlEnc, r4, p1, p4, pnb, d20, s20, pay, lenEnc, lenOk, off, eq⟩ := h
      refine ⟨_, by simp, ?_, eq, off, fun other len =>
        ⟨tl, tlEnc, r4, p1, p4, pnb, d20, s20, by omega, lenEnc, by rw [len]; exact lenOk, off, rfl⟩⟩
      simpa using long_first_bits _ pnLen (long_bits_lt v .initial) ⟨p1, p4⟩
  | handshake =>
      obtain ⟨r4, p1, p4, pnb, d20, s20, pay, lenEnc, lenOk, off, eq⟩ := h
      refine ⟨_, by simp, ?_, eq, off, fun other len =>
        ⟨r4, p1, p4, pnb, d20, s20, by omega, lenEnc, by rw [len]; exact lenOk, off, rfl⟩⟩
      simpa using long_first_bits _ pnLen (long_bits_lt v .handshake) ⟨p1, p4⟩
  | application =>
      obtain ⟨r4, p1, p4, pnb, dlen, d20, pay, off, eq⟩ := h
      refine ⟨_, by simp, ?_, eq, by rw [off]; simp [Nat.add_comm], fun other len =>
        ⟨r4, p1, p4, pnb, dlen, d20, by omega, off, rfl⟩⟩
      simpa using short_first_bits spin keyPhase pnLen ⟨p1, p4⟩

/-! ## The seal in the image -/

/-- RFC 9001 sections 5.3 and 5.4, RFC 9000 section 17.1: the packet with
these header fields and frames, sealed for real. The plaintext is the frames'
encoding; the associated data `ad` is the header of the packet's own image
through the packet number field (`head`, then the truncated number); the
nonce input is the full number `full`; the image is `ad` then the sealed
payload, of exactly the bytes `PacketBytes` charges. Header protection over
that image is the wire (`HpProtected`), and a receiver within half a window
recovers `full` and the plaintext from it. -/
theorem image_protected {space : Space} {v : QuicSpec.Version} {dcid scid token : List UInt8}
    {pnLen full g : Nat} {keyPhase spin : Bool} {frames : List Frame}
    (sealer : AeadSeal) (open_ : QuicSpec.AeadOpen) (aead : AeadContract sealer open_)
    (P : QuicSpec.HpPrims) (suite : QuicSpec.Aead) (hpKey : QuicSpec.Bytes)
    (keyLen : hpKey.length = (QuicSpec.hpCipherFor (protocolPacketType space) suite).keyLen)
    (ids : dcid.length ≤ 20 ∧ scid.length ≤ 20) (width : 1 ≤ pnLen ∧ pnLen ≤ 4)
    (valid : ∀ f ∈ frames, WellFormedFrame f)
    (tokenSmall : space = .initial → token.length < 2 ^ 62)
    (bodySmall : pnLen + FramesBytes frames + TagBytes < 2 ^ 62)
    (room : SampleRoom pnLen (FramesBytes frames)) :
    ∃ wires plain head, List.Forall₂ (fun f w => protocolFrame f = some w) frames wires ∧
      QuicSpec.FramesEnc wires plain ∧ plain.length = FramesBytes frames ∧
      let pt := protocolPacketType space
      let ad := head ++ QuicSpec.beBytes pnLen (full % window pnLen)
      let sealed := sealer pt v g ad full plain
      let c := QuicSpec.hpCipherFor pt suite
      let wire := protect sealer P c hpKey pt v g head full pnLen plain
      QuicSpec.PacketImage dcid.length
          (ImagePacket space v dcid scid token pnLen (full % window pnLen) keyPhase spin sealed)
          (ad ++ sealed) head.length ∧
        (ad ++ sealed).length = PacketBytes space dcid scid token pnLen (FramesBytes frames) ∧
        QuicSpec.HpProtected P pt suite hpKey head.length (ad ++ sealed) wire ∧
        ∀ largestAcked largestReceived, EncodingAllowed largestAcked full pnLen →
          (∀ a, largestAcked = some a → ∃ r, largestReceived = some r ∧ a ≤ r) →
          (∀ r, largestReceived = some r → r + 1 < full + window pnLen / 2) →
          LargestValid largestReceived →
          unprotect open_ P c hpKey pt v g head.length largestReceived wire = some (full, plain) := by
  have pnSmall : full % window pnLen < 2 ^ (8 * pnLen) := by
    unfold window; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨wires, plain, all, encs, plen, cont⟩ := packet_bytes_image space v dcid scid token pnLen
    (full % window pnLen) keyPhase frames ids ⟨width.1, width.2, pnSmall⟩ valid tokenSmall bodySmall
  obtain ⟨img0, off0, pi0, -, len0⟩ :=
    cont spin (List.replicate (plain.length + TagBytes) 0) (by simp)
  obtain ⟨head, ne, low, eq0, offEq, again⟩ := image_split pi0
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, head = first :: rest := by
    cases head with
    | nil => exact absurd rfl ne
    | cons first rest => exact ⟨first, rest, rfl⟩
  have low1 : (first &&& 0x03).toNat + 1 = pnLen := by simpa using low
  refine ⟨wires, plain, first :: rest, all, encs, plen, ?_⟩
  intro pt ad sealed c wire
  have sealedLen : sealed.length = plain.length + TagBytes := aead.expands _ _ _ _ _ _
  have pnLen' : (QuicSpec.beBytes pnLen (full % window pnLen)).length = pnLen :=
    WireEncoding.bytes_length _ _
  have image := again sealed (by rw [sealedLen]; simp)
  rw [offEq] at image
  have total : (ad ++ sealed).length = img0.length := by
    rw [eq0]; simp only [ad, List.length_append, List.length_replicate, sealedLen]
  have padded : 4 ≤ pnLen + plain.length := by
    rw [plen]; exact room
  refine ⟨image, total.trans len0, ⟨keyLen, ?_, rfl⟩, fun largestAcked largestReceived enc heard reorder lv => ?_⟩
  · show (first :: rest).length + 4 + QuicSpec.hpSampleLen ≤ (ad ++ sealed).length
    simp only [ad, List.length_append, pnLen', sealedLen, QuicSpec.hpSampleLen, TagBytes]
    omega
  · exact protection_roundtrip sealer open_ aead P c hpKey pt v g first rest full pnLen plain
      low1 padded largestAcked largestReceived enc heard reorder lv

#print axioms long_first_bits
#print axioms short_first_bits
#print axioms image_split
#print axioms image_protected

/-! ## At a send -/

/-- RFC 9000 section 17.1: the connection's `NumberEncoding`, against the
largest number the peer acknowledged, is core's `EncodingAllowed`. -/
theorem number_encoding_allowed {s : Machine} {space : Space} {number bits truncated : Nat}
    {largest : Option Nat} (encoding : NumberEncoding s space number bits truncated)
    (isLargest : match largest with
      | none => ∀ k, s.peerAcked space k = false
      | some a => s.peerAcked space a = true ∧ ∀ k, s.peerAcked space k = true → k ≤ a)
    (above : ∀ k, s.peerAcked space k = true → k < number) (small : number < 2 ^ 62) :
    EncodingAllowed largest number (bits / 8) ∧ window (bits / 8) = 2 ^ bits := by
  obtain ⟨widths, -, noAck, acked⟩ := encoding
  have octets : 8 * (bits / 8) = bits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at widths
    omega
  have window_eq : window (bits / 8) = 2 ^ bits := by unfold window; rw [octets]
  refine ⟨⟨small, ?_, ?_⟩, window_eq⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at widths
    unfold FieldLength; omega
  · cases largest with
    | none => rw [window_eq]; exact noAck isLargest
    | some a =>
        obtain ⟨ackedA, all⟩ := isLargest
        exact ⟨above a ackedA, by rw [window_eq]; exact acked a ackedA all⟩

/-- RFC 9001 sections 5.3 and 5.4 at a `Step.send`: the packet the send
transmits, with its own header (`SendPacket`), sealed under the generation in
use with the associated data of its own image and the full packet number as
nonce input, has that image of exactly the charged bytes; header protection
over it is the wire; and a receiver that has heard every number the sender
saw acknowledged, and is less than half a window behind, recovers the number
and the frames' encoding. -/
theorem send_protected {s t : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect}
    (step : Step s (.send space number bytes header frames) out t)
    (sent : Effect.transmit space number bytes header frames ∈ out) (v : QuicSpec.Version)
    (named : QuicSpec.Version.ofWire? s.version = some v)
    (ids : header.destinationId.length ≤ 20 ∧ header.sourceId.length ≤ 20)
    (small : bytes < 2 ^ 62)
    (sealer : AeadSeal) (open_ : QuicSpec.AeadOpen) (aead : AeadContract sealer open_)
    (P : QuicSpec.HpPrims) (suite : QuicSpec.Aead) (hpKey : QuicSpec.Bytes)
    (keyLen : hpKey.length = (QuicSpec.hpCipherFor (protocolPacketType space) suite).keyLen)
    (spin : Bool) :
    QuicSpec.Version.ofWire? header.version = some v ∧
    ∃ wires plain head, List.Forall₂ (fun f w => protocolFrame f = some w) frames wires ∧
      QuicSpec.FramesEnc wires plain ∧ plain.length = FramesBytes frames ∧
      let pt := protocolPacketType space
      let octets := header.bits / 8
      let ad := head ++ QuicSpec.beBytes octets header.truncated
      let sealed := sealer pt v s.generation ad number plain
      let c := QuicSpec.hpCipherFor pt suite
      let wire := protect sealer P c hpKey pt v s.generation head number octets plain
      QuicSpec.PacketImage header.destinationId.length (SendPacket space v header spin sealed)
          (ad ++ sealed) head.length ∧
        (ad ++ sealed).length = bytes ∧
        QuicSpec.HpProtected P pt suite hpKey head.length (ad ++ sealed) wire ∧
        ∀ (largest : Option Nat) (largestReceived : Option Nat),
          (match largest with
            | none => ∀ k, s.peerAcked space k = false
            | some a => s.peerAcked space a = true ∧ ∀ k, s.peerAcked space k = true → k ≤ a) →
          (∀ k, s.peerAcked space k = true → k < number) →
          (∀ a, largest = some a → ∃ r, largestReceived = some r ∧ a ≤ r) →
          (∀ r, largestReceived = some r → r + 1 < number + 2 ^ header.bits / 2) →
          LargestValid largestReceived →
          unprotect open_ P c hpKey pt v s.generation head.length largestReceived wire =
            some (number, plain) := by
  cases step with
  | send _ _ reserve _ _ _ _ _ version _ _ encoded _ headerOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ packetSize _ _ =>
    have size : bytes = PacketBytes space header.destinationId header.sourceId header.token
        (header.bits / 8) (FramesBytes frames) := packetSize.2.2.1.1
    have room : SampleRoom (header.bits / 8) (FramesBytes frames) := packetSize.2.2.1.2
    have enc := headerOk.2.2.2.2
    have numberSmall : number < 2 ^ 62 := by
      cases reserve with | next _ room _ => omega
    obtain ⟨bits, trunc, -, -⟩ := enc
    have width : 1 ≤ header.bits / 8 ∧ header.bits / 8 ≤ 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at bits
      rcases bits with e | e | e | e <;> rw [e] <;> decide
    have octets : 8 * (header.bits / 8) = header.bits := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at bits
      omega
    have truncEq : header.truncated = number % window (header.bits / 8) := by
      rw [trunc]; unfold window; rw [octets]
    obtain ⟨wires, plain, head, all, encs, plen, rest⟩ := image_protected (space := space) (v := v)
      (dcid := header.destinationId) (scid := header.sourceId) (token := header.token)
      (full := number) (g := s.generation) (keyPhase := header.keyPhase) (spin := spin)
      sealer open_ aead P suite hpKey keyLen ids width encoded
      (fun ini => by subst ini; simp only [PacketBytes] at size; omega)
      (by cases space <;> simp only [PacketBytes] at size <;> omega) room
    refine ⟨version ▸ named, wires, plain, head, all, encs, plen, ?_⟩
    intro pt octs ad sealed c wire
    obtain ⟨image, len, hp, roundtrip⟩ := rest
    unfold SendPacket
    simp only [ad, sealed, octs] at *
    rw [truncEq]
    refine ⟨image, len.trans size.symm, hp, fun largest largestReceived isLargest above heard reorder lv => ?_⟩
    obtain ⟨allowed, window_eq⟩ := number_encoding_allowed headerOk.2.2.2.2 isLargest above numberSmall
    exact roundtrip largest largestReceived allowed heard (by rw [window_eq]; exact reorder) lv
  | _ => simp at sent


#print axioms number_encoding_allowed
#print axioms send_protected

/-! ## The odd Key Phase and version 2 headers, sealed and opened

The headers of `odd_phase_image` and `v2_handshake_image`
(QuicConnDutiesWitness), with an 8-byte connection ID, a PING with two PADDING
frames (their lone PING is two bytes short of the header protection sample,
RFC 9001 section 5.4.2, so `Step.send` would refuse it) and a one-byte
packet number 0, sealed with the stand-in AEAD of QuicProtection (not
cryptography) under an AES header protection key, and opened again. -/

/-- An 8-byte connection ID. -/
def sealId : List UInt8 := List.replicate 8 2

/-- A 16-byte header protection key for AES-128 (RFC 9001 section 5.4.3). -/
def sealKey : QuicSpec.Bytes := List.replicate 16 1

/-- A PING with two PADDING frames: with a one-byte packet number the packet
number and payload are the four bytes the header protection sample needs
(RFC 9001 section 5.4.2). A lone PING (two bytes) is too short. -/
def pingPadded : List Frame := [.ping, .padding, .padding]

theorem ping_valid : ∀ f ∈ pingPadded, WellFormedFrame f := fun f m => by
  simp only [pingPadded, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> simp [WellFormedFrame]

theorem ping_padded_plain {wires : List QuicSpec.Frame} {plain : QuicSpec.Bytes}
    (all : List.Forall₂ (fun f w => protocolFrame f = some w) pingPadded wires)
    (enc : QuicSpec.FramesEnc wires plain) : plain = [0x01, 0x00, 0x00] := by
  have byte {v : Nat} {bs : QuicSpec.Bytes} (small : v < 64)
      (encoded : QuicSpec.VarintEnc v bs) (minimal : bs.length = QuicSpec.varintMinLen v) :
      bs = [UInt8.ofNat v] := by
    have len : bs.length = 1 := by
      simpa [QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag, small] using minimal
    obtain ⟨⟨k, hk⟩, width, _, value⟩ := encoded
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    have zero : k = 0 := by
      rcases cases with rfl | rfl | rfl | rfl <;> norm_num at width ⊢ <;> omega
    subst k
    cases bs with
    | nil => simp at len
    | cons b rest =>
      have empty : rest = [] := by simpa using len
      subst rest
      have val : b.toNat = v := by
        simp [Wire.Varint.value, Wire.beNat] at value
        exact value
      have eq : b = UInt8.ofNat v := by
        apply UInt8.toNat_inj.mp
        simpa [Nat.mod_eq_of_lt (by omega : v < 256)] using val
      simp [eq]
  have frame {atEnd : Prop} {f : QuicSpec.Frame} {bs : QuicSpec.Bytes}
      (kind : f = .ping ∨ f = .padding) (encoded : QuicSpec.FrameEnc atEnd f bs) :
      bs = [if f = .ping then 0x01 else 0x00] := by
    obtain ⟨t, tb, body, eq, varint, minimal, fields⟩ := encoded
    rcases kind with rfl | rfl
    all_goals
      obtain ⟨rfl, rfl⟩ := fields
      rw [byte (by decide) varint (minimal.mp rfl)] at eq
      simpa using eq
  cases all with | cons ping tail =>
    cases tail with | cons pad tail =>
      cases tail with | cons pad' tail =>
        cases tail
        simp only [protocolFrame, Option.some.injEq] at ping pad pad'
        subst_vars
        cases enc with | cons first tail =>
          cases tail with | cons second tail =>
            cases tail with | cons third tail =>
              cases tail
              rw [frame (Or.inl rfl) first, frame (Or.inr rfl) second,
                frame (Or.inr rfl) third]
              rfl

#print axioms ping_padded_plain

/-- RFC 9001 sections 5.3, 5.4 and 6: a 1-RTT PING (padded for the sample) after an odd number of key
updates (generation 1, Key Phase 1), sealed with the associated data of its
own image. The image's first byte, before header protection, is 0x44 (Fixed
Bit and Key Phase), and the receiver gets back packet number 0 and the
plaintext. -/
theorem odd_phase_protected :
    ∃ head : QuicSpec.Bytes,
      let ad := head ++ QuicSpec.beBytes 1 0
      let sealed := standInSeal .oneRtt .v1 1 ad 0 [0x01, 0x00, 0x00]
      QuicSpec.PacketImage 8 (.oneRtt false 0 true sealId 1 0 sealed) (ad ++ sealed) head.length ∧
        (ad ++ sealed).headD 0 = 0x44 ∧
        unprotect standInOpen standInHp .aes128 sealKey .oneRtt .v1 1 head.length none
          (protect standInSeal standInHp .aes128 sealKey .oneRtt .v1 1 head 0 1 [0x01, 0x00, 0x00]) =
            some (0, [0x01, 0x00, 0x00]) := by
  obtain ⟨wires, plain, head, all, enc, -, image, -, -, roundtrip⟩ :=
    image_protected (space := .application) (v := .v1) (dcid := sealId) (scid := []) (token := [])
      (pnLen := 1) (full := 0) (g := 1) (keyPhase := true) (spin := false) (frames := pingPadded)
      standInSeal standInOpen standIn_contract standInHp .aes128gcm sealKey (by decide)
      ⟨by simp [sealId], by simp⟩ ⟨by decide, by decide⟩ ping_valid (fun h => by cases h)
      (by simp [pingPadded, FramesBytes, FrameBytes, TagBytes])
      (by simp [pingPadded, SampleRoom, FramesBytes, FrameBytes])
  have plaintext := ping_padded_plain all enc
  subst plain
  have width : sealId.length = 8 := by simp [sealId]
  rw [width] at image
  have zero : (0 : Nat) % window 1 = 0 := by decide
  simp only [zero, protocolPacketType, ImagePacket, QuicSpec.hpCipherFor, QuicSpec.Aead.hpCipher] at image roundtrip
  refine ⟨head, image, ?_, roundtrip none none (by decide) (fun _ h => by cases h)
    (fun _ h => by cases h) trivial⟩
  obtain ⟨-, -, -, -, -, -, -, -, e⟩ := image
  rw [e]
  rfl

/-- RFC 9369 section 3.1 with RFC 9001 sections 5.3 and 5.4: a padded Handshake PING
of version 2, sealed with the associated data of its own image (whose Version
field holds 0x6b3343cf), and opened again. -/
theorem v2_handshake_protected :
    ∃ head : QuicSpec.Bytes,
      let ad := head ++ QuicSpec.beBytes 1 0
      let sealed := standInSeal .handshake .v2 0 ad 0 [0x01, 0x00, 0x00]
      QuicSpec.PacketImage 8 (.handshake .v2 0 sealId sealId 1 0 sealed) (ad ++ sealed) head.length ∧
        (∃ first rest, ad ++ sealed = first :: (QuicSpec.beBytes 4 0x6b3343cf ++ rest)) ∧
        unprotect standInOpen standInHp .aes128 sealKey .handshake .v2 0 head.length none
          (protect standInSeal standInHp .aes128 sealKey .handshake .v2 0 head 0 1 [0x01, 0x00, 0x00]) =
            some (0, [0x01, 0x00, 0x00]) := by
  obtain ⟨wires, plain, head, all, enc, -, image, -, -, roundtrip⟩ :=
    image_protected (space := .handshake) (v := .v2) (dcid := sealId) (scid := sealId) (token := [])
      (pnLen := 1) (full := 0) (g := 0) (keyPhase := false) (spin := false) (frames := pingPadded)
      standInSeal standInOpen standIn_contract standInHp .aes128gcm sealKey (by decide)
      ⟨by simp [sealId], by simp [sealId]⟩ ⟨by decide, by decide⟩ ping_valid (fun h => by cases h)
      (by simp [pingPadded, FramesBytes, FrameBytes, TagBytes])
      (by simp [pingPadded, SampleRoom, FramesBytes, FrameBytes])
  have plaintext := ping_padded_plain all enc
  subst plain
  have width : sealId.length = 8 := by simp [sealId]
  rw [width] at image
  have zero : (0 : Nat) % window 1 = 0 := by decide
  simp only [zero, protocolPacketType, ImagePacket, QuicSpec.hpCipherFor, QuicSpec.Aead.hpCipher] at image roundtrip
  refine ⟨head, image, ?_, roundtrip none none (by decide) (fun _ h => by cases h)
    (fun _ h => by cases h) trivial⟩
  obtain ⟨-, -, -, -, -, -, -, lenEnc, -, -, e⟩ := image
  rw [e]
  exact ⟨_, _, by simp only [List.append_assoc, List.singleton_append, QuicSpec.Version.wire]; rfl⟩

#print axioms odd_phase_protected
#print axioms v2_handshake_protected

end QuicConnSpec
