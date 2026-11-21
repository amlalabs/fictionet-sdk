import IpMachines
import IpPaths

/-!
# The IPsec service contract can be met (RFC 4301, RFC 4302, RFC 4303, RFC 6040)

`IpsecServiceContract` constrains the IP layer's security service and, through
three of its fields, the cryptographic transforms it uses:
`ah_zeroes_mutable` (RFC 4302 3.3.3.1), `ah_seals_send_form` (RFC 4302 3.3.3,
3.3.3.1, A2) and `sends_dummy` (RFC 4303 2.6). `contract` meets every field at
once with one concrete provider (`crypto`):

* ESP sealing frames the plaintext as RFC 4303 2.4-2.6 require for every SA
  (`espFrame`, `espFrame_encodes`: payload, padding 1, 2, ..., Pad Length,
  Next Header, aligned to the SA's block size and to four octets with the IV),
  puts the SA's IV length and an integrity tag of the SA's tag length around
  it, and writes SPI and sequence in front (`EspEncodes`). So every outbound
  ESP SA that may still send can send a dummy packet (Next Header 59).
* ESP opening checks the tag and reads the trailer back
  (`espPlaintextMeaning`). AH sealing writes Next Header, Payload Length,
  SPI, sequence and the tag before the payload; AH opening checks the tag.
  The tag of this provider covers the protected payload and not the IP
  header, so its AH result does not depend on any header field, mutable or
  not.
* The IP layer's part: `install` admits only initial SAs with fresh ids;
  `receive` gives the outcome `IpsecReceive` allows (`ipsecReceive_total`);
  `send` seals under the SA's next sequence number when `IpsecSend` allows it.

Real work: an ESP packet sealed by `send` (`esp_sends`) is accepted by
`IpsecReceive` under the matching inbound SA and gives back the transport
payload (`esp_round_trip`, and `receive_round_trip` for the contract's own
`receive`); the same packet with one octet changed fails the tag
(`esp_tampered_fails`).
-/

namespace FictionetSpec.Ip.Host
namespace Witness

open FictionetSpec.Ip (Bytes EspEncodes EspPlaintextEncodes EspPlaintext espPlaintextMeaning
  espMeaning ecnField tunnelIngressEcn TunnelIngress)

/-! ## Octets -/

theorem beNat_append_left (p r : List UInt8) (n : Nat) :
    beNat (p ++ r) p.length n = beNat r 0 n := by
  unfold beNat
  congr 1
  funext acc k
  simp [byteAt, List.getElem?_append_right]

theorem be32_natBytes (x : Nat) (r : List UInt8) : be32 (natBytes 4 x ++ r) 0 = x % 2 ^ 32 := by
  simp only [be32, beNat, natBytes, byteAt, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
    UInt8.toNat_ofNat', Nat.zero_add]
  omega

theorem be32_at (p : List UInt8) (x : Nat) (r : List UInt8) :
    be32 (p ++ natBytes 4 x ++ r) p.length = x % 2 ^ 32 := by
  rw [List.append_assoc]
  unfold be32
  rw [beNat_append_left]
  exact be32_natBytes x r

theorem natBytes_length (n x : Nat) : (natBytes n x).length = n := by
  simp [natBytes]

/-! ## The ESP trailer (RFC 4303 2.4-2.6) -/

/-- The padding 1, 2, ..., `n` (RFC 4303 2.4, the default). -/
def defaultPad (n : Nat) : Bytes := (List.range n).map (fun i => UInt8.ofNat (i + 1))

/-- How many padding octets bring `payload` and the two trailer octets to a
multiple of the block size and of four. -/
def padLength (blockSize len : Nat) : Nat :=
  (Nat.lcm blockSize 4 - (len + 2) % Nat.lcm blockSize 4) % Nat.lcm blockSize 4

/-- The ESP plaintext for `payload` and Next Header `nh`, when the padding fits
the Pad Length octet. -/
def espFrame (blockSize : Nat) (payload : Bytes) (nh : Nat) : Option Bytes :=
  if padLength blockSize payload.length ≤ 255 ∧ nh < 256 then
    some (payload ++ defaultPad (padLength blockSize payload.length) ++
      [UInt8.ofNat (padLength blockSize payload.length), UInt8.ofNat nh])
  else none

theorem padLength_aligned (blockSize len : Nat) (pos : 0 < blockSize) :
    (len + 2 + padLength blockSize len) % Nat.lcm blockSize 4 = 0 := by
  have qpos : 0 < Nat.lcm blockSize 4 := Nat.lcm_pos pos (by decide)
  unfold padLength
  generalize hq : Nat.lcm blockSize 4 = q at qpos ⊢
  have split := Nat.div_add_mod (len + 2) q
  have rlt : (len + 2) % q < q := Nat.mod_lt _ qpos
  generalize hr : (len + 2) % q = r at split rlt ⊢
  generalize hk : (len + 2) / q = k at split
  by_cases zero : r = 0
  · subst zero
    rw [Nat.sub_zero, Nat.mod_self, Nat.add_zero, ← split, Nat.add_zero, Nat.mul_mod_right]
  · rw [Nat.mod_eq_of_lt (by omega : q - r < q)]
    have : len + 2 + (q - r) = q * (k + 1) := by
      rw [Nat.mul_succ]; generalize q * k = m at split ⊢; omega
    rw [this, Nat.mul_mod_right]

theorem toNat_ofNat_small {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp only [UInt8.toNat_ofNat']; omega

/-- The frame meets RFC 4303's plaintext rules for every SA whose header is
aligned (`IpsecSa.Valid`): RFC 4303 2.4 padding and Pad Length, 2.6 Next
Header, block and four-octet alignment. -/
theorem espFrame_encodes {ipv6 : Bool} {ivLength blockSize : Nat} {payload b : Bytes} {nh : Nat}
    (pos : 0 < blockSize) (iv : (8 + ivLength) % (if ipv6 then 8 else 4) = 0)
    (defaultPadding : Bool) (framed : espFrame blockSize payload nh = some b) :
    EspPlaintextEncodes ipv6 ivLength blockSize defaultPadding
      ⟨payload, defaultPad (padLength blockSize payload.length), BitVec.ofNat 8 nh⟩ b := by
  unfold espFrame at framed
  split at framed
  · rename_i fits
    cases framed
    generalize hp : padLength blockSize payload.length = pad at fits ⊢
    have aligned := padLength_aligned blockSize payload.length pos
    rw [hp] at aligned
    have padLen : (defaultPad pad).length = pad := by simp [defaultPad]
    have len : (payload ++ defaultPad pad ++ [UInt8.ofNat pad, UInt8.ofNat nh]).length =
        payload.length + 2 + pad := by simp [padLen]; omega
    have dvdB : blockSize ∣ payload.length + 2 + pad :=
      Nat.dvd_trans (Nat.dvd_lcm_left blockSize 4) (Nat.dvd_of_mod_eq_zero aligned)
    have dvd4 : 4 ∣ payload.length + 2 + pad :=
      Nat.dvd_trans (Nat.dvd_lcm_right blockSize 4) (Nat.dvd_of_mod_eq_zero aligned)
    have iv4 : ivLength % 4 = 0 := by
      split at iv
      · omega
      · omega
    refine ⟨?_, by rw [padLen]; exact fits.1, pos, ?_, ?_, iv,
      fun _ => by show defaultPad pad = _; rw [padLen]; rfl, ?_⟩
    · unfold espPlaintextMeaning
      have at2 : byteAt (payload ++ defaultPad pad ++ [UInt8.ofNat pad, UInt8.ofNat nh])
          ((payload ++ defaultPad pad ++ [UInt8.ofNat pad, UInt8.ofNat nh]).length - 2) = pad := by
        rw [len]
        simp only [byteAt, List.append_assoc]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [padLen]; omega)]
        simp only [padLen]
        rw [show payload.length + 2 + pad - 2 - payload.length - pad = 0 by omega]
        simp [toNat_ofNat_small (by omega : pad < 256)]
      have at1 : byteAt (payload ++ defaultPad pad ++ [UInt8.ofNat pad, UInt8.ofNat nh])
          ((payload ++ defaultPad pad ++ [UInt8.ofNat pad, UInt8.ofNat nh]).length - 1) = nh := by
        rw [len]
        simp only [byteAt, List.append_assoc]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [padLen]; omega)]
        simp only [padLen]
        rw [show payload.length + 2 + pad - 1 - payload.length - pad = 1 by omega]
        simp [toNat_ofNat_small fits.2]
      rw [at2, at1, len]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
      have take : (payload ++ defaultPad pad ++ [UInt8.ofNat pad, UInt8.ofNat nh]).take
          (payload.length + 2 + pad - pad - 2) = payload := by
        rw [show payload.length + 2 + pad - pad - 2 = payload.length by omega, List.append_assoc,
          List.take_left']
        rfl
      have sl : slice (payload ++ defaultPad pad ++ [UInt8.ofNat pad, UInt8.ofNat nh])
          (payload.length + 2 + pad - pad - 2) pad = defaultPad pad := by
        rw [show payload.length + 2 + pad - pad - 2 = payload.length by omega]
        unfold slice
        rw [List.append_assoc, List.drop_left', List.take_left']
        · exact padLen
        · rfl
      rw [take, sl]
    · rw [len]; exact Nat.mod_eq_zero_of_dvd dvdB
    · rw [len]; have := Nat.mod_eq_zero_of_dvd dvd4; omega
    · simp only [padLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits.2]
  · cases framed

/-! ## The provider -/

/-- An integrity tag of the SA's tag length over the sequence number and the
octets it protects. -/
def tag (a : IpsecSa) (sequence : Nat) (b : Bytes) : Bytes :=
  List.replicate a.tagLength (UInt8.ofNat ((b.foldl (fun s x => s + x.toNat) sequence) % 256))

/-- The protected body: the SA's IV (zeros), the plaintext, the tag. -/
def protect (a : IpsecSa) (sequence : Nat) (plaintext : Bytes) : Bytes :=
  List.replicate a.ivLength 0 ++ plaintext ++ tag a sequence plaintext

/-- A provider: ESP frames, protects and writes its header; AH writes its
header with the tag before the payload. -/
def crypto : IpsecTransforms where
  openPacket a sequence d :=
    if d.protocol = 50 then
      let body := d.payload.drop 8
      let plaintext := (body.drop a.ivLength).take (body.length - a.ivLength - a.tagLength)
      if body.length ≥ a.ivLength + a.tagLength ∧
          body.drop (body.length - a.tagLength) = tag a sequence plaintext then
        (espPlaintextMeaning plaintext).map (fun p => (p.nextHeader.toNat, p.payload))
      else none
    else
      let size := (byteAt d.payload 1 + 2) * 4
      let rest := d.payload.drop size
      if slice d.payload 12 (size - 12) = tag a sequence rest then
        some (byteAt d.payload 0, rest)
      else none
  protectEsp a sequence plaintext := some (protect a sequence plaintext)
  sealPacket a sequence nh _header payload :=
    if a.protocol = 50 then
      (espFrame a.blockSize payload nh).map (fun plaintext =>
        natBytes 4 a.spi ++ natBytes 4 (sequence % 2 ^ 32) ++ protect a sequence plaintext)
    else
      some ([UInt8.ofNat nh, UInt8.ofNat ((12 + a.tagLength) / 4 - 2), 0, 0] ++ natBytes 4 a.spi ++
        natBytes 4 (sequence % 2 ^ 32) ++ tag a sequence payload ++ payload)

/-! ## The IP layer's part -/

open Classical in
noncomputable def install (sas : List IpsecSa) (a : IpsecSa) : Option (List IpsecSa) :=
  if a.Initial ∧ ∀ b ∈ sas, b.id ≠ a.id then some (sas ++ [a]) else none

open Classical in
noncomputable def receive (sas : List IpsecSa) (d : Delivery) : List IpsecSa × IpsecCleartext :=
  let h := ipsecReceive_total crypto sas d
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- The conditions of `IpsecSend` on its inputs. -/
def SendAllowed (a : IpsecSa) (nh : Nat) (header payload : Bytes) : Prop :=
  a.Valid ∧ a.inbound = false ∧
    (a.replay = true → a.sent + 1 < (if a.esn then 2^64 else 2^32)) ∧
    (a.tunnel = true → nh = 4 ∨ nh = 41 →
      TunnelIngress .normal (nh == 41) a.ipv6 payload payload header)

open Classical in
noncomputable def send (a : IpsecSa) (nh : Nat) (header payload : Bytes) :
    Option (IpsecSa × Bytes) :=
  if SendAllowed a nh header payload then
    (crypto.sealPacket a (a.sent + 1) nh header payload).map (fun s => ({ a with sent := a.sent + 1 }, s))
  else none

theorem spi_lt {a : IpsecSa} (valid : a.Valid) : a.spi < 2 ^ 32 := valid.2.2.1

/-- What `crypto` seals is what `IpsecSend` asks for. -/
theorem sealed_ok {a : IpsecSa} {nh : Nat} {header payload sealed : Bytes}
    (valid : a.Valid) (h : crypto.sealPacket a (a.sent + 1) nh header payload = some sealed) :
    be32 sealed (if a.protocol = 51 then 4 else 0) = a.spi ∧
      be32 sealed (if a.protocol = 51 then 8 else 4) = (a.sent + 1) % 2^32 ∧
      (a.protocol = 50 → EspSealing crypto a (a.sent + 1) nh payload sealed) := by
  have spi := Nat.mod_eq_of_lt (spi_lt valid)
  by_cases esp : a.protocol = 50
  · simp only [crypto, esp, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨plaintext, framed, rfl⟩ := h
    have not51 : ¬ a.protocol = 51 := by omega
    simp only [not51, ↓reduceIte]
    have seq := be32_at (natBytes 4 a.spi) ((a.sent + 1) % 2 ^ 32) (protect a (a.sent + 1) plaintext)
    rw [natBytes_length, Nat.mod_mod] at seq
    refine ⟨by rw [List.append_assoc, be32_natBytes, spi], seq, fun _ => ?_⟩
    have pos := (valid.2.2.2.2.2.2.2.2.2.2.1 esp).1
    have iv := (valid.2.2.2.2.2.2.2.2.2.2.1 esp).2
    have enc := espFrame_encodes pos iv a.defaultPadding framed
    have nhSmall : nh < 256 := by
      unfold espFrame at framed; split at framed
      · rename_i c; exact c.2
      · cases framed
    have plainLen : 2 ≤ plaintext.length := by
      rw [enc.2.2.2.2.2.2.2]; simp; omega
    refine ⟨⟨BitVec.ofNat 32 a.spi, BitVec.ofNat 32 (a.sent + 1), protect a (a.sent + 1) plaintext⟩,
      _, plaintext, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, enc, rfl, ?_⟩
    · unfold espMeaning
      have len : (natBytes 4 a.spi ++ natBytes 4 ((a.sent + 1) % 2 ^ 32) ++
          protect a (a.sent + 1) plaintext).length ≥ 8 := by simp [natBytes_length]; omega
      have first : be32 (natBytes 4 a.spi ++ natBytes 4 ((a.sent + 1) % 2 ^ 32) ++
          protect a (a.sent + 1) plaintext) 0 = a.spi := by
        rw [List.append_assoc, be32_natBytes, spi]
      rw [first, ite_eq_left_of_eq_true _ _ (eq_true ⟨len, by have := valid.2.1; omega⟩), seq]
      simp only [Option.some.injEq, EspPacket.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · apply BitVec.eq_of_toNat_eq; simp
      · simp [natBytes, List.range_succ]
    · simp only [BitVec.toNat_ofNat]; rw [spi]; exact valid.2.1
    · simp [protect]; omega
    · simp only [BitVec.toNat_ofNat, spi]
    · simp only [BitVec.toNat_ofNat]; omega
    · simp [protect, tag]; omega
  · have ah : a.protocol = 51 := by rcases valid.1 with h | h <;> omega
    simp only [crypto, esp, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [ah, ↓reduceIte, Nat.reduceEqDiff, false_implies, and_true]
    have hlen : [UInt8.ofNat nh, UInt8.ofNat ((12 + a.tagLength) / 4 - 2), 0, 0].length = 4 := rfl
    constructor
    · have := be32_at [UInt8.ofNat nh, UInt8.ofNat ((12 + a.tagLength) / 4 - 2), 0, 0] a.spi
        (natBytes 4 ((a.sent + 1) % 2 ^ 32) ++ tag a (a.sent + 1) payload ++ payload)
      rw [hlen, spi] at this
      simp only [List.append_assoc] at this ⊢
      exact this
    · have := be32_at ([UInt8.ofNat nh, UInt8.ofNat ((12 + a.tagLength) / 4 - 2), 0, 0] ++
          natBytes 4 a.spi) ((a.sent + 1) % 2 ^ 32) (tag a (a.sent + 1) payload ++ payload)
      rw [List.length_append, hlen, natBytes_length, Nat.mod_mod] at this
      simp only [List.append_assoc] at this ⊢
      exact this

theorem send_allowed {a : IpsecSa} {nh : Nat} {header payload : Bytes}
    (allowed : SendAllowed a nh header payload) :
    send a nh header payload = (crypto.sealPacket a (a.sent + 1) nh header payload).map
      (fun s => ({ a with sent := a.sent + 1 }, s)) := by
  unfold send
  rw [ite_eq_left allowed]

theorem lcm_ge (blockSize : Nat) (pos : 0 < blockSize) : 4 ≤ Nat.lcm blockSize 4 :=
  Nat.le_of_dvd (Nat.lcm_pos pos (by decide)) (Nat.dvd_lcm_right blockSize 4)

/-- The dummy payload of an SA: two octets short of a multiple of the block size
and of four, so that it needs no padding. -/
def dummyData (a : IpsecSa) : Bytes := List.replicate (Nat.lcm a.blockSize 4 - 2) 0

theorem dummy_frames (a : IpsecSa) (pos : 0 < a.blockSize) :
    ∃ plaintext, espFrame a.blockSize (dummyData a) 59 = some plaintext := by
  have ge := lcm_ge a.blockSize pos
  have pad : padLength a.blockSize (dummyData a).length = 0 := by
    unfold padLength dummyData
    rw [List.length_replicate, Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.sub_zero,
      Nat.mod_self]
  unfold espFrame
  rw [pad]
  exact ⟨_, rfl⟩

/-- One provider and one IP-layer service meet every field of the contract. -/
theorem contract : IpsecServiceContract crypto install receive send where
  installs sas a after h := by
    unfold install at h
    split at h
    · rename_i c
      cases h
      exact ⟨c.1, c.2, rfl⟩
    · cases h
  installs_when_new sas a init fresh := by
    unfold install
    rw [ite_eq_left ⟨init, fresh⟩]
  receives sas d :=
    Classical.choose_spec (Classical.choose_spec (ipsecReceive_total crypto sas d))
  sends a nh header data after sealed h := by
    unfold send at h
    split at h
    · rename_i allowed
      obtain ⟨s, hs, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      obtain ⟨spi, seq, esp⟩ := sealed_ok allowed.1 hs
      exact ⟨allowed.1, allowed.2.1, allowed.2.2.1, hs, spi, seq, rfl, esp, allowed.2.2.2⟩
    · cases h
  sends_when_possible a nh header data := by
    rintro ⟨after, sealed, valid, outbound, fresh, sealedOk, -, -, -, -, tunnel⟩
    rw [send_allowed ⟨valid, outbound, fresh, tunnel⟩, sealedOk]
    exact ⟨_, rfl⟩
  ah_zeroes_mutable _ _ _ _ := rfl
  ah_seals_send_form a _ _ _ _ ah := by
    have : ¬ a.protocol = 50 := by omega
    simp only [crypto, this, ↓reduceIte]
  sends_dummy a valid outbound esp fresh := by
    have pos := (valid.2.2.2.2.2.2.2.2.2.2.1 esp).1
    obtain ⟨plaintext, framed⟩ := dummy_frames a pos
    refine ⟨[], dummyData a, ?_⟩
    rw [send_allowed ⟨valid, outbound, fresh, fun _ h => by omega⟩]
    simp only [crypto, esp, ↓reduceIte, framed, Option.map_some]
    exact ⟨_, rfl⟩

/-! ## A packet sealed and opened -/

/-- An outbound transport-mode ESP SA: SPI 4096, an 8-octet IV, 8-octet
blocks, a 4-octet tag, no replay window. -/
def saOut : IpsecSa :=
  { id := 1, ipv6 := false, protocol := 50, spi := 4096, source := none, destination := none,
    tunnel := false, esn := false, integrity := true, replay := false, inbound := false,
    ivLength := 8, blockSize := 8, tagLength := 4 }

/-- Its inbound peer. -/
def saIn : IpsecSa := { saOut with id := 2, inbound := true }

/-- A UDP datagram, port 12345 to 53, two data octets. -/
def udpData : Bytes := [0x30, 0x39, 0, 53, 0, 10, 0, 0, 0x68, 0x69]

/-- The IPv4 header it goes under: 192.0.2.2 to 198.51.100.7, protocol 50. -/
def espHeader : Bytes := [0x45, 0, 0, 64, 0, 3, 0, 0, 64, 50, 0, 0, 192, 0, 2, 2, 198, 51, 100, 7]

theorem saOut_valid : saOut.Valid := by unfold IpsecSa.Valid saOut; decide

theorem saIn_valid : saIn.Valid := by unfold IpsecSa.Valid saIn saOut; decide

/-- The sealed ESP packet: SPI, sequence 1, IV, the plaintext (the datagram,
padding 1 to 4 so that its 16 octets fill two blocks, Pad Length 4, Next Header
17), tag. -/
def espSealed : Bytes := natBytes 4 4096 ++ natBytes 4 1 ++ protect saOut 1
  (udpData ++ defaultPad 4 ++ [4, 17])

theorem esp_sends :
    send saOut 17 espHeader udpData = some ({ saOut with sent := 1 }, espSealed) := by
  rw [send_allowed ⟨saOut_valid, rfl, (fun h => by cases h), (fun h => by cases h)⟩]
  decide +kernel

/-- The packet as the receiver's IP layer hands it to IPsec. -/
def espDelivery : Delivery :=
  { ipv6 := false, source := [192, 0, 2, 2], destination := [198, 51, 100, 7], protocol := 50,
    header := espHeader, specDest := none, payload := espSealed, invoking := espHeader ++ espSealed,
    reportable := false }

/-- The inbound SA accepts it and gives back the UDP datagram for the transport
chain, protocol 17. -/
theorem esp_round_trip :
    IpsecReceive crypto [saIn] espDelivery [saIn] (.transport 17 udpData) := by
  have accept := IpsecReceive.accept (crypto := crypto) (sas := [saIn]) (d := espDelivery)
    saIn 1 17 udpData
    (fun _ => by unfold espDelivery espHeader; decide +kernel)
    ⟨List.mem_singleton_self _, ⟨rfl, rfl, rfl, by decide +kernel, (fun s h => by cases h),
      (fun s h => by cases h)⟩, fun b hb bm => by
        simp only [List.mem_singleton] at hb; subst hb; exact Nat.le_refl _⟩
    saIn_valid
    (by unfold IpsecStructure; decide +kernel)
    ⟨by decide, by decide +kernel, (fun h => by cases h)⟩
    (by decide +kernel)
    (fun h => by cases h)
  have list : [saIn].map (fun b => if b.id = saIn.id then saIn.record 1 else b) = [saIn] := by
    decide
  have result : IpsecOpenResult saIn (FictionetSpec.Ip.ecnField espDelivery.ipv6 espDelivery.header)
      17 udpData = .transport 17 udpData := by
    unfold IpsecOpenResult; decide
  rw [list, result] at accept
  exact accept

/-- The same packet with one octet of its plaintext changed fails the tag and
is discarded: the provider checks what it opens. -/
theorem esp_tampered_fails :
    crypto.openPacket saIn 1 { espDelivery with payload := espSealed.set 20 0x41 } = none := by
  decide +kernel

/-- The contract's own `receive` gives that outcome: for this packet
`IpsecReceive` allows no other. -/
theorem receive_round_trip :
    receive [saIn] espDelivery = ([saIn], .transport 17 udpData) := by
  have spec : IpsecReceive crypto [saIn] espDelivery (receive [saIn] espDelivery).1
      (receive [saIn] espDelivery).2 := contract.receives _ _
  generalize receive [saIn] espDelivery = r at spec ⊢
  obtain ⟨after, result⟩ := r
  cases spec with
  | accept a sequence nh payload whole selected valid structureOk sequenceOk verified ahContents =>
    obtain ⟨mem, -, -⟩ := selected
    simp only [List.mem_singleton] at mem
    subst mem
    obtain ⟨small, low, -⟩ := sequenceOk
    have one : sequence = 1 := by
      have : be32 espDelivery.payload (if espDelivery.protocol = 51 then 8 else 4) = 1 := by
        decide +kernel
      simp only [saIn, saOut, Bool.false_eq_true, ↓reduceIte] at small low
      rw [this, Nat.mod_eq_of_lt small] at low
      exact low
    subst one
    have opened : crypto.openPacket saIn 1 espDelivery = some (17, udpData) := by decide +kernel
    rw [opened] at verified
    cases verified
    have list : [saIn].map (fun b => if b.id = saIn.id then saIn.record 1 else b) = [saIn] := by
      decide
    have res : IpsecOpenResult saIn (FictionetSpec.Ip.ecnField espDelivery.ipv6 espDelivery.header)
        17 udpData = .transport 17 udpData := by
      unfold IpsecOpenResult; decide
    exact Prod.ext list res
  | discard failed =>
    exfalso
    exact failed ⟨saIn, 1, 17, udpData, fun _ => by unfold espDelivery espHeader; decide +kernel,
      ⟨List.mem_singleton_self _, ⟨rfl, rfl, rfl, by decide +kernel, (fun s h => by cases h),
        (fun s h => by cases h)⟩, fun b hb bm => by
          simp only [List.mem_singleton] at hb; subst hb; exact Nat.le_refl _⟩,
      saIn_valid, by unfold IpsecStructure; decide +kernel,
      ⟨by decide, by decide +kernel, (fun h => by cases h)⟩, by decide +kernel, (fun h => by cases h)⟩

end Witness
end FictionetSpec.Ip.Host
