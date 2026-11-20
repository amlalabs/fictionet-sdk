import QuicConnEngineSpec

/-!
# The connection's packet-number decoder before it used the shared sample

`QuicConnSpec.DecodeNumber` is now the shared RFC 9000 Appendix A.3 sample
reconstruction `SerialArithmetic.Quic.appendixCandidate`
(core/verification/serial-spec). The shared one counts the field length in
octets; the connection's takes bits. The definition it had before is kept
here, unchanged, under `QuicConnSpec.Before`, together with `Routable` as it
read with it.

* `decodeNumber_eq`: for every whole-octet field, every truncated value and
  every expected number, the two are equal.
* `decodeNumber_admitted`: in particular for the four lengths RFC 9000
  section 17.1 allows, 8, 16, 24 and 32 bits.
* `routable_iff`: `Routable`, which admits only those lengths, is the same
  relation as before for every state and packet. (For a length that is not
  a whole number of octets the old formula used a window of 2^bits and the
  new one rounds the length down; no such packet is routable.)

Bridges to the shared checked decoder, which validates field length, history
and range and never wraps (RFC 9000 sections 12.3 and 17.1):

* `expected_eq`: the connection's expected number is the shared one.
* `routable_decode`: for a routable packet in a space whose largest received
  number is a valid packet number, the shared checked decoder returns
  exactly the packet's number. This is the domain the connection admits; the
  shared decoder's rejections (bad length, bad history, out of range) are
  each excluded there, and no new tie rule is chosen: both are the sample's.
* `routable_closest`: hence the packet's number is the closest value with its
  low bits, the RFC 9000 section 17.1 rule (`SerialArithmetic.Quic.Closest`).
-/

namespace QuicConnSpec.Before

open QuicConnSpec

/-- `DecodeNumber` as it was. -/
def DecodeNumber (truncated bits expected : Nat) : Nat :=
  let window := 2^bits
  let candidate := expected / window * window + truncated
  if candidate + window / 2 ≤ expected ∧ candidate + window < 2^62 then
    candidate + window
  else if expected + window / 2 < candidate ∧ window ≤ candidate then
    candidate - window
  else candidate

/-- `Routable` with the old `DecodeNumber`, otherwise as it reads now (including
the later frame-size check). -/
def Routable (s : Machine) (p : Packet) : Prop :=
  (s.role = .client → p.source = s.peerAddress ∨ s.preferredTarget = some p.source) ∧
  (s.config.smallPackets = true → p.bytes ≤ 2^11) ∧
  PacketVersionAllowed s p ∧
  AcceptsDestination s p.destinationId ∧
  p.destinationId = p.leadId ∧
  (p.space = .application ∨ p.sourceId = some s.peerId ∨
    s.role = .client ∧ p.space = .initial ∧ s.authenticated = false ∨
    s.role = .server ∧ p.space = .handshake) ∧
  p.fixedBit = true ∧ s.readKeys p.space = true ∧
  p.destinationId.length ≤ 20 ∧ (∀ cid, p.sourceId = some cid → cid.length ≤ 20) ∧
  p.bits ∈ [8, 16, 24, 32] ∧ p.truncated < 2^p.bits ∧
  p.number = QuicConnSpec.Before.DecodeNumber p.truncated p.bits (Expected s p.space) ∧
  p.number < 2^62 ∧
  21 ≤ p.bytes ∧ p.bytes ≤ p.datagramBytes ∧
  p.controlledReceiveTime ≤ s.now ∧
  (p.space = .application → s.phase ≠ .handshaking) ∧
  (p.space = .application → s.generation ≤ p.generation + 1 ∧ p.generation ≤ s.generation + 1 ∧
    (p.generation + 1 = s.generation → s.previousKeys = true)) ∧
  (p.frames.map FrameCost).sum ≤ p.bytes

end QuicConnSpec.Before

namespace QuicConnSpec.SerialEquivalence

open QuicConnSpec

theorem decodeNumber_eq (truncated octets expected : Nat) :
    QuicConnSpec.Before.DecodeNumber truncated (8 * octets) expected =
      DecodeNumber truncated (8 * octets) expected := by
  unfold DecodeNumber
  rw [Nat.mul_div_cancel_left octets (by decide)]
  rfl

/-- The four field lengths of RFC 9000 section 17.1, as octets. -/
private theorem admitted_octets (bits : Nat) (h : bits ∈ [8, 16, 24, 32]) :
    bits = 8 * (bits / 8) := by
  have cases : bits = 8 ∨ bits = 16 ∨ bits = 24 ∨ bits = 32 := by simpa using h
  omega

theorem decodeNumber_admitted (truncated bits expected : Nat) (h : bits ∈ [8, 16, 24, 32]) :
    QuicConnSpec.Before.DecodeNumber truncated bits expected =
      DecodeNumber truncated bits expected := by
  rw [admitted_octets bits h]
  exact decodeNumber_eq truncated (bits / 8) expected

theorem routable_iff (s : Machine) (p : Packet) :
    QuicConnSpec.Before.Routable s p ↔ Routable s p := by
  unfold QuicConnSpec.Before.Routable Routable
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, bits, a12, number, rest⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, bits, a12,
      (decodeNumber_admitted _ _ _ bits) ▸ number, rest⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, bits, a12, number, rest⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, bits, a12,
      (decodeNumber_admitted _ _ _ bits).symm ▸ number, rest⟩

/-- The connection's expected number is the shared one (RFC 9000 section 17.1). -/
theorem expected_eq (s : Machine) (space : Space) :
    Expected s space = SerialArithmetic.Quic.expected (s.largestReceived space) := by
  unfold Expected SerialArithmetic.Quic.expected
  cases s.largestReceived space <;> rfl

/-- Bridge: on the domain the connection admits, its decoder is the shared
    checked decoder. -/
theorem routable_decode (s : Machine) (p : Packet) (h : Routable s p)
    (history : SerialArithmetic.Quic.LargestValid (s.largestReceived p.space)) :
    SerialArithmetic.Quic.decode (s.largestReceived p.space) (p.bits / 8) p.truncated =
      some p.number := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, bits, low, number, range, -⟩ := h
  have fits : SerialArithmetic.Quic.FieldLength (p.bits / 8) ∧
      SerialArithmetic.Quic.window (p.bits / 8) = 2 ^ p.bits := by
    have cases : p.bits = 8 ∨ p.bits = 16 ∨ p.bits = 24 ∨ p.bits = 32 := by simpa using bits
    rcases cases with e | e | e | e <;> rw [e] <;> decide
  unfold SerialArithmetic.Quic.decode
  rw [ite_eq_left ⟨history, fits.1, fits.2 ▸ low⟩, ← expected_eq]
  have same : SerialArithmetic.Quic.appendixCandidate (Expected s p.space) (p.bits / 8)
      p.truncated = p.number := number.symm
  dsimp only
  rw [same, ite_eq_left (show p.number < SerialArithmetic.Quic.quicLimit from range)]

/-- RFC 9000 section 17.1: a routable packet's number is the closest value
    with its low bits to the next expected number. -/
theorem routable_closest (s : Machine) (p : Packet) (h : Routable s p)
    (history : SerialArithmetic.Quic.LargestValid (s.largestReceived p.space)) :
    SerialArithmetic.Quic.Closest (s.largestReceived p.space) (p.bits / 8) p.truncated
      p.number :=
  SerialArithmetic.decodedClosest _ _ _ _ (routable_decode s p h history)

#print axioms decodeNumber_eq
#print axioms decodeNumber_admitted
#print axioms routable_iff
#print axioms expected_eq
#print axioms routable_decode
#print axioms routable_closest

end QuicConnSpec.SerialEquivalence
