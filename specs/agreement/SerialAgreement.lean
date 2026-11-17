import SerialArithmetic
import DnsProtoSpec
import QuicProtoSpec

/-! Shared serial arithmetic at the actual DNS and QUIC boundaries. -/

namespace SerialAgreement

theorem dns_order (a b : Fin (2 ^ 32)) :
    SerialArithmetic.classify SerialArithmetic.dnsBits a.val b.val = some .less ↔
      Dns.serialLt a b := by
  have av := a.isLt
  have bv := b.isLt
  unfold SerialArithmetic.classify
  split_ifs <;> simp_all [SerialArithmetic.Valid, SerialArithmetic.dnsBits,
    SerialArithmetic.modulus, SerialArithmetic.half, Dns.serialLt]

/-- A QUIC packet number is checked before its low bits are sent; it never
inherits the wrapping behavior of a TCP or DNS serial. -/
theorem quic_truncate (pn width : Nat) (valid : pn < 2 ^ 62)
    (fits : SerialArithmetic.Quic.FieldLength width) :
    SerialArithmetic.Quic.truncate pn width = some (QuicSpec.pnTruncate pn width) := by
  change pn < 4611686018427387904 at valid
  simp [SerialArithmetic.Quic.truncate, SerialArithmetic.Quic.quicLimit,
    SerialArithmetic.Quic.window, valid, fits, QuicSpec.pnTruncate]

theorem quic_send_width (acked : Option Nat) (pn width : Nat)
    (valid : pn < 2 ^ 62) (fresh : ∀ previous, acked = some previous → previous < pn) :
    SerialArithmetic.Quic.EncodingAllowed acked pn width ↔ QuicSpec.PnLenOk acked pn width := by
  change pn < 4611686018427387904 at valid
  cases acked with
  | none =>
      simp [SerialArithmetic.Quic.EncodingAllowed, SerialArithmetic.Quic.quicLimit,
        SerialArithmetic.Quic.FieldLength, SerialArithmetic.Quic.window, valid, QuicSpec.PnLenOk]
  | some previous =>
      have earlier := fresh previous rfl
      simp [SerialArithmetic.Quic.EncodingAllowed, SerialArithmetic.Quic.quicLimit,
        SerialArithmetic.Quic.FieldLength, SerialArithmetic.Quic.window, valid, earlier,
        QuicSpec.PnLenOk]

/-- Receive agreement: on a valid history, field length and low-bit field, the
checked decoder returns exactly the protocol's recovered packet number when it
is in range (RFC 9000 section 12.3), and rejects otherwise. -/
theorem quic_receive (largest : Option Nat) (octets truncated full : Nat)
    (history : SerialArithmetic.Quic.LargestValid largest)
    (fits : SerialArithmetic.Quic.FieldLength octets)
    (low : truncated < SerialArithmetic.Quic.window octets) :
    SerialArithmetic.Quic.decode largest octets truncated = some full ↔
      QuicSpec.PnDecode (SerialArithmetic.Quic.expected largest) octets truncated full ∧
        full < 2 ^ 62 := by
  unfold SerialArithmetic.Quic.decode
  simp only [history, fits, low, and_self, ite_true]
  unfold QuicSpec.PnDecode
  change (if SerialArithmetic.Quic.appendixCandidate _ octets truncated < 2 ^ 62 then
      some (SerialArithmetic.Quic.appendixCandidate _ octets truncated) else none) = some full ↔
    full = SerialArithmetic.Quic.appendixCandidate _ octets truncated ∧ full < 2 ^ 62
  split_ifs with inRange
  · constructor
    · intro same
      cases same
      exact ⟨rfl, inRange⟩
    · rintro ⟨rfl, -⟩
      rfl
  · constructor
    · intro impossible
      cases impossible
    · rintro ⟨rfl, below⟩
      exact absurd below inRange

/-- At exhaustion both sides reject: the protocol's recovered number is out of
range, and the checked decoder returns nothing. -/
theorem quic_exhaustion_agreement :
    QuicSpec.PnDecode (2 ^ 62) 1 1 (2 ^ 62 + 1) ∧
      SerialArithmetic.Quic.decode (some (2 ^ 62 - 1)) 1 1 = none := by
  constructor
  · unfold QuicSpec.PnDecode
    decide
  · decide

#print axioms dns_order
#print axioms quic_truncate
#print axioms quic_send_width
#print axioms quic_receive
#print axioms quic_exhaustion_agreement

end SerialAgreement
