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

/-- The protocol's reconstruction relation and the checked Appendix decoder
disagree at exhaustion. This is an explicit obstruction to receive agreement. -/
theorem quic_exhaustion_disagreement :
    QuicSpec.PnDecode (2 ^ 62) 1 1 (2 ^ 62 - 255) ∧
      SerialArithmetic.Quic.decode (some (2 ^ 62 - 1)) 1 1 = none := by
  constructor
  · exact ⟨(2 ^ 62 + 1 : Int), by decide⟩
  · decide

#print axioms dns_order
#print axioms quic_truncate
#print axioms quic_send_width
#print axioms quic_exhaustion_disagreement

end SerialAgreement
