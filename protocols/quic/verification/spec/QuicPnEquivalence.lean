import QuicProtoSpec

/-!
# QUIC packet-number reconstruction before it used the shared sample

`QuicSpec.PnDecode` is now the shared RFC 9000 Appendix A.3 sample
reconstruction `SerialArithmetic.Quic.appendixCandidate`
(core/verification/serial-spec), which counts the field length in octets and
takes the expected packet number (the largest successfully processed one plus
one), as this spec did. The definition it had before is kept here, unchanged,
under `QuicSpec.Before`, with a proof that it is the same proposition on every
input. Nothing else imports this file.

Both keep the sample's tie choice (the higher candidate at exactly half a
window) and its overflow guard (a window is not added past 2^62, nor
subtracted from an out-of-range candidate). Packet numbers do not wrap
(RFC 9000 sections 12.3 and 17.1): the range check stays a separate conjunct
at each use, and the shared checked decoder `SerialArithmetic.Quic.decode`
rejects out-of-range results.
-/

namespace QuicSpec.Before

/-- `PnDecode` as it was. -/
def PnDecode (expected pnLen truncated full : Nat) : Prop :=
  let win := 2 ^ (8 * pnLen)
  let candidate := expected / win * win + truncated
  full = if candidate + win / 2 ≤ expected ∧ candidate + win < 2 ^ 62 then
    candidate + win
  else if expected + win / 2 < candidate ∧ win ≤ candidate then
    candidate - win
  else candidate

end QuicSpec.Before

namespace QuicSpec.PnEquivalence

theorem pnDecode_eq : Before.PnDecode = PnDecode := rfl

theorem pnDecode_iff (expected pnLen truncated full : Nat) :
    Before.PnDecode expected pnLen truncated full ↔ PnDecode expected pnLen truncated full :=
  Iff.of_eq (by rw [pnDecode_eq])

#print axioms pnDecode_eq
#print axioms pnDecode_iff

end QuicSpec.PnEquivalence
