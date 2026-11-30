import Quic.Witnesses.Fixtures

section

namespace QuicSpec
example : VnMustDiscard False .v1 (fun _ => True) [0]
    (.versionNegotiation 0 [] [1] [Version.v2.wire]) := by
  exact .inr (.inr (.inr (.inr (by decide))))

end QuicSpec

end
