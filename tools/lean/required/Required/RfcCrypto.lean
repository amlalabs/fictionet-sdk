import RestsOnFoundations
import CryptoSpec.Reference

/-! The release theorems of the library `rfcCrypto`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  CryptoSpec.Tls13Schedule.reference_obligations
  CryptoSpec.CryptoImpl.reference_obligations
