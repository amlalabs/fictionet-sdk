import RestsOnFoundations
import KdfProofs.Top.Obligations
import KdfProofs.Top.Sha256
import KdfProofs.Top.HmacSha256
import KdfProofs.Top.Sha512

/-! The release theorems of the library `kdf`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  CryptoProofs.translatedSchedule_obligations
  CryptoProofs.translated_obligations
  CryptoProofs.sha256_computes
  CryptoProofs.sha256_rfc6234
  CryptoProofs.hmac_sha256
  CryptoProofs.sha384_computes
  CryptoProofs.sha384_rfc6234
  CryptoProofs.sha512_computes
  CryptoProofs.sha512_rfc6234
