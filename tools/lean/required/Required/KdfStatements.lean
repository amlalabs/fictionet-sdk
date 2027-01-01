import StatementPin
import KdfProofs.Top.Sha256
import KdfProofs.Top.HmacSha256
import KdfProofs.Top.Sha512

/-! The statement pins of the SHA-2 proofs in `kdf`: for each statement,
and for each file that holds a part of its text, the hash of the definitions
it rests on outside the translation of the Rust. -/

/--
info: CryptoSpec.Bytes 9163697218078494724
CryptoSpec.Hash 11295537803975532264
CryptoSpec.Obligations 9033713502179508713
Entropy 7510503525467486689
KdfProofs.Top.Sha256 5196792672147030009
WirePrelude 6090704387209411808
-/
#guard_msgs in
#statement_pin CryptoProofs.sha256_computes

/--
info: CryptoSpec.Bytes 15733273421125120955
CryptoSpec.Obligations 3756785408574528124
Entropy 7510503525467486689
KdfProofs.Top.Sha256 449463428419621235
WirePrelude 10196765078988441535
-/
#guard_msgs in
#statement_pin CryptoProofs.sha256_rfc6234

/--
info: CryptoSpec.Bytes 16891557488447686628
CryptoSpec.Hash 8728306378231678820
CryptoSpec.Hmac 13464851157837935261
KdfProofs.Top.HmacSha256 6359428227168899955
WirePrelude 6090704387209411808
-/
#guard_msgs in
#statement_pin CryptoProofs.hmac_sha256

/--
info: CryptoSpec.Bytes 9163697218078494724
CryptoSpec.Hash 8891992064657798696
CryptoSpec.Obligations 9033713502179508713
Entropy 7510503525467486689
KdfProofs.Top.Sha512 4260284791491600631
WirePrelude 6090704387209411808
-/
#guard_msgs in
#statement_pin CryptoProofs.sha384_computes

/--
info: CryptoSpec.Bytes 15733273421125120955
CryptoSpec.Obligations 3756785408574528124
Entropy 7510503525467486689
KdfProofs.Top.Sha512 5403970363560911145
WirePrelude 10196765078988441535
-/
#guard_msgs in
#statement_pin CryptoProofs.sha384_rfc6234

/--
info: CryptoSpec.Bytes 9163697218078494724
CryptoSpec.Hash 11714351448791559204
CryptoSpec.Obligations 9033713502179508713
Entropy 7510503525467486689
KdfProofs.Top.Sha512 14964008412971273416
WirePrelude 6090704387209411808
-/
#guard_msgs in
#statement_pin CryptoProofs.sha512_computes

/--
info: CryptoSpec.Bytes 15733273421125120955
CryptoSpec.Obligations 3756785408574528124
Entropy 7510503525467486689
KdfProofs.Top.Sha512 3863233562942766419
WirePrelude 10196765078988441535
-/
#guard_msgs in
#statement_pin CryptoProofs.sha512_rfc6234
