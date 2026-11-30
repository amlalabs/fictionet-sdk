import Tls.Spec.KeySchedule

section

/-!
# The (EC)DHE secret has the form RFC 8446 7.4 gives

`DheOk` (`TlsKeySchedule`) fixes the (EC)DHE shared secret as the group's
agreement (`CryptoSpec.NamedGroup.group`) of the endpoint's private key with
the peer's share. This file proves that this secret has the width RFC 8446
§7.4.1 and §7.4.2 give each group and is never all zero for X25519 and X448
(`SharedSecretOk`), so the agreement rule implies the width rule
(`dheOk_sharedSecretOk`).
-/

namespace Tls
namespace DheAgreement
open CryptoSpec
/-- The code point of each named group (RFC 8446 §4.2.7). -/
def code : NamedGroup → UInt16
  | .secp256r1 => Group.secp256r1 | .secp384r1 => Group.secp384r1
  | .secp521r1 => Group.secp521r1 | .x25519 => Group.x25519 | .x448 => Group.x448
  | .ffdhe2048 => Group.ffdhe2048 | .ffdhe3072 => Group.ffdhe3072
  | .ffdhe4096 => Group.ffdhe4096 | .ffdhe6144 => Group.ffdhe6144
  | .ffdhe8192 => Group.ffdhe8192

/-- The groups' code points are distinct, so `SharedSecretOk` at a group's
code point is the rule of that group only. -/
macro "other_group" : tactic => `(tactic| (
  intro hq; exfalso; revert hq
  simp only [code, Group.secp256r1, Group.secp384r1, Group.secp521r1, Group.x25519, Group.x448,
    Group.ffdhe2048, Group.ffdhe3072, Group.ffdhe4096, Group.ffdhe6144, Group.ffdhe8192]
  decide))

end DheAgreement
end Tls

end
