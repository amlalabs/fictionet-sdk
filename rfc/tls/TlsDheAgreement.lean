import TlsKeySchedule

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

/-- The byte length of a prime from the bit length bounds. -/
theorem ffdheLen_of {p m : Nat} (h1 : 2 ^ m ≤ p) (h2 : p < 2 ^ (m + 1)) :
    ffdheLen p = (m + 8) / 8 := by
  unfold ffdheLen
  rw [(Nat.log2_eq_iff (by have := Nat.one_le_two_pow (n := m); omega)).2 ⟨h1, h2⟩]

/-! RFC 7919 Appendix A: the primes are 2048 to 8192 bits, so their
shared secrets are 256 to 1024 octets. -/

set_option exponentiation.threshold 8192 in
theorem ffdheLen_2048 : ffdheLen CryptoSpec.ffdhe2048P = 256 :=
  ffdheLen_of (m := 2047) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
set_option exponentiation.threshold 8192 in
theorem ffdheLen_3072 : ffdheLen CryptoSpec.ffdhe3072P = 384 :=
  ffdheLen_of (m := 3071) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
set_option exponentiation.threshold 8192 in
theorem ffdheLen_4096 : ffdheLen CryptoSpec.ffdhe4096P = 512 :=
  ffdheLen_of (m := 4095) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
set_option exponentiation.threshold 8192 in
theorem ffdheLen_6144 : ffdheLen CryptoSpec.ffdhe6144P = 768 :=
  ffdheLen_of (m := 6143) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
set_option exponentiation.threshold 8192 in
theorem ffdheLen_8192 : ffdheLen CryptoSpec.ffdhe8192P = 1024 :=
  ffdheLen_of (m := 8191) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

theorem length_ofWire (s : Wire.Bytes) : (ofWire s).length = s.length := by simp [ofWire]

/-- An octet string that is not all zero stays so as TLS octets. -/
theorem ofWire_ne_zeros {s : Wire.Bytes} {n : Nat} (h : isAllZero s = false) :
    ofWire s ≠ List.replicate n 0 := by
  intro he
  simp only [isAllZero, List.all_eq_false, beq_iff_eq] at h
  obtain ⟨b, hb, hne⟩ := h
  have hm : b.val.toUInt8 ∈ ofWire s := List.mem_map.2 ⟨b, hb, rfl⟩
  rw [he] at hm
  have h0 := (List.mem_replicate.1 hm).2
  have hlt : b.val < 256 := b.hBounds
  apply hne
  have := congrArg UInt8.toNat h0
  simp [Nat.mod_eq_of_lt hlt] at this
  exact this

/-- The code point of each named group (RFC 8446 §4.2.7). -/
def code : NamedGroup → UInt16
  | .secp256r1 => Group.secp256r1 | .secp384r1 => Group.secp384r1
  | .secp521r1 => Group.secp521r1 | .x25519 => Group.x25519 | .x448 => Group.x448
  | .ffdhe2048 => Group.ffdhe2048 | .ffdhe3072 => Group.ffdhe3072
  | .ffdhe4096 => Group.ffdhe4096 | .ffdhe6144 => Group.ffdhe6144
  | .ffdhe8192 => Group.ffdhe8192

theorem namedGroup_code {g : UInt16} {ng : NamedGroup} (hg : namedGroup g = some ng) :
    g = code ng := by
  unfold namedGroup at hg
  split_ifs at hg <;> cases hg <;> assumption

/-- The groups' code points are distinct, so `SharedSecretOk` at a group's
code point is the rule of that group only. -/
macro "other_group" : tactic => `(tactic| (
  intro hq; exfalso; revert hq
  simp only [code, Group.secp256r1, Group.secp384r1, Group.secp521r1, Group.x25519, Group.x448,
    Group.ffdhe2048, Group.ffdhe3072, Group.ffdhe4096, Group.ffdhe6144, Group.ffdhe8192]
  decide))

/-- §7.4.1, §7.4.2: every shared secret a named group's agreement gives has
the form `SharedSecretOk` states for that group. -/
theorem agree_sharedSecretOk {g : UInt16} {ng : NamedGroup} (hg : namedGroup g = some ng)
    {priv peer s : Wire.Bytes} (h : ng.group.agree priv peer = some s) :
    SharedSecretOk g (ofWire s) := by
  have hl := (NamedGroup.group_sound ng).length_agree _ _ _ h
  rw [namedGroup_code hg]
  unfold SharedSecretOk
  simp only [length_ofWire, hl]
  cases ng
  case secp256r1 =>
    exact ⟨fun _ => rfl, by other_group, by other_group, by other_group, by other_group,
      by other_group, by other_group, by other_group, by other_group, by other_group⟩
  case secp384r1 =>
    exact ⟨by other_group, fun _ => rfl, by other_group, by other_group, by other_group,
      by other_group, by other_group, by other_group, by other_group, by other_group⟩
  case secp521r1 =>
    exact ⟨by other_group, by other_group, fun _ => rfl, by other_group, by other_group,
      by other_group, by other_group, by other_group, by other_group, by other_group⟩
  case x25519 =>
    exact ⟨by other_group, by other_group, by other_group,
      fun _ => ⟨rfl, ofWire_ne_zeros (tlsX25519Group_nonzero h)⟩, by other_group,
      by other_group, by other_group, by other_group, by other_group, by other_group⟩
  case x448 =>
    exact ⟨by other_group, by other_group, by other_group, by other_group,
      fun _ => ⟨rfl, ofWire_ne_zeros (tlsX448Group_nonzero h)⟩,
      by other_group, by other_group, by other_group, by other_group, by other_group⟩
  case ffdhe2048 =>
    exact ⟨by other_group, by other_group, by other_group, by other_group, by other_group,
      fun _ => ffdheLen_2048, by other_group, by other_group, by other_group, by other_group⟩
  case ffdhe3072 =>
    exact ⟨by other_group, by other_group, by other_group, by other_group, by other_group,
      by other_group, fun _ => ffdheLen_3072, by other_group, by other_group, by other_group⟩
  case ffdhe4096 =>
    exact ⟨by other_group, by other_group, by other_group, by other_group, by other_group,
      by other_group, by other_group, fun _ => ffdheLen_4096, by other_group, by other_group⟩
  case ffdhe6144 =>
    exact ⟨by other_group, by other_group, by other_group, by other_group, by other_group,
      by other_group, by other_group, by other_group, fun _ => ffdheLen_6144, by other_group⟩
  case ffdhe8192 =>
    exact ⟨by other_group, by other_group, by other_group, by other_group, by other_group,
      by other_group, by other_group, by other_group, by other_group, fun _ => ffdheLen_8192⟩

/-- The agreement rule `DheOk` implies the width rule: whenever a
ServerHello carries a key share, the (EC)DHE secret has the form
`SharedSecretOk` gives its group (§7.4.1, §7.4.2). -/
theorem dheOk_sharedSecretOk {inp : ScheduleInputs} {localServer : Bool}
    {history : List HandshakeEvent} (h : DheOk inp localServer history) :
    ∀ sh ∈ historyServerHellos history, ¬ sh.IsRetry →
      (¬ HasExt sh.exts ExtType.keyShare ∧ inp.dhe = none) ∨
      ∃ (e : KeyShareEntry) (s : Bytes), ExtIs sh.exts ExtType.keyShare keyShareSH e ∧
        inp.dhe = some s ∧ SharedSecretOk e.group s := by
  intro sh hsh hr
  rcases h sh hsh hr with h | ⟨e, ng, _, _, _, _, s, he, hg, _, _, _, _, _, _, _, hs, hd⟩
  · exact .inl h
  · exact .inr ⟨e, ofWire s, he, hd, agree_sharedSecretOk hg hs⟩

end DheAgreement
end Tls
