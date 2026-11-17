module

public import CryptoSpec.Hash

@[expose] public section

/-! # HMAC (RFC 2104)

HMAC of any hash `H`, exactly as RFC 2104 section 2 builds it. The
theorems hold for every hash that meets `HashFn.Valid`. -/

namespace CryptoSpec

open Wire

/-- RFC 2104 section 2 step (1), with the rule of sections 2 and 3 that a key
longer than B octets is first replaced by its hash: the key padded with zero
octets to B octets (K0). -/
def hmacKey (H : HashFn) (key : Bytes) : Bytes :=
  let k := if H.blockLen < key.length then H.digest key else key
  k ++ zeros (H.blockLen - k.length)

/-- RFC 2104 section 2: ipad, the octet 0x36 repeated B times. -/
def ipad (H : HashFn) : Bytes := List.replicate H.blockLen (byte 0x36)

/-- RFC 2104 section 2: opad, the octet 0x5C repeated B times. -/
def opad (H : HashFn) : Bytes := List.replicate H.blockLen (byte 0x5c)

/-- RFC 2104 section 2: H(K XOR opad, H(K XOR ipad, text)), steps (2) to (7). -/
def hmac (H : HashFn) (key text : Bytes) : Bytes :=
  let k0 := hmacKey H key
  H.digest (xorBytes k0 (opad H) ++ H.digest (xorBytes k0 (ipad H) ++ text))

/-- RFC 2104 section 5: HMAC-H-t, the leftmost `t` octets of the HMAC. The
protocols here truncate to whole octets (SSH's hmac-sha1-96 keeps 12). An
untruncated HMAC is `t = L`. -/
def hmacTrunc (H : HashFn) (t : Nat) (key text : Bytes) : Bytes := (hmac H key text).take t

/-- RFC 2104 section 5 recommends (it is not a MUST) that `t` be at least half
the hash output and at least 80 bits. -/
def HmacTruncRecommended (H : HashFn) (t : Nat) : Prop := H.outLen ≤ 2 * t ∧ 10 ≤ t

/-- RFC 2104 section 3 strongly discourages keys shorter than L octets; it is
not a MUST, so `hmac` accepts them. -/
def HmacKeyRecommended (H : HashFn) (key : Bytes) : Prop := H.outLen ≤ key.length

theorem length_hmacKey {H : HashFn} (hv : H.Valid) (key : Bytes) :
    (hmacKey H key).length = H.blockLen := by
  unfold hmacKey
  split
  · simp [hv.length_digest, hv.outLen_le_blockLen]
  · simp; omega

/-- HMAC has the hash's output length. -/
theorem length_hmac {H : HashFn} (hv : H.Valid) (key text : Bytes) :
    (hmac H key text).length = H.outLen := hv.length_digest _

theorem length_hmacTrunc {H : HashFn} (hv : H.Valid) {t : Nat} (ht : t ≤ H.outLen)
    (key text : Bytes) : (hmacTrunc H t key text).length = t := by
  simp [hmacTrunc, length_hmac hv, ht]

/-- An empty key and a key of up to B zero octets are the same HMAC key: all
are padded to B zeros (RFC 2104 section 2 step (1)). -/
theorem hmacKey_zeros (H : HashFn) {n : Nat} (hn : n ≤ H.blockLen) :
    hmacKey H (zeros n) = hmacKey H [] := by
  have h1 : ¬ H.blockLen < (zeros n).length := by simp; omega
  have h2 : ¬ H.blockLen < ([] : Bytes).length := by simp
  simp only [hmacKey, h1, h2, ↓reduceIte]
  simp only [zeros, List.replicate_append_replicate, List.length_replicate, List.length_nil,
    List.nil_append]
  congr 1; omega

end CryptoSpec
