module
public import CryptoSpec.Hkdf

@[expose] public section

/-! # SSH key derivation (RFC 4253 section 7.2)

The six keys of an SSH key exchange, for any hash. The hash is the key
exchange method's ("The same hash algorithm MUST be used in key
derivation", RFC 4253 7.2); the SSH specification picks it. `k` is the shared secret K
already encoded as an mpint (RFC 4251 5), which is SSH's encoding and is
defined there. -/

namespace CryptoSpec

open Wire

/-- RFC 4253 7.2: the six derived values. -/
inductive SshKeyUse where
  /-- Initial IV client to server, "A". -/
  | ivClientToServer
  /-- Initial IV server to client, "B". -/
  | ivServerToClient
  /-- Encryption key client to server, "C". -/
  | encClientToServer
  /-- Encryption key server to client, "D". -/
  | encServerToClient
  /-- Integrity key client to server, "E". -/
  | macClientToServer
  /-- Integrity key server to client, "F". -/
  | macServerToClient
  deriving DecidableEq, Repr

/-- RFC 4253 7.2: "A" is "the single character A, ASCII 65", and so on to
"F", encoded as a byte. -/
def SshKeyUse.letter : SshKeyUse → Wire.Byte
  | .ivClientToServer => byte 65
  | .ivServerToClient => byte 66
  | .encClientToServer => byte 67
  | .encServerToClient => byte 68
  | .macClientToServer => byte 69
  | .macServerToClient => byte 70

/-- RFC 4253 7.2: extend the key `m` times: "computing HASH of the
concatenation of K and H and the entire key so far, and appending the
resulting bytes". -/
def sshExtend (H : HashFn) (k h : Bytes) : Nat → Bytes → Bytes
  | 0, key => key
  | m + 1, key => sshExtend H k h m (key ++ H.digest (k ++ h ++ key))

/-- RFC 4253 7.2: K1 = HASH(K || H || X || session_id); K2 = HASH(K || H ||
K1); K3 = HASH(K || H || K1 || K2); key = K1 || K2 || K3 || ...; "Key data
MUST be taken from the beginning of the hash output", `need` octets. -/
def sshKey (H : HashFn) (k h : Bytes) (use : SshKeyUse) (sessionId : Bytes) (need : Nat) :
    Bytes :=
  (sshExtend H k h (hkdfBlockCount H need - 1) (H.digest (k ++ h ++ [use.letter] ++ sessionId))).take
    need

theorem sshExtend_succ (H : HashFn) (k h : Bytes) (m : Nat) (key : Bytes) :
    sshExtend H k h (m + 1) key =
      sshExtend H k h m key ++ H.digest (k ++ h ++ sshExtend H k h m key) := by
  induction m generalizing key with
  | zero => rfl
  | succ m ih => rw [sshExtend, ih, sshExtend]

theorem length_sshExtend {H : HashFn} (hv : H.Valid) (k h : Bytes) (m : Nat) (key : Bytes) :
    (sshExtend H k h m key).length = key.length + m * H.outLen := by
  induction m with
  | zero => simp [sshExtend]
  | succ m ih => rw [sshExtend_succ, List.length_append, ih, hv.length_digest, Nat.succ_mul]; omega

theorem sshExtend_prefix (H : HashFn) (k h : Bytes) (key : Bytes) {m m' : Nat} (hm : m ≤ m') :
    sshExtend H k h m key <+: sshExtend H k h m' key := by
  induction m' with
  | zero => rw [Nat.le_zero.mp hm]
  | succ m' ih =>
    rcases Nat.lt_or_eq_of_le hm with hm | hm
    · exact (ih (by omega)).trans (by rw [sshExtend_succ]; exact List.prefix_append _ _)
    · rw [hm]

theorem need_le_sshRounds {H : HashFn} (hv : H.Valid) (need : Nat) :
    need ≤ H.outLen + (hkdfBlockCount H need - 1) * H.outLen := by
  have h := le_hkdfBlocks_mul hv need
  rw [Nat.sub_one_mul]
  rcases Nat.eq_zero_or_pos (hkdfBlockCount H need) with h0 | h0
  · rw [h0] at h ⊢; simp at h; omega
  · have : H.outLen ≤ hkdfBlockCount H need * H.outLen := Nat.le_mul_of_pos_left _ h0
    omega

/-- Each derived key has exactly the requested length. -/
theorem length_sshKey {H : HashFn} (hv : H.Valid) (k h : Bytes) (use : SshKeyUse)
    (sessionId : Bytes) (need : Nat) : (sshKey H k h use sessionId need).length = need := by
  simp only [sshKey, List.length_take, length_sshExtend hv, hv.length_digest]
  exact Nat.min_eq_left (need_le_sshRounds hv need)

/-- A key no longer than the hash is the start of K1 = HASH(K || H || X ||
session_id) (RFC 4253 7.2). -/
theorem sshKey_short (H : HashFn) (k h : Bytes) (use : SshKeyUse) (sessionId : Bytes)
    {need : Nat} (hn : need ≤ H.outLen) :
    sshKey H k h use sessionId need = (H.digest (k ++ h ++ [use.letter] ++ sessionId)).take need := by
  have : hkdfBlockCount H need - 1 = 0 := by
    unfold hkdfBlockCount
    rcases Nat.eq_zero_or_pos H.outLen with h0 | h0
    · simp [h0]
    · have : (need + H.outLen - 1) / H.outLen < 2 :=
        Nat.div_lt_of_lt_mul (by omega)
      omega
  simp [sshKey, this, sshExtend]

/-- Keys of different lengths for the same use agree on their common start:
"the key is taken from the beginning of this value". -/
theorem sshKey_prefix {H : HashFn} (hv : H.Valid) (k h : Bytes) (use : SshKeyUse)
    (sessionId : Bytes) {need need' : Nat} (hn : need ≤ need') :
    sshKey H k h use sessionId need = (sshKey H k h use sessionId need').take need := by
  set key := H.digest (k ++ h ++ [use.letter] ++ sessionId)
  obtain ⟨t, ht⟩ := sshExtend_prefix H k h key
    (Nat.sub_le_sub_right (hkdfBlocks_mono H hn) 1)
  have hlen : need ≤ (sshExtend H k h (hkdfBlockCount H need - 1) key).length := by
    rw [length_sshExtend hv, hv.length_digest]; exact need_le_sshRounds hv need
  simp only [sshKey, List.take_take, Nat.min_eq_left hn]
  change (sshExtend H k h (hkdfBlockCount H need - 1) key).take need =
    (sshExtend H k h (hkdfBlockCount H need' - 1) key).take need
  rw [← ht, List.take_append_of_le_length hlen]

end CryptoSpec
