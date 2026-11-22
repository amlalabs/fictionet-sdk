import SshMessageWire

/-! # RSA host keys and signatures: facts about the spec readers

Spec-only facts used by `SshHostKey.lean`: `decodeHostKey` and
`decodeSignature` on the "ssh-rsa" formats of RFC 4253 section 6.6, and the
sign of a minimal mpint (RFC 4251 section 5). This file imports no
translation. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace SshHostKeyFacts

open Ssh Ssh.WireProps Ssh.MessageWireProps

/-! ## The spec's readers on these formats -/

theorem dec_rsa (e n : Int) (he : (mpintBytes e).length < 2 ^ 32)
    (hn : (mpintBytes n).length < 2 ^ 32) :
    decodeHostKey (encStr (nm "ssh-rsa") ++ (encMpint e ++ encMpint n)) = .ok (some (.rsa e n)) := by
  have h1 : ¬ nm "ssh-rsa" = nm "ssh-dss" := by decide
  have hl : (nm "ssh-rsa").length < 2 ^ 32 := by decide
  unfold decodeHostKey
  simp only [StateT.run', bind, StateT.bind, pStr_enc _ _ hl, Except.bind, h1, ↓reduceIte,
    pMpint_enc _ _ he, pMpint_enc' _ hn, pEnd_ok, pure, StateT.pure, Except.pure, Functor.map,
    StateT.map, Except.map]

theorem inv_rsa (S : Bytes) (e n : Int) (h : decodeHostKey S = .ok (some (.rsa e n))) :
    S = encStr (nm "ssh-rsa") ++ (encMpint e ++ encMpint n) ∧ (mpintBytes e).length < 2 ^ 32 ∧
      (mpintBytes n).length < 2 ^ 32 := by
  unfold decodeHostKey at h
  rw [run'_ok] at h
  obtain ⟨r0, h⟩ := h
  rw [bind_ok] at h
  obtain ⟨id, s1, h1, h⟩ := h
  rw [pStr_iff] at h1
  obtain ⟨rfl, hid⟩ := h1
  split_ifs at h with c1 c2 c3 c4
  · simp only [bind_ok, pMpint_iff, pEnd_iff, pure_ok, Option.some.injEq, reduceCtorEq, and_false,
      false_and, exists_false] at h
  · subst c2
    simp only [bind_ok, pMpint_iff, pEnd_iff, pure_ok, Option.some.injEq, HostKey.rsa.injEq] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    exact ⟨by simp only [List.append_nil], ‹_›, ‹_›⟩
  · simp only [bind_ok, pStr_iff, pEnd_iff, pure_ok, Option.some.injEq, reduceCtorEq, and_false,
      false_and, exists_false] at h
  · simp only [bind_ok, pStr_iff, pEnd_iff, pure_ok, Option.some.injEq, reduceCtorEq, and_false,
      false_and, exists_false] at h
  · simp only [pure_ok, reduceCtorEq, false_and] at h

theorem dec_sig (f s : Bytes) (hf : f.length < 2 ^ 32) (hs : s.length < 2 ^ 32) :
    decodeSignature (encStr f ++ encStr s) = .ok ⟨f, s⟩ := by
  unfold decodeSignature
  simp only [StateT.run', bind, StateT.bind, pStr_enc _ _ hf, pStr_enc' _ hs, Except.bind, pEnd_ok,
    pure, StateT.pure, Except.pure, Functor.map, StateT.map, Except.map]

theorem inv_sig (S : Bytes) (sig : Signature) (h : decodeSignature S = .ok sig) :
    S = encStr sig.format ++ encStr sig.blob ∧ sig.format.length < 2 ^ 32 ∧
      sig.blob.length < 2 ^ 32 := by
  unfold decodeSignature at h
  rw [run'_ok] at h
  obtain ⟨r0, h⟩ := h
  simp only [bind_ok, pStr_iff, pEnd_iff, pure_ok] at h
  casesm* _ ∧ _, ∃ _, _
  subst_vars
  exact ⟨by simp only [List.append_nil], ‹_›, ‹_›⟩

theorem u8_le_128 (b : UInt8) : (128 : UInt8) ≤ b ↔ 128 ≤ b.toNat := by
  rw [UInt8.le_iff_toNat_le]
  rfl

theorem u8_lt_128 (b : UInt8) : b < (128 : UInt8) ↔ b.toNat < 128 := by
  rw [UInt8.lt_iff_toNat_lt]
  rfl

theorem twos_neg (b : UInt8) (r : Bytes) (h : 128 ≤ b) : twosVal (b :: r) < 0 := by
  have hlt := beVal_lt (b :: r)
  have hp : (256 : Nat) ^ (b :: r).length = 2 ^ (8 * (b :: r).length) := by
    rw [Nat.pow_mul]
  simp only [twosVal, h, ↓reduceIte]
  omega

theorem beVal_pos (b : UInt8) (r : Bytes) (h : 0 < b.toNat) : 0 < beVal (b :: r) := by
  rw [beVal_cons]
  have : 0 < b.toNat * 256 ^ r.length := Nat.mul_pos h (Nat.pow_pos (by omega))
  omega

theorem twos_pos_cons (b : UInt8) (r : Bytes) (h : b < 128) (hm : mpintMinimal (b :: r) = true) :
    0 < twosVal (b :: r) := by
  have hn : ¬ (128 : UInt8) ≤ b := by
    rw [u8_le_128]
    rw [u8_lt_128] at h
    omega
  simp only [twosVal, hn, ↓reduceIte]
  by_cases hz : b.toNat = 0
  · have hb0 : b = 0 := UInt8.toNat_inj.mp (by simpa using hz)
    subst hb0
    cases r with
    | nil => simp [mpintMinimal] at hm
    | cons c r' =>
      have hm' : 128 ≤ c := by simpa [mpintMinimal] using hm
      rw [u8_le_128] at hm'
      have hc := beVal_pos c r' (by omega)
      rw [beVal_cons]
      simp only [UInt8.toNat_zero, Nat.zero_mul, Nat.zero_add]
      omega
  · have := beVal_pos b r (by omega)
    omega

/-- A minimal mpint is positive exactly when it has a first octet below
0x80. -/
theorem twos_pos (d : Bytes) (hm : mpintMinimal d = true) :
    0 < twosVal d ↔ ∃ b r, d = b :: r ∧ b < 128 := by
  cases d with
  | nil => simp [twosVal]
  | cons b r =>
    by_cases h128 : 128 ≤ b
    · have := twos_neg b r h128
      constructor
      · intro h
        omega
      · rintro ⟨b', r', he, hb'⟩
        cases he
        rw [u8_le_128] at h128
        rw [u8_lt_128] at hb'
        omega
    · have hb' : b < 128 := by
        rw [u8_le_128] at h128
        rw [u8_lt_128]
        omega
      exact ⟨fun _ => ⟨b, r, rfl, hb'⟩, fun _ => twos_pos_cons b r hb' hm⟩

/-- A minimal mpint is the RFC spec's encoding of its value. -/
theorem encStr_minimal (d : Bytes) (hm : mpintMinimal d = true) : encStr d = encMpint (twosVal d) := by
  unfold encMpint
  rw [← mpint_unique (twosVal d) d ⟨hm, rfl⟩]

end SshHostKeyFacts
