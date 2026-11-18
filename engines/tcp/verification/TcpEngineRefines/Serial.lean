import TcpEngineRefines.Basic
import TcpSerialEquivalence
import TcpEngineSerialEquivalence

/-! # Serial arithmetic: the engine's 64-bit modular differences are the
spec's 32-bit wrapping subtraction

The engine computes `(t - s) mod 2^32` as `(t + 2^32 - s) & (2^32 - 1)`
on 64-bit words, which never overflows or underflows. `wrap_diff` is the
bridge to the spec's `UInt32` subtraction; every comparison below is the
spec's, for every pair of wire values.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- The bridge: the spec's wrapping difference of two wire values. -/
theorem wrap_diff (s t : Nat) (hs : s < 2 ^ 32) (ht : t < 2 ^ 32) :
    (UInt32.ofNat t - UInt32.ofNat s).toNat = (t + 4294967296 - s) % 4294967296 := by
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt ht]
  norm_num
  omega

/-- The engine's mask keeps the low 32 bits. -/
theorem masked (x : U64) : (x &&& 4294967295#u64).val = x.val % 4294967296 := by
  have := Nat.and_two_pow_sub_one_eq_mod x.val 32
  norm_num at this
  simpa using this

/-- `TcpProtoSpec.lt32`: `s` before `t`, within half a cycle. -/
theorem lt32_spec (s t : U32) :
    rules.lt32 s t ⦃ r => r = TcpProtoSpec.lt32 (seq s) (seq t) ⦄ := by
  unfold rules.lt32 control.CYCLE control.HALF
  have hs : s.val < 2 ^ 32 := by scalar_tac
  have ht : t.val < 2 ^ 32 := by scalar_tac
  step* by scalar_tac
  have hd : d.val = (t.val + 4294967296 - s.val) % 4294967296 := by
    rw [d_post, masked, i4_post, i2_post, i1_post, i_post, i3_post]
    simp [U64.size, U64.numBits]
  have h5 : i5.val = 2147483648 := by rw [i5_post]; simp [U64.size, U64.numBits]
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  simp only [TcpProtoSpec.Before.lt32, seq, wrap_diff s.val t.val hs ht, ← hd]
  simp [UScalar.lt_equiv, h5]

/-- RFC 7323 section 5.2 (`TcpSpec.olderTimestamp`). -/
theorem older_timestamp_spec (a b : U32) :
    control.older_timestamp a b ⦃ r => r = TcpSpec.olderTimestamp (seq a) (seq b) ⦄ := by
  unfold control.older_timestamp control.CYCLE control.HALF
  have ha : a.val < 2 ^ 32 := by scalar_tac
  have hb : b.val < 2 ^ 32 := by scalar_tac
  step* by scalar_tac
  have hd : d.val = (b.val + 4294967296 - a.val) % 4294967296 := by
    rw [d_post, masked, i4_post, i2_post, i1_post, i_post, i3_post]
    simp [U64.size, U64.numBits]
  have h5 : i5.val = 2147483648 := by rw [i5_post]; simp [U64.size, U64.numBits]
  rw [← TcpSpec.SerialEquivalence.olderTimestamp_eq]
  simp only [TcpSpec.Before.olderTimestamp, TcpSpec.Before.halfSpace, seq, wrap_diff a.val b.val ha hb, ← hd]
  simp [UScalar.lt_equiv, h5]

/-- Distinct wire values stay distinct as the spec's `UInt32`. -/
theorem seq_eq (s t : U32) : (seq s = seq t) ↔ s = t := by
  constructor
  · intro h
    have := congrArg UInt32.toNat h
    simp only [seq, UInt32.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)] at this
    exact UScalar.eq_of_val_eq this
  · intro h; rw [h]

/-- `TcpProtoSpec.le32`. -/
theorem le32_spec (s t : U32) :
    rules.le32 s t ⦃ r => r = TcpProtoSpec.le32 (seq s) (seq t) ⦄ := by
  obtain ⟨b, hb, hv⟩ := TableProofs.ok_of_spec (lt32_spec s t)
  unfold rules.le32
  rw [hb]
  simp only [bind_ok, spec_ok, TcpProtoSpec.le32, hv]
  by_cases e : s = t
  · simp [e]
  · have : ¬ seq s = seq t := fun h => e ((seq_eq s t).mp h)
    simp [e, this]

#print axioms wrap_diff
#print axioms lt32_spec
#print axioms le32_spec
#print axioms older_timestamp_spec

end TcpEngineRefines
