import TcpEngineRefines.Serial

/-! # Lifting a wire sequence number: the bridge from 64-bit positions to
the spec's integers

The spec keeps sequence positions as unbounded integers and lifts each
received 32-bit value to the position nearest a known one (`liftSeq`).
The engine keeps positions as 64-bit words: the sending side's are the
spec's own, the receiving side's are the spec's plus `2^32`.
`lift_seq_spec` is the bridge: for a base at or above `2^32` (true of
every receiving-side position and of every sending-side position after
the first SYN) and below `2^63`, the engine's lift is the spec's.
`liftSeq_shift` shows the receiving side's offset commutes with lifting.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- RFC 9293 section 3.4 (`TcpSpec.liftSeq`), on the engine's positions. -/
theorem lift_seq_spec (base : U64) (s : U32) (low : 2 ^ 32 ≤ base.val) (high : base.val < 2 ^ 63) :
    control.lift_seq base s ⦃ r => (r.val : Int) = TcpSpec.liftSeq base.val (seq s) ⦄ := by
  unfold control.lift_seq control.CYCLE control.HALF
  have hs : s.val < 2 ^ 32 := by scalar_tac
  step* by scalar_tac
  all_goals
    have hd : d.val = (s.val + 4294967296 - base.val % 4294967296) % 4294967296 := by
      rw [d_post, masked, i4_post, i2_post, i1_post, i_post, i3_post, masked]
      simp [U64.size, U64.numBits]
    have hseq : (seq s).toNat = s.val := by
      simp only [seq, UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt hs
    rw [← TcpSpec.SerialEquivalence.liftSeq_eq]
    simp only [TcpSpec.Before.liftSeq, TcpSpec.Before.modulus, TcpSpec.Before.halfSpace, hseq]
    have h1 : i1.val = 4294967296 := by rw [i1_post]; simp [U64.size, U64.numBits]
    have h5 : i5.val = 2147483648 := by rw [i5_post]; simp [U64.size, U64.numBits]
    split_ifs <;> scalar_tac

/-- Lifting commutes with moving every position by whole cycles: the
receiving side's positions, held at the spec's plus `2^32`, lift to the
spec's lifted positions plus `2^32`. -/
theorem liftSeq_shift (base : Int) (s : TcpSpec.Seq) :
    TcpSpec.liftSeq (base + 4294967296) s = TcpSpec.liftSeq base s + 4294967296 := by
  rw [← TcpSpec.SerialEquivalence.liftSeq_eq]
  simp only [TcpSpec.Before.liftSeq, TcpSpec.Before.modulus, TcpSpec.Before.halfSpace]
  have : ((s.toNat : Int) - (base + 4294967296)) % 4294967296 = ((s.toNat : Int) - base) % 4294967296 := by
    omega
  norm_num at this ⊢
  rw [this]
  omega

#print axioms lift_seq_spec
#print axioms liftSeq_shift

end TcpEngineRefines
