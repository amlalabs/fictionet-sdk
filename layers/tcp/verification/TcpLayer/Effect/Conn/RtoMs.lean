import FictionetLayerTcp
import CoreProofs.Effect.Rtt.Rto
import TcpLayer.Effect.Seq.Constants
import Library

/-! # `Conn::rto_ms`, the one place proofs read it

`rto_ms` answers the row's retransmission timeout in milliseconds as a
`u64`: the RTO estimator's value, `FAR` when that does not fit (`rtoMs`).
`rto_ms_eq` is the only proof that unfolds `conn.Conn.rto_ms`; it reads the
estimator through `CoreEffect.Rtt.rto_eq`. `rtoMs_val` is its value as a
number, `rto_ms_val` reads it off a run and `rto_ms_exists` gives the run
with it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row's RTO in milliseconds, `FAR` when it does not fit in a `u64`. -/
def rtoMs (row : conn.Conn B E) : U64 :=
  if row.incarnation.rtt.rto > UScalar.cast .U128 seq.FAR then seq.FAR
  else UScalar.cast .U64 row.incarnation.rtt.rto

/-- The effect lemma of `Conn::rto_ms`. -/
theorem rto_ms_eq (row : conn.Conn B E) : conn.Conn.rto_ms iR iM eR eM row = ok (rtoMs row) := by
  unfold conn.Conn.rto_ms rtoMs
  simp only [CoreEffect.Rtt.rto_eq, lift, bind_ok]
  split <;> rfl

theorem rtoMs_val (row : conn.Conn B E) :
    (rtoMs row).val = min row.incarnation.rtt.rto.val seq.FAR.val := by
  have castFar : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq, seq.FAR_val]; rfl
  unfold rtoMs
  split
  · rename_i over
    have : (UScalar.cast .U128 seq.FAR).val < row.incarnation.rtt.rto.val := over
    omega
  · rename_i within
    have : ¬ (UScalar.cast .U128 seq.FAR).val < row.incarnation.rtt.rto.val := within
    have fits : row.incarnation.rtt.rto.val < 2 ^ UScalarTy.U64.numBits := by
      have : seq.FAR.val < 2 ^ UScalarTy.U64.numBits := by rw [seq.FAR_val]; decide
      omega
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt fits]
    omega

theorem rtoMs_val_of_bounded (row : conn.Conn B E) (bound : row.incarnation.rtt.rto.val ≤ 60000) :
    (rtoMs row).val = row.incarnation.rtt.rto.val := by
  have cap : 60000 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
  exact (rtoMs_val row).trans (Nat.min_eq_left (bound.trans cap))

/-- A run of `rto_ms` answers the RTO, capped at `FAR`. -/
theorem rto_ms_val (row : conn.Conn B E) (rto : U64)
    (run : conn.Conn.rto_ms iR iM eR eM row = ok rto) :
    rto.val = min row.incarnation.rtt.rto.val seq.FAR.val := by
  rw [rto_ms_eq] at run
  rw [← Library.ok_inj run]
  exact rtoMs_val row

/-- `rto_ms` always answers, with the RTO capped at `FAR`. -/
theorem rto_ms_exists (row : conn.Conn B E) :
    ∃ rto : U64, conn.Conn.rto_ms iR iM eR eM row = ok rto ∧
      rto.val = min row.incarnation.rtt.rto.val seq.FAR.val :=
  ⟨rtoMs row, rto_ms_eq iR iM eR eM row, rtoMs_val row⟩

end TcpEffect
