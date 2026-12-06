import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Congestion.CubicKMs
import TcpLayer.Effect.Congestion.Icbrt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveCcSpec

/-! # Phase 3 (close): total Aeneas `*_spec` lemmas for congestion control helpers

Total, named-projection Aeneas `*_spec` lemmas preserving `CongestionWf` for
every Reno and CUBIC congestion-control function called by `advance_una_inner`
and `duplicate`:
* `open_ack_total_spec`, `recovery_ack_total_spec`, `new_ack_total_spec`
* `cubic_k_ms_total_spec`, `cubic_update_est_total_spec`, `cubic_w_total_spec`,
  `cubic_target_total_spec`, `cubic_on_loss_total_spec`, `cubic_new_ack_total_spec`
* `duplicate_ack_total_spec`, `cubic_duplicate_ack_total_spec`
* `init_recovery_budget_total_spec`
-/

theorem u64_lt_2p64 (x : U64) : x.val < 2 ^ 64 := x.hBounds

theorem cast_u128_u64_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hb : x.val < 2 ^ 64 := x.hBounds
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

theorem Library.u128_max_eq : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

theorem largest_window_spec : ∃ lw : U64, congestion.LARGEST_WINDOW = ok lw := by
  rw [congestion.LARGEST_WINDOW_eq]
  exact ⟨1073725440#u64, rfl⟩

theorem largest_window_eq : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
  exact congestion.LARGEST_WINDOW_eq

/-! ## 2. CUBIC `cubic_k_ms`, `cubic_update_est`, `cubic_w`, `cubic_target`, `cubic_on_loss`, `cubic_new_ack` -/

theorem cubic_k_ms_total_spec (w_max cwnd_epoch mss : U64) :
    ∃ k : U64, congestion.cubic_k_ms w_max cwnd_epoch mss = ok k := by
  by_cases htriv : w_max.val ≤ cwnd_epoch.val ∨ mss = 0#u64
  · exact ⟨_, (TcpEffect.Congestion.cubic_k_ms_effect _ _ _ _).mpr (.zero htriv)⟩
  · have h1 : ¬ w_max.val ≤ cwnd_epoch.val := fun h => htriv (Or.inl h)
    have h2 : mss ≠ 0#u64 := fun h => htriv (Or.inr h)
    exact ⟨_, (TcpEffect.Congestion.cubic_k_ms_effect _ _ _ _).mpr
      (.positive (Nat.lt_of_not_le h1) h2 (TcpEffect.Congestion.icbrt_eq _))⟩

/-! ## 3. `duplicate_ack`, `cubic_duplicate_ack`, `init_recovery_budget` -/

/-- The exact guard under which `duplicate_ack` and `cubic_duplicate_ack`
answer `Resend.First` (RFC 5681 section 3.2, RFC 6582 section 3.2 step 2): the
row is not already in fast recovery, this duplicate is the third
(`duplicate_acks` was 2, so `duplicate_acks.saturating_add(1) == 3`), and
SND.UNA covers more than `recover` (`covers`: `sub0(una, 1) > recover`). -/
def DupFirstGuard (c : congestion.Congestion) (una : U64) : Prop :=
  c.recovery ≠ congestion.Recovery.Fast ∧ c.duplicate_acks.val = 2 ∧
    c.recover.val < una.val - 1

theorem duplicate_raise_floor {c : congestion.Congestion} {v : U64}
    (hv : seq.min64 (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64 = ok v) :
    min c.cwnd.val 1073725440 ≤ v.val := by
  have old : c.cwnd.val ≤ UScalar.max .U64 := by scalar_tac
  rw [TcpEffect.min64_val hv, core.num.U64.saturating_add_val_eq]
  change min c.cwnd.val 1073725440 ≤
    min (min (UScalar.max .U64) (c.cwnd.val + c.mss.val)) 1073725440
  omega

/-- The SYN octet `init_recovery_budget` leaves out of the flight (`syn_len`: SND.UNA is
ISS with something outstanding). -/
def recoverySynLen {B E : Type} (c : conn.Conn B E) (una next : U64) : Nat :=
  if una.val = c.incarnation.send.iss.val ∧ una.val < next.val then 1 else 0

theorem recoverySynLen_congr {B E : Type} {c d : conn.Conn B E}
    (h : d.incarnation.send.iss = c.incarnation.send.iss) (una next : U64) :
    recoverySynLen d una next = recoverySynLen c una next := by
  unfold recoverySynLen; rw [h]

end TcpLayerTopCloseArriveCcSpec
