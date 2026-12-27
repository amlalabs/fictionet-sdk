import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Effect.Conn.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow

/-- Refreshing the fast path flags retains the deferred and initial-window bits. -/
theorem refresh_cold_mask_stored_bits {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask bR bM eR eM row = ok { row with incarnation.cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (mask.val &&& conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
  obtain ⟨_, _, run, deferred, kept⟩ := refresh_cold_mask_eval bR bM eR eM row
  have iw :
      ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&& conn.COLD_IW.val =
        conn.COLD_IW.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]
    decide
  refine ⟨_, run, deferred, ?_⟩
  have same := congrArg (fun value : U8 => value.val &&& conn.COLD_IW.val) kept
  simpa only [UScalar.val_and, Nat.and_assoc, iw] using same

#print axioms refresh_cold_mask_stored_bits

/-- A cold-mask refresh keeps the `COLD_LIMITED` bit. -/
theorem refresh_cold_mask_lim_of {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (m : U8)
    (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok { c with incarnation.cold_mask := m }) :
    (m.val &&& conn.COLD_LIMITED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  obtain ⟨i2, _, run, _, kept⟩ := refresh_cold_mask_eval bR bM eR eM c
  rw [run] at h
  have same := congrArg conn.Conn.cold_mask (ok_inj h)
  have km : (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) =
      (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) :=
    (congrArg (· &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) same).symm.trans kept
  have kv := congrArg UScalar.val km
  rw [UScalar.val_and, UScalar.val_and] at kv
  have sixteen : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_LIMITED.val = conn.COLD_LIMITED.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]; decide
  rw [← sixteen, ← Nat.and_assoc, ← Nat.and_assoc, kv]

/-- A cold-mask refresh keeps the `COLD_IW` bit. -/
theorem refresh_cold_mask_iw_of {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (m : U8)
    (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok { c with incarnation.cold_mask := m }) :
    (m.val &&& conn.COLD_IW.val) = (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
  obtain ⟨i2, _, run, _, kept⟩ := refresh_cold_mask_eval bR bM eR eM c
  rw [run] at h
  have same := congrArg conn.Conn.cold_mask (ok_inj h)
  have km : (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) =
      (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) :=
    (congrArg (· &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) same).symm.trans kept
  have kv := congrArg UScalar.val km
  rw [UScalar.val_and, UScalar.val_and] at kv
  have eight : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_IW.val = conn.COLD_IW.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]; decide
  rw [← eight, ← Nat.and_assoc, ← Nat.and_assoc, kv]

theorem refresh_cold_mask_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask bR bM eR eM row = ok { row with incarnation.cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨mask, run, deferred, _⟩ := refresh_cold_mask_stored_bits bR bM eR eM row
  exact ⟨mask, run, deferred⟩

#print axioms refresh_cold_mask_spec
end TcpLayerTopTimersTickRow
