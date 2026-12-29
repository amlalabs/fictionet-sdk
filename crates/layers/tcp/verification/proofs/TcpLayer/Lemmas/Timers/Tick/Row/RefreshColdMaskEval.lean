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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Conn.RefreshColdMask

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow

theorem refresh_cold_mask_eval {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ i2 : U8,
      (UScalar.cast_fromBool .U8 (coldRx c)) <<< 1#i32 = ok i2 ∧
      conn.Conn.refresh_cold_mask bR bM eR eM c =
        ok { c with incarnation.cold_mask := ((UScalar.cast_fromBool .U8 (coldTx c)) ||| i2) |||
          (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) } ∧
      ((((UScalar.cast_fromBool .U8 (coldTx c)) ||| i2) |||
        (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))).val &&&
        conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ((((UScalar.cast_fromBool .U8 (coldTx c)) ||| i2) |||
        (c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))) &&&
        ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) =
        c.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED) := by
  simp only [conn.Conn.refresh_cold_mask_eq]
  have hstep {α β : Type} {m : Result α} {a : α} {f : α → Result β} (hm : m = ok a) :
      Std.bind m f = f a := by rw [hm, bind_ok]
  rw [hstep (a := (c.incarnation.congestion.recovery, match c.incarnation.congestion.recovery with | .Fast => true | _ => false))
    (by cases c.incarnation.congestion.recovery <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false))
    (by cases c.incarnation.congestion.recovery <;> rfl)]
  rw [hstep (a := (c.settings.hop_limit, c.settings.hop_limit.isSome)) (by cases c.settings.hop_limit <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.incarnation.ecn.enabled, match c.incarnation.ecn.enabled with | .On => true | .Off => false))
    (by cases c.incarnation.ecn.enabled <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.incarnation.agreed.ecn, match c.incarnation.agreed.ecn with | .On => true | .Off => false))
    (by cases c.incarnation.agreed.ecn <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.incarnation.state, match c.incarnation.state with | .Closed | .Listen | .SynSent => true | _ => false))
    (by cases c.incarnation.state <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.incarnation.agreed.stamps, match c.incarnation.agreed.stamps with | .On => true | .Off => false))
    (by cases c.incarnation.agreed.stamps <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (c.settings.algorithm, match c.settings.algorithm with | .Reno => true | .Cubic => false))
    (by cases c.settings.algorithm <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [hstep (a := (match c.incarnation.agreed.ecn with | .On => true | .Off => false))
    (by cases c.incarnation.agreed.ecn <;> rfl)]
  rw [hstep (a := (match c.settings.algorithm with | .Reno => true | .Cubic => false))
    (by cases c.settings.algorithm <;> rfl)]
  have htx_eq :
      ((((((((((((((((c.settings.tos != 0#u8) || c.settings.hop_limit.isSome) ||
        (match c.incarnation.ecn.enabled with | .On => true | .Off => false)) ||
        (match c.incarnation.agreed.ecn with | .On => true | .Off => false)) ||
        c.incarnation.ecn.timer_hold) || c.incarnation.ecn.ece_owed) || c.incarnation.ecn.cwr_owed) ||
        c.incarnation.send_cold.urgent_active) || (c.incarnation.send_cold.prev_loss_end != 0#u64)) ||
        (match c.incarnation.congestion.recovery with | .Fast => true | _ => false)) ||
        (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false)) ||
        (decide (¬ (match c.incarnation.state with | .Closed | .Listen | .SynSent => true | _ => false) = true) &&
          decide (c.incarnation.send.window = 0#u64))) ||
        decide (c.early.len > 0#usize)) || decide (c.sacked.len > 0#usize)) ||
        (match c.incarnation.agreed.stamps with | .On => true | .Off => false)) ||
        decide (¬ (match c.settings.algorithm with | .Reno => true | .Cubic => false) = true)) = coldTx c := by
    have hst_not :
        decide (¬ (match c.incarnation.state with | .Closed | .Listen | .SynSent => true | _ => false) = true) =
        (match c.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) := by
      cases c.incarnation.state <;> rfl
    have halg_not :
        decide (¬ (match c.settings.algorithm with | .Reno => true | .Cubic => false) = true) =
        (match c.settings.algorithm with | .Reno => false | .Cubic => true) := by
      cases c.settings.algorithm <;> rfl
    have hwin_eq : decide (c.incarnation.send.window = 0#u64) = (c.incarnation.send.window == 0#u64) := by
      cases c.incarnation.send.window; simp [BEq.beq]; exact ⟨fun h => congrArg UScalar.bv h, fun h => by rw [h]; rfl⟩
    have hearly_eq : decide (c.early.len > 0#usize) = decide (0 < c.early.len.val) := by
      show decide ((0#usize).val < c.early.len.val) = decide (0 < c.early.len.val); rfl
    have hsack_eq : decide (c.sacked.len > 0#usize) = decide (0 < c.sacked.len.val) := rfl
    rw [hst_not, halg_not, hwin_eq, hearly_eq, hsack_eq]
    unfold coldTx
    dsimp only [conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.ecn, conn.Conn.agreed, conn.Conn.send_cold,
      conn.Conn.congestion, conn.Conn.state, conn.Conn.send]
    cases c.incarnation.congestion.recovery <;> cases c.incarnation.agreed.stamps <;> cases c.settings.algorithm <;>
      simp only [Bool.or_true, Bool.true_or, Bool.or_false]
    ac_rfl
  have hrx_eq :
      ((((((((((c.incarnation.send_cold.urgent_active || (c.incarnation.send_cold.prev_loss_end != 0#u64)) ||
        (match c.incarnation.congestion.recovery with | .Fast => true | _ => false)) ||
        decide (c.sacked.len > 0#usize)) || decide (c.incarnation.send_cold.sack_dups > 0#u8)) ||
        c.reopen.from_tw) || c.incarnation.retrans.r1_advised) ||
        c.incarnation.ecn.timer_hold) ||
        (match c.incarnation.agreed.ecn with | .On => true | .Off => false)) ||
        decide (¬ (match c.settings.algorithm with | .Reno => true | .Cubic => false) = true)) ||
        c.incarnation.recv_cold.urgent_signaled) = coldRx c := by
    have halg_not :
        decide (¬ (match c.settings.algorithm with | .Reno => true | .Cubic => false) = true) =
        (match c.settings.algorithm with | .Reno => false | .Cubic => true) := by
      cases c.settings.algorithm <;> rfl
    have hsack_eq : decide (c.sacked.len > 0#usize) = decide (0 < c.sacked.len.val) := by
      show decide ((0#usize).val < c.sacked.len.val) = decide (0 < c.sacked.len.val); rfl
    have hsd_eq : decide (c.incarnation.send_cold.sack_dups > 0#u8) =
        decide (0 < c.incarnation.send_cold.sack_dups.val) := by
      show decide ((0#u8).val < c.incarnation.send_cold.sack_dups.val) =
        decide (0 < c.incarnation.send_cold.sack_dups.val); rfl
    rw [halg_not, hsack_eq, hsd_eq]; rfl
  obtain ⟨i2, hi2, hdef, hkept⟩ := cold_mask_shl_preserved (coldTx c) (coldRx c) c.incarnation.cold_mask
  simp only [htx_eq, hrx_eq, lift, bind_ok, hi2]
  exact ⟨i2, rfl, rfl, hdef, hkept⟩

theorem earliestOutstanding_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.incarnation.state)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (huna : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hdiff : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    earliestOutstanding inc.agreed inc.proto =
      if row.incarnation.send.una.val < row.incarnation.send.max.val
      then some (UInt32.ofNat row.incarnation.send.una.val) else none := by
  unfold earliestOutstanding
  by_cases hlt : row.incarnation.send.una.val < row.incarnation.send.max.val
  · simp only [hlt, ↓reduceIte]
    have hsent : row.incarnation.send.iss.val < row.incarnation.send.max.val := by omega
    have hss := hrm.snd_sync hft hsent
    have hne : UInt32.ofNat row.incarnation.send.una.val ≠ UInt32.ofNat row.incarnation.send.max.val :=
      uint32_ofNat_ne_of_lt_sub hlt (by omega)
    rw [hss.1, hss.2.1, hss.2.2.1]
    simp [hne]
  · simp only [hlt, ↓reduceIte]
    have heq : row.incarnation.send.una.val = row.incarnation.send.max.val := by omega
    by_cases him : row.incarnation.send.iss.val < row.incarnation.send.max.val
    · have hss := hrm.snd_sync hft him
      rw [hss.1, hss.2.1, hss.2.2.1, heq]
      simp
    · have hmeq : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
      have hnosyn := hrm.unsent_syn_no_syns hft hmeq
      have hiss_n := sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnosyn.1
      rw [hiss_n]; simp

end TcpLayerTopTimersTickRow
