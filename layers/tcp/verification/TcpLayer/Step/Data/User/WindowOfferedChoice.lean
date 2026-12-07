import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.WindowOffered
import TcpLayer.Effect.Conn.WindowOfferedNearLimit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUser

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)

/-- Near the sequence limit the offer is the full room or the largest
window whose right edge stays strictly below the limit minus one. -/
theorem window_offered_near_limit_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (room : U64)
    (shift : c.agreed.receive_shift.val < 64)
    (nextLimit : c.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ offered : U64, conn.Conn.window_offered_near_limit bR bM eR eM c room = ok offered ∧
      (offered = room ∨
        (offered.val = seq.LIMIT.val - 2 - c.recv.next.val ∧ offered.val ≤ room.val)) := by
  rewrite [conn.Conn.window_offered_near_limit_eq]
  obtain ⟨ceiling, ceilingRun, _, _⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec 65535#u64 c.agreed.receive_shift
      (UScalar.size .U64) (by simpa only [UScalarTy.numBits] using shift) rfl)
  obtain ⟨bounded, boundedRun, boundedVal⟩ := TcpEffect.min64_exists room ceiling
  have one : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
  obtain ⟨limit, limitRun, limitVal⟩ := ok_of_spec
    (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) one)
  rw [ceilingRun, bind_ok, boundedRun, bind_ok, lift, bind_ok, limitRun, bind_ok]
  split
  · exact ⟨room, rfl, Or.inl rfl⟩
  · rename_i capped
    have two : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
    obtain ⟨edge, edgeRun, edgeVal⟩ := ok_of_spec
      (UScalar.sub_spec (x := seq.LIMIT) (y := 2#u64) two)
    have nextLe : c.recv.next.val ≤ edge.val := by rw [edgeVal.1]; exact nextLimit
    obtain ⟨offered, offeredRun, offeredVal⟩ := ok_of_spec
      (UScalar.sub_spec (x := edge) (y := c.recv.next) nextLe)
    have value : offered.val = seq.LIMIT.val - 2 - c.recv.next.val := by
      simp only [offeredVal.1, edgeVal.1, show (2#u64 : U64).val = 2 from rfl]
    have cappedVal : ¬ (core.num.U64.saturating_add c.recv.next bounded).val < limit.val := capped
    rw [core.num.U64.saturating_add_val_eq, limitVal.1] at cappedVal
    have roomBound : bounded.val ≤ room.val := by rw [boundedVal]; exact Nat.min_le_left _ _
    have withinRoom : offered.val ≤ room.val := by
      rw [value]
      have threshold : (1#u64 : U64).val = 1 := rfl
      rw [threshold] at cappedVal
      omega
    simp only [edgeRun, bind_ok, offeredRun]
    exact ⟨offered, rfl, Or.inr ⟨value, withinRoom⟩⟩

/-- The receive offer keeps the old window, uses the available room, or caps it at the sequence limit. -/
private theorem window_offered_choice {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E)
    (hwf : RingWf lw c.recv_buffer)
    (hkept : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hsh : c.incarnation.agreed.receive_shift.val < 64)
    (nextLimit : c.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ w : U64, conn.Conn.window_offered bR bM eR eM c = ok w ∧
      (w.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val ∨
        w.val = (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∨
        (w.val = seq.LIMIT.val - 2 - c.recv.next.val ∧
          w.val ≤ (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) := by
  obtain ⟨kept, hk, hkv⟩ := receive_window_spec bR bM eR eM c
  obtain ⟨room, hr, hrv⟩ := conn_room_spec eR eM lw c hwf
  rewrite [conn.Conn.window_offered_eq]
  rw [hk, bind_ok, hr, bind_ok]
  by_cases heq : room = kept
  · simp only [heq, ↓reduceIte]
    exact ⟨kept, rfl, Or.inl hkv⟩
  · simp only [heq, ↓reduceIte]
    obtain ⟨step, hs, hsv⟩ := update_step_spec eR eM lw c
    have hs64 : step.val ≤ Usize.max / 4 + 1 := by
      have hc := hwf.1
      rw [Nat.ceilDiv_eq_add_pred_div] at hsv
      omega
    have hu64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
      simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
    have husize : Usize.max ≤ 2 ^ 64 - 1 := by
      simpa only [U64.max_def, U64.numBits, UScalarTy.numBits] using usize_max_le_u64_max
    obtain ⟨sum, hsum, _⟩ := ok_of_spec
      (UScalar.add_spec (x := kept) (y := step) (by rw [hu64]; omega))
    rw [hs, bind_ok, hsum, bind_ok]
    split
    · obtain ⟨cut, hcut, hcutv, -⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
      have hcut_le : cut.val ≤ seq.LIMIT.val := by
        rw [hcutv, Nat.shiftLeft_eq]
        have h1 : (1#u64 : U64).val = 1 := rfl
        have h31 : (31#i32 : I32).toNat = 31 := by decide
        have hsz : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
        rw [h1, h31, hsz]
        simp [seq.LIMIT_eq]
      obtain ⟨near, hnear, _⟩ := ok_of_spec
        (UScalar.sub_spec (x := seq.LIMIT) (y := cut) hcut_le)
      rw [hcut, bind_ok, hnear, bind_ok]
      split
      · obtain ⟨offered, run, shape⟩ :=
          window_offered_near_limit_ok bR bM eR eM c room hsh nextLimit
        refine ⟨offered, run, ?_⟩
        rcases shape with rfl | ⟨value, bound⟩
        · exact Or.inr (Or.inl hrv)
        · exact Or.inr (Or.inr ⟨value, bound.trans_eq hrv⟩)
      · exact ⟨room, rfl, Or.inr (Or.inl hrv)⟩
    · exact ⟨kept, rfl, Or.inl hkv⟩

end TcpLayerTopDataUser
