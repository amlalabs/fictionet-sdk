import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Arrive.UpdateWindowScaled

/-! # `take_window` on the header-predicted segments

Both of `arrive_open`'s header-predicted branches and the general path's ACK
check take the send window through `take_window` (arrive.rs) or
`update_window`:

* `take_window_same_ack`: with SEG.ACK = SND.UNA on a row whose send window is
  open, `take_window` (the general path's call) is `update_window` (the data
  branch's call): the shrink by the octets acknowledged is by zero.
* `zwp_acked_again`: `zwp_acked` on a row it just answered answers that row.
  When `take_window` shrinks SND.WND to zero it has called `zwp_acked`; the
  general path's ACK check calls it again on a zero window, and that second
  call changes nothing (`take_window_zero`).
* `take_window_frame`: `take_window` keeps the state, the idle probe, the FIN,
  the agreed options, the receive side and SND.MAX.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralPredictedWindow

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec sub0_spec)

section
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `update_window_scaled` either takes the window and both ends (owing output when the
window opens while a path repair is armed) or answers the row unchanged. -/
theorem update_window_scaled_cases (x y : conn.Conn B E) (p a w : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok y) :
    (∃ owes, y = { x with
      incarnation := { x.incarnation with
        send := { x.incarnation.send with window := w, wl1 := p, wl2 := a } },
      owes := owes }) ∨ y = x := by
  rw [TcpEffect.update_window_scaled_eq] at h
  obtain rfl := ok_inj h
  unfold TcpEffect.updateWindowScaled
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

/-- With SEG.ACK = SND.UNA on an open send window, `take_window` with the
scaled field answers what `update_window` with the field answers. -/
theorem take_window_same_ack (x y : conn.Conn B E) (p a off : U64) (f : U16)
    (hoff : (core.convert.num.FromU64U16.from f <<< x.agreed.send_shift) = ok off)
    (hx : x.send.window ≠ 0#u64)
    (h : arrive.Conn.update_window iR iM eR eM x p a f = ok y) :
    arrive.Conn.take_window iR iM eR eM x p a a off = ok y := by
  have hu : arrive.Conn.update_window_scaled iR iM eR eM x p a off = ok y := by
    unfold arrive.Conn.update_window at h
    have cast_eq : UScalar.cast .U64 f = core.convert.num.FromU64U16.from f := rfl
    simp only [lift, bind_ok, cast_eq, hoff] at h
    exact h
  have hsub : a - a = ok 0#u64 := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := a) (Nat.le_refl _))
    rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (by rw [hzv.1, Nat.sub_self]; rfl))
  have hs0 : seq.sub0 x.send.window 0#u64 = ok x.send.window := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (sub0_spec x.send.window 0#u64)
    rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq (by rw [hzv]; simp))
  unfold arrive.Conn.take_window
  rw [hu, bind_ok]
  rcases update_window_scaled_cases iR iM eR eM x y p a off hu with ⟨_, hy⟩ | hy
  · subst hy; simp
  · subst hy
    split
    · simp only [hsub, hs0, bind_ok, hx, ↓reduceIte]
    · rfl

/-- `zwp_acked` on a row it just answered answers that row. -/
theorem zwp_acked_again (x y : conn.Conn B E)
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok y) :
    alive.Conn.zwp_acked iR iM eR eM y = ok y := by
  match (TcpEffect.zwp_acked_effect iR iM eR eM x y).mp h with
  | .beforeSyn (unacked := unacked) (refresh := refresh) =>
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (TcpEffect.zwpAckedBeforeSyn x)
    rw [hm] at refresh
    have hy := (ok_inj refresh).symm
    subst hy
    have hagain := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_again_spec iR iM eR eM _ m hm
    have hself : TcpEffect.zwpAckedBeforeSyn
        { TcpEffect.zwpAckedBeforeSyn x with incarnation.cold_mask := m } =
        { TcpEffect.zwpAckedBeforeSyn x with incarnation.cold_mask := m } := by
      unfold TcpEffect.zwpAckedBeforeSyn
      rfl
    exact (TcpEffect.zwp_acked_effect iR iM eR eM _ _).mpr
      (.beforeSyn unacked (by rw [hself]; exact hagain))
  | .afterSyn (acked := acked) (refresh := refresh) =>
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (TcpEffect.zwpAckedAfterSyn x)
    rw [hm] at refresh
    have hy := (ok_inj refresh).symm
    subst hy
    have hagain := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_again_spec iR iM eR eM _ m hm
    have hself : TcpEffect.zwpAckedAfterSyn
        { TcpEffect.zwpAckedAfterSyn x with incarnation.cold_mask := m } =
        { TcpEffect.zwpAckedAfterSyn x with incarnation.cold_mask := m } := by
      unfold TcpEffect.zwpAckedAfterSyn
      by_cases hps : x.incarnation.retrans.probe_seen <;> simp [hps]
    exact (TcpEffect.zwp_acked_effect iR iM eR eM _ _).mpr
      (.afterSyn acked (by rw [hself]; exact hagain))

/-- What `zwp_acked` keeps. -/
theorem zwp_acked_frame (x y : conn.Conn B E)
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok y) :
    y.state = x.state ∧ y.idle = x.idle ∧ y.send = x.send ∧ y.agreed = x.agreed ∧
      y.recv = x.recv ∧ y.now = x.now := by
  obtain ⟨_, run, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [run] at h
  rw [← ok_inj h, fields]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What `take_window` keeps. -/
theorem take_window_frame (x y : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) :
    y.state = x.state ∧ y.idle = x.idle ∧ y.send.fin = x.send.fin ∧ y.agreed = x.agreed ∧
      y.recv = x.recv ∧ y.send.max = x.send.max ∧ y.send.una = x.send.una := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have h1 : y1.state = x.state ∧ y1.idle = x.idle ∧ y1.send.fin = x.send.fin ∧
      y1.agreed = x.agreed ∧ y1.recv = x.recv ∧ y1.send.max = x.send.max ∧
      y1.send.una = x.send.una := by
    rcases update_window_scaled_cases iR iM eR eM x y1 p a w hy1 with ⟨_, e⟩ | e <;> subst e <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split at h
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨hs, hi, hsend, hag, hr, -⟩ := zwp_acked_frame iR iM eR eM _ y h
      refine ⟨hs.trans h1.1, hi.trans h1.2.1, ?_, hag.trans h1.2.2.2.1, hr.trans h1.2.2.2.2.1,
        ?_, ?_⟩
      · rw [hsend]; exact h1.2.2.1
      · rw [hsend]; exact h1.2.2.2.2.2.1
      · rw [hsend]; exact h1.2.2.2.2.2.2
    · rw [← ok_inj h]; exact h1
  · rw [← ok_inj h]; exact h1

/-- `take_window` keeps the last keep-alive sent. -/
theorem take_window_keep_alive (x y : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) :
    y.incarnation.last_keep_alive = x.incarnation.last_keep_alive := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have h1 : y1.incarnation.last_keep_alive = x.incarnation.last_keep_alive := by
    rcases update_window_scaled_cases iR iM eR eM x y1 p a w hy1 with ⟨_, e⟩ | e <;> subst e <;> rfl
  split at h
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, run, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM _
      rw [run] at h
      rw [← ok_inj h, fields]
      exact h1
    · rw [← ok_inj h]; exact h1
  · rw [← ok_inj h]; exact h1

/-- When `take_window` leaves a zero send window, `zwp_acked` on its row
changes nothing; the window it leaves is otherwise the scaled field or
SND.WND shrunk by the octets acknowledged. -/
theorem take_window_zero (x y : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) (hw : w ≠ 0#u64)
    (hx : x.send.window ≠ 0#u64) (hy : y.send.window = 0#u64) :
    alive.Conn.zwp_acked iR iM eR eM y = ok y := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, -, h⟩ := bind_ok_inv h
    split at h
    · exact zwp_acked_again iR iM eR eM _ y h
    · rename_i hne
      have e := (ok_inj h).symm
      subst e
      exact absurd hy hne
  · have e := (ok_inj h).symm
    subst e
    rcases update_window_scaled_cases iR iM eR eM x y p a w hy1 with ⟨_, e⟩ | e
    · subst e; exact absurd hy hw
    · subst e; exact absurd hy hx

end

end TcpLayerTopDataGeneralPredictedWindow
