import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Alive.ZwpAckedWaited
import TcpLayer.Effect.Arrive.TakeWindowSame
import TcpLayer.Effect.Arrive.ResendIntoClosed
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
import TcpLayer.Effect.Arrive.RecordWindow
import TcpLayer.Effect.Arrive.UpdateWindow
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

/-- `record_window` either takes the window and both ends (owing output when the
window opens while a path repair is armed) or changes only the highest edge offered. -/
theorem record_window_cases (x y : conn.Conn B E) (p a w : U64)
    (h : arrive.Conn.record_window iR iM eR eM x p a w = ok y) :
    (∃ owes, y = { x with
      incarnation := { x.incarnation with
        send := { x.incarnation.send with
          window := w, wl1 := p, wl2 := a, taken := w, edge := TcpEffect.offeredEdge x a w } },
      owes := owes }) ∨
    y = { x with
      incarnation := { x.incarnation with
        send := { x.incarnation.send with edge := TcpEffect.offeredEdge x a w } } } := by
  rw [TcpEffect.record_window_eq] at h
  obtain rfl := ok_inj h
  unfold TcpEffect.recordWindow
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

/-- With SEG.ACK = SND.UNA on a send window that is open and stays open, `take_window` with the
scaled field answers what `update_window` with the field answers. -/
theorem take_window_same_ack (x y : conn.Conn B E) (p a off : U64) (f : U16)
    (hoff : (core.convert.num.FromU64U16.from f <<< x.agreed.send_shift) = ok off)
    (hx : x.send.window ≠ 0#u64) (hy : y.send.window ≠ 0#u64)
    (h : arrive.Conn.update_window iR iM eR eM x p a f = ok y) :
    arrive.Conn.take_window iR iM eR eM x p a a off = ok y := by
  rw [TcpEffect.update_window_eq_scaled iR iM eR eM x p a f hoff, TcpEffect.update_window_scaled_eq] at h
  obtain rfl := ok_inj h
  exact TcpEffect.take_window_same iR iM eR eM x p a off hx hy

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
      by_cases opened : x.incarnation.send.window > 0#u64 <;>
        by_cases seen : x.incarnation.retrans.probe_seen <;>
        by_cases sent : x.incarnation.send.max = x.incarnation.send.una <;>
        simp [TcpEffect.zwpAckedAfterSyn, TcpEffect.persistOpened, TcpEffect.wakeOf, opened, seen, sent]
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
  obtain ⟨window, wait⟩ := (TcpEffect.take_window_effect _ _ _ _ _ _ _ _ _ _).mp h
  obtain rfl := wait
  have kept {y1 : conn.Conn B E} (update : arrive.Conn.record_window iR iM eR eM x p a w = ok y1) :
      y1.state = x.state ∧ y1.idle = x.idle ∧ y1.send.fin = x.send.fin ∧ y1.agreed = x.agreed ∧
        y1.recv = x.recv ∧ y1.send.max = x.send.max ∧ y1.send.una = x.send.una := by
    rcases record_window_cases iR iM eR eM x y1 p a w update with ⟨_, e⟩ | e <;> subst e <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases window with
  | matched update => exact (kept update :)
  | shrunk_nonzero update => exact (kept update :)
  | shrunk_zero update _ _ _ zwp =>
    obtain ⟨hs, hi, hsend, hag, hr, -⟩ := zwp_acked_frame iR iM eR eM _ _ zwp
    obtain ⟨state, idle, fin, agreed, recv, max, una⟩ := kept update
    exact ⟨hs.trans state, hi.trans idle, (congrArg _ hsend).trans fin, hag.trans agreed, hr.trans recv,
      (congrArg _ hsend).trans max, (congrArg _ hsend).trans una⟩

/-- `take_window` keeps the last keep-alive sent. -/
theorem take_window_keep_alive (x y : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) :
    y.incarnation.last_keep_alive = x.incarnation.last_keep_alive := by
  obtain ⟨window, wait⟩ := (TcpEffect.take_window_effect _ _ _ _ _ _ _ _ _ _).mp h
  obtain rfl := wait
  have kept {y1 : conn.Conn B E} (update : arrive.Conn.record_window iR iM eR eM x p a w = ok y1) :
      y1.incarnation.last_keep_alive = x.incarnation.last_keep_alive := by
    rcases record_window_cases iR iM eR eM x y1 p a w update with ⟨_, e⟩ | e <;> subst e <;> rfl
  cases window with
  | matched update => exact (kept update :)
  | shrunk_nonzero update => exact (kept update :)
  | shrunk_zero update _ _ _ zwp =>
    obtain ⟨_, run, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM _
    rw [run] at zwp
    rw [← ok_inj zwp, fields]
    exact (kept update :)

/-- When `take_window` leaves a zero send window, `zwp_acked` on its row
changes nothing; the window it leaves is otherwise the scaled field or
SND.WND shrunk by the octets acknowledged. -/
theorem take_window_zero (x y : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) (hw : w ≠ 0#u64)
    (hx : x.send.window ≠ 0#u64) (hy : y.send.window = 0#u64) :
    alive.Conn.zwp_acked iR iM eR eM y = ok y := by
  obtain ⟨window, wait⟩ := (TcpEffect.take_window_effect _ _ _ _ _ _ _ _ _ _).mp h
  obtain rfl := wait
  cases window with
  | matched update _ _ =>
    rcases record_window_cases iR iM eR eM x _ p a w update with ⟨_, e⟩ | e
    · subst e; exact absurd hy hw
    · subst e; exact absurd hy hx
  | shrunk_nonzero _ _ _ _ nonzero => exact absurd hy nonzero
  | shrunk_zero _ _ _ _ zwp =>
    exact TcpEffect.zwp_acked_waited (zwp_acked_again iR iM eR eM _ _ zwp)

/-- `take_window` starts no retransmission count. -/
theorem take_window_retransmissions {x y : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) (none_ : x.retrans.retransmissions = 0#u8) :
    y.retrans.retransmissions = 0#u8 := by
  obtain ⟨window, rfl⟩ := (TcpEffect.take_window_effect _ _ _ _ _ _ _ _ _ _).mp h
  have kept {y1 : conn.Conn B E} (update : arrive.Conn.record_window iR iM eR eM x p a w = ok y1) :
      y1.retrans.retransmissions = 0#u8 := by
    rcases record_window_cases iR iM eR eM x y1 p a w update with ⟨_, e⟩ | e <;> subst e <;> exact none_
  cases window with
  | matched update | shrunk_nonzero update => exact (kept update :)
  | shrunk_zero update _ _ _ zwp =>
    cases (TcpEffect.zwp_acked_effect iR iM eR eM _ _).mp zwp with
    | beforeSyn _ refresh =>
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
      exact (kept update :)
    | afterSyn _ refresh =>
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
      rfl

/-- After an advancing ACK (`advance_una_inner_answered`) a window that closes sends nothing again. -/
theorem take_window_resend {x y : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y)
    (answered : x.send.una < x.send.max → x.retrans.retransmissions = 0#u8) :
    TcpEffect.resendIntoClosed y = y := by
  obtain ⟨-, -, -, -, -, max_, una_⟩ := take_window_frame iR iM eR eM x y p u a w h
  refine TcpEffect.resendIntoClosed_fresh fun below => take_window_retransmissions iR iM eR eM h (answered ?_)
  rwa [← max_, ← una_]

end

end TcpLayerTopDataGeneralPredictedWindow
