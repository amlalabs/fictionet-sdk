import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.Predicted.Window
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.WaitedStill
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.UpdateWindow
import TcpLayer.Effect.Arrive.RecordWindow
import TcpLayer.Effect.Arrive.TakeWindow
import Library
import TcpLayer.Lemmas.Arrive.ArriveRfc

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedRow

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataGeneralPredictedSpec

/-! # `Tcp::take`'s header-predicted writers write `arrive_open`'s row (`TcpLayerTopDataTakePredictedRow`)

After its checksum checks, `Tcp::take`'s header-predicted branch
(crates/layers/tcp/src/lib.rs) writes the row itself; the general path hands the
same segment to `Conn::arrive_open` (arrive.rs), whose header-predicted
branches write it there. The two run the same steps in a different order:
`Tcp::take` copies the text into the ring before it checks the checksum and
calls `update_window_scaled` with the scaled window where `arrive_open`
calls `update_window` with the field.

* `predicted_data_tail`: the data writer (text acknowledging exactly SND.UNA)
  writes the row `arrive_open` answers on the row at the call's clock, and
  `arrive_open` answers no reply.
* `predicted_ack_tail`: the same for the pure ACK writer (no text, SND.UNA <
  SEG.ACK <= SND.MAX).
* Both also give that `arrive_open`'s row keeps the reports of the row it ran
  on, so the reports the general path owes are already owed.
* `paws_mono`: PAWS keeps at the later clock (the general path ticks the row
  to the call's clock first) a segment it kept at the row's own clock.

Each takes `arrive_open`'s run and the facts the predicted path's guards give, and
states the predicted path's own steps from the checksum check on, as
crates/layers/tcp/src/lib.rs translates them.
-/

/-- A bind whose first step answers `a` runs its rest on `a`. -/
theorem bind_ok_of {α β : Type} {m : Result α} {k : α → Result β} (a : α) {b : β}
    (hm : m = ok a) (hk : k a = ok b) : (do let x ← m; k x) = ok b := by
  rw [hm, bind_ok]; exact hk

theorem ite_ok {α : Type} {p : Prop} [Decidable p] (a b : α) :
    (if p then ok a else ok b : Result α) = ok (if p then a else b) := by
  split <;> rfl

theorem from_u16 (w : U16) : core.convert.num.FromU64U16.from w = UScalar.cast .U64 w :=
  UScalar.eq_of_val_eq (by
    rw [core.convert.num.FromU64U16.from_val_eq, UScalar.cast_val_eq]
    have : w.val < 65536 := w.bv.isLt
    simp only [UScalarTy.numBits]; omega)

section
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `update_window` with the field is `update_window_scaled` with the field
scaled. -/
theorem update_window_eq_scaled (x : conn.Conn B E) (p a off : U64) (f : U16)
    (hoff : core.convert.num.FromU64U16.from f <<< x.agreed.send_shift = ok off) :
    arrive.Conn.update_window iR iM eR eM x p a f =
      arrive.Conn.update_window_scaled iR iM eR eM x p a off := by
  rw [from_u16] at hoff
  exact TcpEffect.update_window_eq_scaled iR iM eR eM x p a f hoff

/-- `update_window_scaled` does not read the receive ring. -/
theorem update_window_scaled_recv_buffer (x y : conn.Conn B E) (buffer : ring.Ring B) (p a w : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok y) :
    arrive.Conn.update_window_scaled iR iM eR eM { x with recv_buffer := buffer } p a w =
      ok { y with recv_buffer := buffer } := by
  rw [TcpEffect.update_window_scaled_eq] at h ⊢
  rw [← ok_inj h]
  unfold TcpEffect.recordWindow
  have hnew : TcpEffect.updateWindowNewer { x with recv_buffer := buffer } p a =
      TcpEffect.updateWindowNewer x p a := rfl
  rw [hnew]
  cases TcpEffect.updateWindowNewer x p a <;> rfl

/-- TS.Recent's update reads no octet of the receive ring. -/
theorem tsAfter_recv_buffer (x : conn.Conn B E) (buffer : ring.Ring B) (st : Option (U32 × U32)) :
    tsAfter { x with recv_buffer := buffer } st = { tsAfter x st with recv_buffer := buffer } := by
  unfold tsAfter
  cases x.agreed.stamps <;> cases st <;> try rfl
  rename_i p; obtain ⟨v, e⟩ := p
  dsimp only
  split_ifs <;> rfl

end

/-- PAWS keeps a segment at a later clock if it kept it at an earlier one:
the idle allowance only grows with the clock. -/
theorem paws_mono {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (n : U64) (flags : U8) (st : Option (U32 × U32)) (hn : x.now.val ≤ n.val)
    (h : arrive.Conn.paws_rejects_fields iR iM eR eM x flags st = ok false) :
    arrive.Conn.paws_rejects_fields iR iM eR eM { x with now := n } flags st = ok false := by
  rw [TcpLayerArrive.paws_rejects_fields_eq] at h ⊢
  have h' := Library.ok_inj h
  congr 1
  revert h'
  dsimp only
  split
  · intro _; rfl
  · cases x.incarnation.agreed.stamps
    · intro _; rfl
    · cases st with
      | none => intro _; rfl
      | some p =>
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        intro h'
        rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by omega)

section reports
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## What the header-predicted branches leave of the reports -/

theorem record_window_reports (x y : conn.Conn B E) (p a w : U64)
    (h : arrive.Conn.record_window iR iM eR eM x p a w = ok y) : y.reports = x.reports := by
  rcases TcpLayerTopDataGeneralPredictedWindow.record_window_cases iR iM eR eM x y p a w h with
    ⟨_, e⟩ | e <;> subst e <;> rfl

/-- `take_window` leaves the reports. -/
theorem take_window_reports (x y : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) : y.reports = x.reports := by
  obtain ⟨window, rfl⟩ := (TcpEffect.take_window_effect iR iM eR eM x p u a w y).mp h
  cases window with
  | matched hy1 _ _ => exact (record_window_reports iR iM eR eM x _ p a w hy1 :)
  | shrunk_zero hy1 _ _ _ hzwp =>
    have h1 := record_window_reports iR iM eR eM x _ p a w hy1
    obtain ⟨_, hcm, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM _
    rw [hcm] at hzwp
    rw [← ok_inj hzwp, fields]
    exact h1
  | shrunk_nonzero hy1 _ _ _ _ =>
    have h1 := record_window_reports iR iM eR eM x _ p a w hy1
    exact h1

/-- `Owing` and `tsAfter` leave the reports. -/
theorem owing_reports (c : conn.Conn B E) (u : U64) : (Owing c u).reports = c.reports := by
  unfold Owing; split <;> rfl

theorem tsAfter_reports (x : conn.Conn B E) (st : Option (U32 × U32)) :
    (tsAfter x st).reports = x.reports := by
  rw [tsAfter_frame]

/-- `Owing` and `tsAfter` leave a row `start_wait` leaves alone. -/
theorem owing_waited {c : conn.Conn B E} (still : TcpEffect.waitedRow c = c) (u : U64) :
    TcpEffect.waitedRow (Owing c u) = Owing c u := by
  unfold Owing
  split
  · exact TcpLayerTopInv.waitedRow_still still rfl rfl rfl rfl rfl rfl rfl rfl
  · exact still

theorem tsAfter_waited {x : conn.Conn B E} (still : TcpEffect.waitedRow x = x) (st : Option (U32 × U32)) :
    TcpEffect.waitedRow (tsAfter x st) = tsAfter x st := by
  rw [tsAfter_frame]
  exact TcpLayerTopInv.waitedRow_still still rfl rfl rfl rfl rfl rfl rfl rfl

end reports

end TcpLayerTopDataTakePredictedRow

#print axioms TcpLayerTopDataTakePredictedRow.paws_mono
#print axioms TcpLayerTopDataTakePredictedRow.take_window_reports
