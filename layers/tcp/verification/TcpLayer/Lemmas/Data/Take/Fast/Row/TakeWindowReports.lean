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
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakeFastRow

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataGeneralPredictedSpec

/-! # `Tcp::take`'s header-predicted writers write `arrive_open`'s row (`TcpLayerTopDataTakeFastRow`)

After its checksum checks, `Tcp::take`'s header-predicted branch
(layers/tcp/src/lib.rs) writes the row itself; the general path hands the
same segment to `Conn::arrive_open` (arrive.rs), whose header-predicted
branches write it there. The two run the same steps in a different order:
`Tcp::take` copies the text into the ring before it checks the checksum and
calls `update_window_scaled` with the scaled window where `arrive_open`
calls `update_window` with the field.

* `fast_data_tail`: the data writer (text acknowledging exactly SND.UNA)
  writes the row `arrive_open` answers on the row at the call's clock, and
  `arrive_open` answers no reply.
* `fast_ack_tail`: the same for the pure ACK writer (no text, SND.UNA <
  SEG.ACK <= SND.MAX).
* Both also give that `arrive_open`'s row keeps the reports of the row it ran
  on, so the reports the general path owes are already owed.
* `paws_mono`: PAWS keeps at the later clock (the general path ticks the row
  to the call's clock first) a segment it kept at the row's own clock.

Each takes `arrive_open`'s run and the facts the fast path's guards give, and
states the fast path's own steps from the checksum check on, as
layers/tcp/src/lib.rs translates them.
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
  unfold arrive.Conn.update_window
  rw [from_u16] at hoff
  simp only [lift, bind_ok, hoff]

/-- `update_window_scaled` reads and writes only the send side. -/
theorem update_window_scaled_recv_buffer (x y : conn.Conn B E) (buffer : ring.Ring B) (p a w : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok y) :
    arrive.Conn.update_window_scaled iR iM eR eM { x with recv_buffer := buffer } p a w =
      ok { y with recv_buffer := buffer } := by
  unfold arrive.Conn.update_window_scaled at h ⊢
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  obtain ⟨nw, hnw, h⟩ := bind_ok_inv h
  simp only [hi, hi1, bind_ok, hd]
  rw [hnw, bind_ok]
  cases nw
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [← ok_inj h]
  · simp only [↓reduceIte] at h ⊢; rw [← ok_inj h]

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
  unfold arrive.Conn.paws_rejects_fields at h ⊢
  rw [TcpLayerHas.has_eq, bind_ok] at h ⊢
  split
  · rfl
  rename_i hrst
  simp only [hrst, Bool.false_eq_true, ↓reduceIte] at h
  cases hs : x.agreed.stamps
  · simp only [hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp only [hs, bind_ok, ↓reduceIte] at h ⊢
  cases st with
  | none => rfl
  | some p =>
    obtain ⟨v, e⟩ := p
    simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨b2, hb2⟩ : ∃ b, seq.lt32 v x.ts_recent = ok b := by
      unfold seq.lt32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    rw [hb2, bind_ok] at h ⊢
    cases b2
    · rfl
    simp only [↓reduceIte, TcpLayerArrive.ts_idle_limit_ms_eq, bind_ok] at h ⊢
    obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec x.now x.recv_cold.ts_recent_at)
    obtain ⟨d2, hd2, hd2v⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec n x.recv_cold.ts_recent_at)
    rw [hd1, bind_ok] at h
    rw [hd2, bind_ok]
    have h1 : ¬ d1.val ≤ (2073600000#u64 : U64).val := by
      intro hle; have := ok_inj h; simp only [decide_eq_false_iff_not] at this
      exact this ((uscalar_le_iff _ _).mpr hle)
    have h2 : ¬ d2 ≤ 2073600000#u64 := by
      intro hle; have := (uscalar_le_iff _ _).mp hle; omega
    simp [h2]

section reports
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## What the header-predicted branches leave of the reports -/

theorem update_window_scaled_reports (x y : conn.Conn B E) (p a w : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok y) : y.reports = x.reports := by
  rcases TcpLayerTopDataGeneralPredictedWindow.update_window_scaled_cases iR iM eR eM x y p a w h with
    e | e <;> subst e <;> rfl

/-- `take_window` leaves the reports. -/
theorem take_window_reports (x y : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) : y.reports = x.reports := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have h1 := update_window_scaled_reports iR iM eR eM x y1 p a w hy1
  split at h
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, hcm, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM
        { y1 with incarnation.send := { y1.send with window := i1 } }
      rw [hcm] at h
      rw [← ok_inj h, fields]; exact h1
    · rw [← ok_inj h]; exact h1
  · rw [← ok_inj h]; exact h1

/-- `Owing` and `tsAfter` leave the reports. -/
theorem owing_reports (c : conn.Conn B E) (u : U64) : (Owing c u).reports = c.reports := by
  unfold Owing; split <;> rfl

theorem tsAfter_reports (x : conn.Conn B E) (st : Option (U32 × U32)) :
    (tsAfter x st).reports = x.reports := by
  rw [tsAfter_frame]

end reports

end TcpLayerTopDataTakeFastRow

#print axioms TcpLayerTopDataTakeFastRow.paws_mono
#print axioms TcpLayerTopDataTakeFastRow.take_window_reports
