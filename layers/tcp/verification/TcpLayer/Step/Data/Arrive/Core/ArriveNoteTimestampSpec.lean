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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveCore

open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)

/-! ## `arrive.Conn.note_timestamp` & `arrive.Conn.note_urgent` -/

theorem arrive_ts_idle_limit_spec :
    ∃ lim : U64, arrive.TS_IDLE_LIMIT_MS = ok lim ∧ lim.val = 2073600000 := by
  unfold arrive.TS_IDLE_LIMIT_MS
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [u64_max_eq, U64.max_def, U64.numBits]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.mul_spec (x := 24#u64) (y := 24#u64) (by rw [h64]; decide))
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := i) (y := 60#u64) (by rw [h64, hiv]; decide))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.mul_spec (x := i1) (y := 60#u64) (by rw [h64, hi1v, hiv]; decide))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.mul_spec (x := i2) (y := 1000#u64) (by rw [h64, hi2v, hi1v, hiv]; decide))
  rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3]
  refine ⟨i3, rfl, ?_⟩
  rw [hi3v, hi2v, hi1v, hiv]; decide

theorem arrive_note_timestamp_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (hnext : c.recv.next.val < 2 ^ 62) :
    ∃ c', arrive.Conn.note_timestamp bR bM eR eM c seg = ok c' ∧
      c' = { c with
        incarnation.ts_recent := c'.ts_recent
        incarnation.recv_cold := { c.recv_cold with ts_recent_at := c'.recv_cold.ts_recent_at } } := by
  unfold arrive.Conn.note_timestamp
  cases hst : seg.stamps with
  | none => exact ⟨c, rfl, rfl⟩
  | some p =>
    rcases p with ⟨val, echo⟩
    change ∃ c',
      (do
        let position ← seq.lift_seq c.recv.next seg.seq
        if position <= c.last_ack_sent then do
          let b ← seq.le32 c.ts_recent val
          if b then
            ok { c with incarnation.ts_recent := val, incarnation.recv_cold := { c.recv_cold with ts_recent_at := c.now } }
          else do
            let i ← seq.sub0 c.now c.recv_cold.ts_recent_at
            let i1 ← arrive.TS_IDLE_LIMIT_MS
            if i > i1 then
              ok { c with incarnation.ts_recent := val, incarnation.recv_cold := { c.recv_cold with ts_recent_at := c.now } }
            else ok c
        else ok c) = ok c' ∧ _
    obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext)
    simp only [hpos, bind_ok]
    by_cases hle : pos <= c.last_ack_sent
    · simp only [hle, ↓reduceIte]
      have hle32 : ∃ b : Bool, seq.le32 c.ts_recent val = ok b := by
        unfold seq.le32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := hle32
      rw [hb, bind_ok]
      cases b with
      | true =>
        simp only [↓reduceIte]
        exact ⟨{ c with incarnation.ts_recent := val, incarnation.recv_cold := { c.recv_cold with ts_recent_at := c.now } }, rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨diff, hdiff, -⟩ := ok_of_spec (sub0_spec c.now c.recv_cold.ts_recent_at)
        obtain ⟨lim, hlim, -⟩ := arrive_ts_idle_limit_spec
        rw [hdiff, bind_ok, hlim, bind_ok]
        by_cases hgt : diff > lim
        · simp only [hgt, ↓reduceIte]
          exact ⟨{ c with incarnation.ts_recent := val, incarnation.recv_cold := { c.recv_cold with ts_recent_at := c.now } }, rfl, rfl⟩
        · simp only [hgt, ↓reduceIte]
          exact ⟨c, rfl, rfl⟩
    · simp only [hle, ↓reduceIte]; exact ⟨c, rfl, rfl⟩

#print axioms arrive_note_timestamp_spec
end TcpLayerTopDataArriveCore
