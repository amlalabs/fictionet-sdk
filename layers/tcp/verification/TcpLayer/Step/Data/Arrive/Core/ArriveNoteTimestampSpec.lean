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
import TcpLayer.Effect.Arrive.NoteTimestamp
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Le32

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveCore

open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)

/-! ## `arrive.Conn.note_timestamp` & `arrive.Conn.note_urgent` -/

theorem arrive_note_timestamp_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (hnext : c.recv.next.val < 2 ^ 62) :
    ∃ c', arrive.Conn.note_timestamp bR bM eR eM c seg = ok c' ∧
      c' = { c with
        incarnation.ts_recent := c'.ts_recent
        incarnation.recv_cold := { c.recv_cold with ts_recent_at := c'.recv_cold.ts_recent_at } } := by
  have total : ∃ c', TcpEffect.NoteTimestampRun c seg c' := by
    cases hst : seg.stamps with
    | none => exact ⟨c, .noStamp hst⟩
    | some p =>
      rcases p with ⟨val, echo⟩
      obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext)
      by_cases hle : pos ≤ c.incarnation.last_ack_sent
      · obtain ⟨b, hb⟩ : ∃ b : Bool, seq.le32 c.incarnation.ts_recent val = ok b := by
          exact ⟨_, TcpEffect.le32_eq _ _⟩
        cases b
        · obtain ⟨diff, hdiff, -⟩ := ok_of_spec (sub0_spec c.now c.incarnation.recv_cold.ts_recent_at)
          by_cases hgt : 2073600000#u64 < diff
          · exact ⟨_, .idle hst hpos hle hb hdiff arrive.TS_IDLE_LIMIT_MS_eq hgt⟩
          · exact ⟨_, .older hst hpos hle hb hdiff arrive.TS_IDLE_LIMIT_MS_eq (Nat.le_of_not_lt hgt)⟩
        · exact ⟨_, .newer hst hpos hle hb⟩
      · exact ⟨_, .past hst hpos (Nat.lt_of_not_le hle)⟩
  obtain ⟨c', run⟩ := total
  exact ⟨c', (TcpEffect.note_timestamp_effect bR bM eR eM c seg c').mpr run, run.frame⟩

#print axioms arrive_note_timestamp_spec
end TcpLayerTopDataArriveCore
