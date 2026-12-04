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
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow

theorem time_wait_due_iff_rfc {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (a : Agreed) (p : List Event)
    (htw : row.incarnation.state = .TimeWait →
      row.incarnation.timers.time_wait.val = min (twAnchor a p + 2 * mslMs) seq.FAR.val ∧
      row.incarnation.tw_at_far = decide (twAnchor a p + 2 * mslMs = seq.FAR.val)) :
    ∃ b, conn.Conn.time_wait_due bR bM eR eM row now = ok b ∧
      (b = true ↔ row.incarnation.state = .TimeWait ∧ twAnchor a p + 2 * mslMs ≤ now.val) := by
  obtain ⟨b, hb, hiff⟩ := time_wait_due_spec bR bM eR eM row now
  refine ⟨b, hb, hiff.trans ?_⟩
  constructor
  · rintro ⟨hst, hcond⟩
    obtain ⟨ht, hfar⟩ := htw hst
    refine ⟨hst, ?_⟩
    rcases hcond with ⟨hle, hlt⟩ | ⟨rfl, htf⟩
    · omega
    · have : twAnchor a p + 2 * mslMs = seq.FAR.val := by
        rw [hfar] at htf; exact of_decide_eq_true htf
      omega
  · rintro ⟨hst, hle⟩
    obtain ⟨ht, hfar⟩ := htw hst
    refine ⟨hst, ?_⟩
    have hnow : now.val ≤ seq.FAR.val := u64_val_le_far now
    by_cases hlt : twAnchor a p + 2 * mslMs < seq.FAR.val
    · left; omega
    · right
      have heq : twAnchor a p + 2 * mslMs = seq.FAR.val := by omega
      have hne : now.val = seq.FAR.val := by omega
      exact ⟨UScalar.eq_of_val_eq hne, by rw [hfar]; simp [heq]⟩

#print axioms time_wait_due_iff_rfc
end TcpLayerTopTimersTickRow
