import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.Late.ExpiryRto
import TcpLayer.Lemmas.Late.SameRetries
import TcpLayer.Lemmas.Stream.ProbeR2Reached
import TcpLayer.Top.Wake.ProbeStoppedByR2

/-! # A probe that R2 stops, in every reading of the log

R2 is reached for the probes and none was answered: the connection ends as its timer next runs out, within the timeout
after their last one (`AgainBy`). Until then the log says that the probes are stopped (`probeStopped_until`), and so
does every other reading of it (`AgainBy.alike`, `r2_alike`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerRtoWhole

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a a₁ a₂ : Agreed} {log front front₁ front₂ tail : List (Entry Message)} {at_ : Aeneas.Std.U64} {t : Nat}

/-- **Probes that reached R2 unanswered are stopped until the timer runs out again.** -/
theorem probeStopped_until (ok : R2Ok tcpEndpointConfig a log) (pending : NoPendingR2Timeout tcpEndpointConfig a log)
    (samples : RttSamplesOk a log) (live : ended (proj log) = false) (again : AgainBy a log at_) (soon : t < at_.val)
    (unanswered : windowProbesAnswered a log = false)
    (hit : ∃ r2, (windowThresholds tcpEndpointConfig log).2 = some r2 ∧ windowProbesReached a log t r2 = true) :
    TcpTop.ProbeStoppedByR2 a log t := by
  obtain ⟨i, te, -, timeout, by_⟩ := again
  refine ⟨unanswered, hit, i, te, timeout.imp_left And.left, fun r2 limit => ?_, ?_⟩
  · exact TcpLayerTopStreamProbe.probe_r2_unreached_of_live ok pending live timeout limit
  · have same : wholeRto tcpEndpointConfig.rto a (log.take (reactionEnd log i)) = _ :=
      timeout.expired.elim (wholeRto_set_off _ samples · rfl fun _ _ h => by cases h) (wholeRto_set_off _ samples · rfl fun _ _ h => by cases h)
    rw [same]
    exact lt_of_lt_of_le (by exact_mod_cast soon) by_

/-- A timeout of the probes while the window was closed stands in the tail that two readings share. -/
theorem _root_.TcpLayerTopInv.AgainBy.alike (one : Uniq.Front front₁)
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n))
    (again : AgainBy a₁ (front₁ ++ tail) at_) : AgainBy a₂ (front₂ ++ tail) at_ := by
  obtain ⟨i, t, waits, timeout, by_⟩ := again
  obtain ⟨m, rfl⟩ : ∃ m, i = front₁.length + m := by
    refine Nat.exists_eq_add_of_le (Nat.le_of_not_lt fun early => ?_)
    rw [List.take_append_of_le_length early.le, (Unsent.of_front one i).noWait] at waits
    cases waits
  rw [List.take_length_add_append] at waits
  rw [Nat.add_assoc, List.take_length_add_append, (along _).2.whole] at by_
  refine ⟨front₂.length + m, t, by rw [List.take_length_add_append, ← (along m).2.waits]; exact waits,
    ?_,
    by rwa [Nat.add_assoc, List.take_length_add_append]⟩
  simp only [probeTimedOut, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.take_length_add_append] at timeout ⊢
  rwa [← (along m).2.putOff]

/-- Where one reading has the probes stopped until the timer runs out again, so has the other. -/
theorem probeStopped_alike (one : Uniq.Front front₁) (two : Uniq.Front front₂)
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n))
    (set : settingsNow tcpEndpointConfig (front₁ ++ tail) = settingsNow tcpEndpointConfig (front₂ ++ tail))
    (timed : ∀ r2, r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig (front₁ ++ tail)) = some r2 →
      ∃ n ms, r2 = .timeoutsAndElapsed n ms)
    (ok : R2Ok tcpEndpointConfig a₂ (front₂ ++ tail)) (samples : RttSamplesOk a₂ (front₂ ++ tail))
    (live : ended (proj (front₂ ++ tail)) = false) (pending : NoPendingR2Timeout tcpEndpointConfig a₁ (front₁ ++ tail))
    (again : AgainBy a₁ (front₁ ++ tail) at_) (soon : t < at_.val)
    (unanswered : windowProbesAnswered a₁ (front₁ ++ tail) = false)
    (hit : ∃ r2, (windowThresholds tcpEndpointConfig (front₁ ++ tail)).2 = some r2 ∧
      windowProbesReached a₁ (front₁ ++ tail) t r2 = true) : TcpTop.ProbeStoppedByR2 a₂ (front₂ ++ tail) t := by
  have view := (along tail.length).2
  rw [List.take_length] at view
  obtain ⟨r2, limit, reached⟩ := hit
  obtain ⟨n, ms, rfl⟩ := timed r2 limit
  refine probeStopped_until ok (noPending_alike two along set timed pending) samples live (again.alike one along) soon
    ?_ ⟨.timeoutsAndElapsed n ms, ?_, ?_⟩
  · simpa only [windowProbesAnswered, view.waits, view.answer] using unanswered
  · unfold windowThresholds r2Now at limit ⊢
    rwa [← set]
  · simpa only [windowProbesReached, view.unanswered] using reached

end TcpLayerLate
