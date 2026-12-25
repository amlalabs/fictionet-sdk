import RfcFormTcpTimerFront
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Late.SameView

/-! # What the retry limits read is the same in two readings of a record

Two readings give the last connection of a record one tail after two fronts that start no timer
(`Uniq.cut_alike`), and along the tail both logs show the sender the same. So an expiry has its answer in both logs or
in neither (`answered_alike`), R2 is one threshold, reached at the same times (`thresholds_alike`, `reached_alike`), and
no expiry at R2 is left without its close in both logs or in neither (`noPending_alike`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a₁ a₂ : Agreed} {t₁ t₂ front front₁ front₂ tail : List (Entry Message)}

theorem thresholds_alike {cfg : EndpointConfig} (proto : SameProto a₁ a₂ (proj t₁) (proj t₂))
    (view : SameView a₁ a₂ t₁ t₂) (set : settingsNow cfg t₁ = settingsNow cfg t₂) (y : UInt32) :
    thresholds cfg a₁ t₁ y = thresholds cfg a₂ t₂ y := by
  have r2 : r2Now cfg t₁ = r2Now cfg t₂ := congrArg Settings.r2 set
  unfold thresholds
  dsimp only
  rw [proto.core.1, proto.core.2.2.2, view.origin, r2]

theorem reached_alike (proto : SameProto a₁ a₂ (proj t₁) (proj t₂)) (view : SameView a₁ a₂ t₁ t₂)
    (y : UInt32) (now n ms : Nat) :
    reached a₁ t₁ y now (.timeoutsAndElapsed n ms) = reached a₂ t₂ y now (.timeoutsAndElapsed n ms) := by
  simp only [reached, rtoStallSince, rtoProbeSince, ordinaryRtoStallSince, proto.zero, view.origin, view.stall,
    view.probes, view.timeouts]

/-- An expiry stands in the tail. -/
private theorem expiry_in_tail (quiet : Uniq.Front front) {i t : Nat}
    (at_ : (front ++ tail)[i]? = some (.timerExpired t)) :
    ∃ m, i = front.length + m ∧ tail[m]? = some (.timerExpired t) := by
  by_cases early : i < front.length
  · rw [List.getElem?_append_left early] at at_
    cases quiet.no_timer _ (List.mem_of_getElem? at_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp early)
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at at_
  exact ⟨m, rfl, at_⟩

private theorem in_tail (front tail : List (Entry Message)) (m : Nat) :
    (front ++ tail)[front.length + m]? = tail[m]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem answered_alike (quiet : Uniq.Front front₂)
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)))
    (events : proj (front₁ ++ tail) = proj (front₂ ++ tail))
    (answered : RetransmittedOnExpiry a₁ (front₁ ++ tail)) : RetransmittedOnExpiry a₂ (front₂ ++ tail) := by
  intro i t y expired waits
  obtain ⟨m, rfl, there⟩ := expiry_in_tail quiet expired
  rw [List.take_length_add_append, ← (along m).outstanding] at waits
  have whole := along tail.length
  rw [List.take_length] at whole
  rcases answered (front₁.length + m) t y (by rw [in_tail]; exact there)
    (by rw [List.take_length_add_append]; exact waits) with ⟨j, x, more, later, sent, stream, takes⟩ | acked | over
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show front₁.length ≤ j by omega)
    rw [in_tail] at sent
    rw [List.take_length_add_append, (along k).stream] at stream
    exact .inl ⟨front₂.length + k, x, more, by omega, by rw [in_tail]; exact sent,
      by rw [List.take_length_add_append]; exact stream, takes⟩
  · refine .inr (.inl ?_)
    obtain ⟨iss, una, nxt, -⟩ := whole.core
    unfold outstanding at acked ⊢
    rwa [← iss, ← una, ← nxt]
  · exact .inr (.inr (events ▸ over))

theorem noPending_alike (quiet : Uniq.Front front₂)
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n))
    (set : settingsNow tcpEndpointConfig (front₁ ++ tail) = settingsNow tcpEndpointConfig (front₂ ++ tail))
    (timed : ∀ r2, r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig (front₁ ++ tail)) = some r2 →
      ∃ n ms, r2 = .timeoutsAndElapsed n ms)
    (none_ : NoPendingR2Timeout tcpEndpointConfig a₁ (front₁ ++ tail)) :
    NoPendingR2Timeout tcpEndpointConfig a₂ (front₂ ++ tail) := by
  intro i t expired y waits r2 limit hit silent
  obtain ⟨m, rfl, there⟩ := expiry_in_tail quiet expired
  have inside := (List.getElem?_eq_some_iff.mp there).1
  by_contra last
  rw [List.length_append] at last
  have end_ : tail = tail.take m ++ [.timerExpired t] := by
    rw [← (List.getElem?_eq_some_iff.mp there).2, List.take_concat_get', List.take_of_length_le (by omega)]
  have before (front : List (Entry Message)) :
      settingsNow tcpEndpointConfig (front ++ tail.take m) = settingsNow tcpEndpointConfig (front ++ tail) := by
    conv_rhs => rw [end_, ← List.append_assoc]
    exact (TcpLayerTopInv.settingsNow_append_noSettings _ _ (by simp [Entry.setting])).symm
  obtain ⟨proto, view⟩ := along m
  have next := along (m + 1)
  rw [List.take_of_length_le (show tail.length ≤ m + 1 by omega), end_, ← List.append_assoc, ← List.append_assoc] at next
  rw [List.take_length_add_append] at waits limit hit silent
  rw [← thresholds_alike proto view ((before front₁).trans (set.trans (before front₂).symm))] at limit
  have form : ∃ n ms, r2 = .timeoutsAndElapsed n ms := by
    unfold thresholds r2Now at limit
    rw [before front₁] at limit
    dsimp only at limit
    split at limit
    · exact ⟨_, _, (Option.some.inj limit).symm⟩
    · exact timed r2 limit
  obtain ⟨n, ms, rfl⟩ := form
  have done := none_ (front₁.length + m) t (by rw [in_tail]; exact there) y
    (by rw [List.take_length_add_append, view.position proto]; exact waits) _
    (by rw [List.take_length_add_append]; exact limit)
    (by rw [List.take_length_add_append]; exact (reached_alike next.1 next.2 y t n ms).trans hit)
    (by rw [List.take_length_add_append, proto.answered]; exact silent)
  rw [List.length_append] at done
  omega

end TcpLayerLate
