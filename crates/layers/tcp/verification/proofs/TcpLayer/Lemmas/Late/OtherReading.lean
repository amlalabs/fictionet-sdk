import TcpLayer.Lemmas.Late.Fronts
import TcpLayer.Lemmas.Late.SameSegments

/-! # What started a timer in one reading of a record started it in every reading

Two readings give the last connection of a record one tail after two fronts (`Uniq.cut_alike`). Nothing in a
front starts a timer, and along the tail both logs show the sender the same (`SameView`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerRtoWhole TcpLayerTimerStart

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a₁ a₂ : Agreed} {front front₁ front₂ tail : List (Entry Message)}

/-- No entry of a front starts the timer of a segment. -/
theorem no_start_in_front (is_ : Uniq.Front front) {k : Nat} {e : Entry Message} (at_ : front[k]? = some e)
    {a : Agreed} {y : UInt32} : ¬ startsTimer a (front.take k) y e := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have timer := is_.no_timer _ (List.getElem_mem inside)
  have start := Unsent.of_front is_ k
  have after := Unsent.of_front is_ (k + 1)
  rw [(List.take_concat_get' _ _ inside).symm, SendStream.proj_append] at after
  cases e : front[k] with
  | sent x m =>
    rw [e] at after
    rcases after with h | ⟨y, h⟩
    · cases (List.append_eq_nil_iff.mp h).2
    · rcases List.append_eq_singleton_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  | received x m =>
    rw [e] at after
    rintro (new | ⟨⟨-, -, marks, -⟩, -⟩ | ⟨-, -, zero, -⟩)
    · rw [start.new] at new; cases new
    · rw [start.marks] at marks; cases marks
    · rcases zero with now | next
      · rw [start.zero] at now; cases now
      · rw [show proj (front.take k) ++ [.received x] = proj (front.take k) ++ proj [Entry.received x m] from rfl,
          after.zero] at next
        cases next
  | timerExpired | lowerDeferred => rw [e] at timer; cases timer
  | _ => exact id

/-- Both logs show the sender the same after as much of the tail. -/
theorem views_along (scale : windowScaleSeen (proj (front₁ ++ tail)) = true → a₁.sndShift = a₂.sndShift)
    (same : proj (front₁ ++ tail) = proj (front₂ ++ tail)) (sends : sendStream front₁ = sendStream front₂)
    (start : SameView a₁ a₂ front₁ front₂) (n : Nat) :
    SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n) := by
  have fronts : proj front₁ = proj front₂ :=
    List.append_cancel_right (by rwa [SendStream.proj_append, SendStream.proj_append] at same)
  have segments (n : Nat) : SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) := by
    have split : proj (front₁ ++ tail) = proj (front₁ ++ tail.take n) ++ proj (tail.drop n) := by
      rw [← SendStream.proj_append, List.append_assoc, List.take_append_drop]
    rw [SendStream.proj_append front₂, ← fronts, ← SendStream.proj_append]
    exact .of_scale fun both => scale (by rw [split]; exact Uniq.windowScaleSeen_mono _ _ both)
  refine ⟨segments n, ?_⟩
  induction n with
  | zero => simpa using start
  | succ n ih =>
    by_cases inside : n < tail.length
    case neg => rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.not_lt.mp inside)]
    have more : tail.take (n + 1) = tail.take n ++ [tail[n]] := (List.take_concat_get' _ _ inside).symm
    have next := segments (n + 1)
    rw [more, ← List.append_assoc, ← List.append_assoc] at next ⊢
    exact ih.snoc (segments n) _ next (by simp only [SendStream.sendStream_append, sends])

theorem reactionEnd_past (front tail : List (Entry Message)) (m : Nat) :
    reactionEnd (front ++ tail) (front.length + m) = front.length + reactionEnd tail m := by
  unfold reactionEnd
  dsimp only
  rw [Nat.add_assoc front.length m 1, List.drop_length_add_append]
  omega

/-- What an entry of the tail set off leaves one timeout in both logs. -/
theorem whole_alike {p : RtoProfile}
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n)) (m : Nat) :
    wholeRto p a₁ ((front₁ ++ tail).take (reactionEnd (front₁ ++ tail) (front₁.length + m))) =
      wholeRto p a₂ ((front₂ ++ tail).take (reactionEnd (front₂ ++ tail) (front₂.length + m))) := by
  rw [reactionEnd_past, reactionEnd_past, List.take_length_add_append, List.take_length_add_append, (along _).2.whole]

/-- The timer of the segment at `y`, started by an entry of one log, was started by an entry of the other, for
as long. -/
theorem started_alike {p : RtoProfile} {y : UInt32} {timer : Rat} (one : Uniq.Front front₁)
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n))
    (started : StartedBy p a₁ (front₁ ++ tail) (startsTimer a₁ · y ·) timer) :
    StartedBy p a₂ (front₂ ++ tail) (startsTimer a₂ · y ·) timer := by
  obtain ⟨k, e, at_, is_, runs, bound⟩ := started
  by_cases early : k < front₁.length
  · rw [List.getElem?_append_left early] at at_
    rw [List.take_append_of_le_length (Nat.le_of_lt early)] at is_
    exact absurd is_ (no_start_in_front one at_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp early)
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at at_
  rw [List.take_length_add_append] at is_
  refine ⟨front₂.length + m, e, ?_, ?_, runs.imp_right fun none_ j x more here => ?_, bound.trans_eq (by rw [whole_alike along])⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact at_
  · dsimp only
    rw [List.take_length_add_append]
    refine (along m).2.starts (along m).1 (fun x more is => ?_) is_
    obtain ⟨inside, got⟩ := List.getElem?_eq_some_iff.mp at_
    have next := (along (m + 1)).1
    rwa [(List.take_concat_get' _ _ inside).symm, got, is, ← List.append_assoc, ← List.append_assoc,
      SendStream.proj_append, SendStream.proj_append (front₂ ++ _)] at next
  · have there := none_ j x more
    rw [Nat.add_assoc, List.drop_length_add_append] at here
    rw [← List.take_add, Nat.add_assoc, List.drop_length_add_append, Nat.add_assoc, List.take_length_add_append] at there
    rw [← List.take_add, Nat.add_assoc _ m 1, Nat.add_assoc, List.take_length_add_append]
    exact ((along _).1.new x).symm.trans (there here)

end TcpLayerLate
