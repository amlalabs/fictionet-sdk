import TcpLayer.Lemmas.Close.Abort.Records.StampedSentFits
import TcpLayer.Lemmas.Late.Fronts

/-! # Every reading of a connection shows the same keep-alives unanswered

Two logs of one connection have one tail after two fronts. No keep-alive goes in a front, and after every part of the
tail both show the sender the same, so the same segments are keep-alives (`keepAlivesUnanswered_alike`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {front front₁ front₂ tail log : List (Entry Message)} {a a₁ a₂ : Agreed}

private theorem front_none (is_ : Uniq.Front front) : keepAlivesUnanswered a front = 0 := by
  by_contra some_
  have acked := TcpLayerTopCloseAbort.keepAlivesUnanswered_pos_synAcked (Nat.pos_of_ne_zero some_)
  have unsent := Unsent.of_front is_ front.length
  rw [List.take_length] at unsent
  rw [unsent.state] at acked
  cases acked

private theorem keepAlivesUnanswered_snoc (e : Entry Message) :
    keepAlivesUnanswered a (log ++ [e]) = match e with
      | .sent x _ =>
        if keepAliveForm (sndState a (proj log)) x.seg && !isWindowProbe a log x.seg then
          keepAlivesUnanswered a log + 1 else keepAlivesUnanswered a log
      | .received r _ => if r.d.action == .process then 0 else keepAlivesUnanswered a log
      | _ => keepAlivesUnanswered a log := by
  rw [keepAlivesUnanswered, prefixes_append_singleton, List.foldl_append]
  rfl

theorem keepAlivesUnanswered_alike (one : Uniq.Front front₁) (two : Uniq.Front front₂)
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n)) (n : Nat) :
    keepAlivesUnanswered a₁ (front₁ ++ tail.take n) = keepAlivesUnanswered a₂ (front₂ ++ tail.take n) := by
  induction n with
  | zero => rw [List.take_zero, List.append_nil, List.append_nil, front_none one, front_none two]
  | succ n ih =>
    by_cases inside : n < tail.length
    · obtain ⟨same, view⟩ := along n
      have form (s : Segment) : keepAliveForm (sndState a₁ (proj (front₁ ++ tail.take n))) s =
          keepAliveForm (sndState a₂ (proj (front₂ ++ tail.take n))) s := by
        obtain ⟨-, una, nxt, acked⟩ := same.core
        rw [keepAliveForm, keepAliveForm, una, nxt, acked]
      rw [List.take_succ_eq_append_getElem inside, ← List.append_assoc, ← List.append_assoc]
      simp only [keepAlivesUnanswered_snoc, view.probe same, form, ih]
    · rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.not_lt.mp inside)]

end TcpLayerLate
