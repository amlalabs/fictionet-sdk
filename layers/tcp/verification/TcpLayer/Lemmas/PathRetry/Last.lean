import TcpLayer.Inv.PathRetry.Def

/-! # The last packet of a position a reduction backs

No segment of the stream has carried the position since the reduction, so
its last packet in the whole log is the one from before the reduction. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {Message : Type}

/-- With no segment of the stream carrying `y` from index `j` on, the last
transmission of `y` is the one in the log before `j`. -/
theorem lastTxOf_of_unsent (a : Agreed) (y : UInt32) (j : Nat) :
    ∀ tr : List (Entry Message),
    (∀ k z m, j ≤ k → k < tr.length → tr[k]? = some (.sent z m) →
      streamSend a (proj (tr.take k)) z.seg = true → occupies z.seg y = false) →
    lastTxOf a tr y = lastTxOf a (tr.take j) y := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil =>
    intro _
    rw [List.take_nil]
  | append_singleton tr e ih =>
    intro unsent
    by_cases whole : tr.length < j
    · rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega)]
    · have inside : j ≤ tr.length := Nat.le_of_not_lt whole
      rw [List.take_append_of_le_length inside, lastTxOf_snoc]
      have earlier := ih (fun k z m low high entry stream =>
        unsent k z m low (by rw [List.length_append, List.length_singleton]; omega)
          (by rw [List.getElem?_append_left high]; exact entry)
          (by rw [List.take_append_of_le_length high.le]; exact stream))
      cases e with
      | sent x m =>
        have quiet := unsent tr.length x m inside
          (by rw [List.length_append, List.length_singleton]; omega) (by simp)
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at quiet
        dsimp only
        by_cases stream : streamSend a (proj tr) x.seg = true
        · rw [stream, quiet stream]
          exact earlier
        · rw [Bool.not_eq_true] at stream
          rw [stream]
          exact earlier
      | _ => exact earlier

/-- The last packet of a backed position is above the reduction's limit. -/
theorem CutBacks.last {agreed : Agreed} {tr : List (Entry Message)} {j limit : Nat} {y : UInt32}
    (backed : CutBacks agreed tr j limit y)
    (reduced : ∃ t, tr[j]? = some (.wire (.pathMtuReduced t limit))) :
    ∃ s, lastTxOf agreed tr y = some s ∧ limit < s.bytes.length + s.loc.ipOptionSize := by
  obtain ⟨s, last, large⟩ := backed.cut.oversizedBeforeCut
  obtain ⟨t, entry⟩ := reduced
  refine ⟨s, ?_, large⟩
  rw [lastTxOf_of_unsent agreed y (j + 1) tr
    (fun k z m low high sent stream => backed.unsent k z m (by omega) high sent stream)]
  have step : tr.take (j + 1) = tr.take j ++ [Entry.wire (.pathMtuReduced t limit)] := by
    rw [List.take_add_one, entry]
    rfl
  rw [step, lastTxOf_snoc]
  exact last

end TcpLayerPathRetry
