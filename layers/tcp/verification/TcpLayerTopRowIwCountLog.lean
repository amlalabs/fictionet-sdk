import TcpLayerTopRowRecovery

/-! # The log side of `IwCount` and `LtCredit` across steps (`TcpLayerTopRowIwCountLog`)

`IwLogKept` and `LtLogKept` for the log changes the `RowRecovery` frame theorems take: a run of
quiet entries (`Quiet`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowRecovery

set_option autoImplicit false

namespace TcpLayerTopRowIwCount

theorem rxs_snoc_quiet (tr : List (Entry Msg)) (e : Entry Msg) (q : Quiet e) :
    rxs (proj (tr ++ [e])) = rxs (proj tr) := by
  rcases q.1 with hn | ⟨t, rfl⟩
  · unfold proj; rw [List.filterMap_append]; simp [hn]
  · unfold proj rxs; simp [List.filterMap_append, Entry.event?, Event.rx?]

theorem synLost_snoc_quiet (tr : List (Entry Msg)) (e : Entry Msg) (q : Quiet e) :
    synLost (proj (tr ++ [e])) = synLost (proj tr) := by
  unfold synLost; rw [ourSyns_snoc_quiet tr e q, rxs_snoc_quiet tr e q]

theorem firstDataAcked_snoc_false (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (h : firstDataAcked a (proj (tr ++ [e])) = false) :
    firstDataAcked a (proj tr) = false := by
  cases hd : firstDataAcked a (proj tr) with
  | false => rfl
  | true =>
    have : proj (tr ++ [e]) = proj tr ++ (proj (tr ++ [e])).drop (proj tr).length := by
      unfold proj; rw [List.filterMap_append]; simp
    rw [this, firstDataAcked_append a _ _ hd] at h
    exact absurd h (by simp)

theorem recoveryEntered_false_of_append (a : Agreed) (tr es : List (Entry Msg))
    (h : recoveryEntered a (tr ++ es) = false) : recoveryEntered a tr = false := by
  cases hr : recoveryEntered a tr with
  | false => rfl
  | true => rw [recoveryEntered_append a tr es hr] at h; exact absurd h (by simp)

theorem firstDataAcked_append_false (a : Agreed) (es : List (Entry Msg)) :
    ∀ tr : List (Entry Msg), firstDataAcked a (proj (tr ++ es)) = false →
      firstDataAcked a (proj tr) = false := by
  induction es with
  | nil => intro tr h; simpa using h
  | cons e es ih =>
    intro tr h
    exact firstDataAcked_snoc_false a tr e (ih (tr ++ [e]) (by simpa using h))

/-- The log side of `IwCount` across a run of quiet entries. -/
theorem iwLogKept_append_quiet {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, Quiet e) : IwLogKept inc inc' := by
  have hest : established inc.agreed (proj (entries inc.log ++ es)) =
      established inc.agreed (proj (entries inc.log)) :=
    append_quiet_of_snoc (fun tr => established inc.agreed (proj tr))
      (fun tr e q => established_snoc_quiet _ tr e q) _ _ quiet
  have hsyn : synLost (proj (entries inc.log ++ es)) = synLost (proj (entries inc.log)) :=
    append_quiet_of_snoc (fun tr => synLost (proj tr)) (fun tr e q => synLost_snoc_quiet tr e q)
      _ _ quiet
  intro e d r
  change established inc'.agreed (proj (entries inc'.log)) = true at e
  change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at d
  rw [agreed, log] at e d r
  refine ⟨?_, ?_, recoveryEntered_false_of_append _ _ _ r, ?_, ?_⟩
  · change established inc.agreed (proj (entries inc.log)) = true
    rw [← hest]; exact e
  · exact firstDataAcked_append_false _ es _ d
  · rw [agreed, log, iwSends_append_not_sent _ _ _ (fun x hx => (quiet x hx).not_sent)]
  · intro hs
    change synLost (proj (entries inc'.log)) = true at hs
    change synLost (proj (entries inc.log)) = true
    rw [log, hsyn] at hs; exact hs

end TcpLayerTopRowIwCount
