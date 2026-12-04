import TcpProtoSpec.Endpoint

/-! # `EmitStreamOblResidual.open_refused`

* `openActive_of_openedActively`: the last OPEN of a log was active, so the log has an
  active OPEN call (`openedActively` reads the log's last OPEN, `lastCall`).
* `open_refused_of_opened`: the `open_refused` field of an emitted segment from the
  emit's own `openedActively` fact for an initial SYN
  (`TcpLayerTopTimersRowEmit.openedActively_of_initial_send`, RFC 9293 §3.9.1.1 MUST-46:
  an initial SYN goes out only for an active OPEN that was carried out).
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopStreamOpenRefused

/-- A log whose last OPEN was active has an active OPEN call. -/
theorem openActive_of_openedActively {M : Type} (tr : List (Entry M))
    (h : openedActively tr = true) :
    ∃ k t' l' b' r', k < tr.length ∧ tr[k]? = some (.user t' (.openActive l' b' r')) := by
  unfold openedActively lastCall at h
  rw [List.head?_filterMap] at h
  have hsome : List.findSome? _ tr.reverse = some true := beq_iff_eq.mp h
  obtain ⟨e, he, hg⟩ := List.exists_of_findSome?_eq_some hsome
  have he' : e ∈ tr := List.mem_reverse.mp he
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he'
  cases e with
  | user t c =>
    cases c with
    | openActive l b r =>
      exact ⟨k, t, l, b, r, hk, by rw [List.getElem?_eq_getElem hk, hke]⟩
    | openPassive _ => simp at hg
    | _ => simp at hg
  | _ => simp at hg

/-- **`EmitStreamOblResidual.open_refused`** from the emit's `openedActively` fact for an
initial SYN: whatever OPEN was refused earlier, an initial SYN belongs to an active OPEN
call of the log. -/
theorem open_refused_of_opened {M : Type} (net : Network) (tr : List (Entry M)) (x : Tx)
    (opened : x.seg.isInitialSyn = true → openedActively tr = true) :
    ∀ i t l b r e, i < tr.length → tr[i]? = some (.refused t (.openActive l b r) e) →
      (b = true ∨ net.remoteInvalid = true) →
      x.seg.isInitialSyn = true →
      ∃ k t' l' b' r', k < tr.length ∧ tr[k]? = some (.user t' (.openActive l' b' r')) :=
  fun _ _ _ _ _ _ _ _ _ hsyn => openActive_of_openedActively tr (opened hsyn)

end TcpLayerTopStreamOpenRefused

#print axioms TcpLayerTopStreamOpenRefused.openActive_of_openedActively
#print axioms TcpLayerTopStreamOpenRefused.open_refused_of_opened
