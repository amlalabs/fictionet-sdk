import TlsTrace.Relation

namespace TlsTrace
open Tls

def sentAlerts (rs : List Record) (fromServer : Bool) : List AlertMsg :=
  rs.filterMap fun r =>
    if r.fromServer == fromServer && r.kind == ContentType.alert then
      some ⟨r.fragment.getD 0 0, r.fragment.getD 1 0⟩
    else none

def alertClosureTrace (rs : List Record) (fromServer : Bool) : List Ev :=
  (sentAlerts rs fromServer).map Ev.sendAlert ++ [.closeWrite]

/-- The closure obligation in the wire part of `RuntimeTraceOk`, for
the observed write EOF and preceding outgoing alerts. -/
theorem CloseOk.wire {rs : List Record} {server : Bool} (h : CloseOk rs server) :
    ∃ i a, i < (sentAlerts rs server).length ∧
      (alertClosureTrace rs server)[i]? = some (.sendAlert a) ∧
      (a.description = Alert.closeNotify ∨ Alert.IsError a.description) := by
  obtain ⟨r, hr, dir, kind, close⟩ := h
  let a : AlertMsg := ⟨r.fragment.getD 0 0, r.fragment.getD 1 0⟩
  have member : a ∈ sentAlerts rs server := by
    apply List.mem_filterMap.mpr
    exact ⟨r, hr, by simp [dir, kind, a]⟩
  obtain ⟨i, lt, read⟩ := List.mem_iff_getElem.mp member
  refine ⟨i, a, lt, ?_, close⟩
  have mapped : i < ((sentAlerts rs server).map Ev.sendAlert).length := by simpa using lt
  rw [alertClosureTrace, List.getElem?_append_left mapped, List.getElem?_map,
    List.getElem?_eq_getElem lt, read]
  rfl

end TlsTrace
