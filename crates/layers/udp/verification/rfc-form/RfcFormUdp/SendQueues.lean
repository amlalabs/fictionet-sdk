import RfcFormUdp

/-! # The queues a send may wait in -/

set_option autoImplicit false

namespace Udp.Host

variable {q : Run} {req : SendRequest}

/-- Each is that of a socket, with what waits in it. -/
theorem Run.mem_sendQueues {queue : SendQueue} : queue ∈ q.sendQueues req ↔ ∃ slot s, q.sockets[slot]? = some s ∧
    (q.permits req s = true ∨ ∀ other ∈ q.sockets, q.permits req other = false) ∧
    queue = { toQueueSize := s.toQueueSize, waiting := (q.sending.filter (·.slot == slot)).map (queuedLen ·.req) } := by
  simp only [Run.sendQueues, List.mem_map, List.mem_filter, Prod.exists, List.mk_mem_zipIdx_iff_getElem?, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true]
  exact ⟨fun ⟨s, slot, ⟨at_, may⟩, is⟩ => ⟨slot, s, at_, may, is.symm⟩, fun ⟨slot, s, at_, may, is⟩ => ⟨s, slot, ⟨at_, may⟩, is.symm⟩⟩

/-- Where there is a socket, a send has a queue to wait in. -/
theorem Run.sendQueues_ne_nil (some_ : q.sockets ≠ []) : q.sendQueues req ≠ [] := by
  obtain ⟨s, among, may⟩ : ∃ s ∈ q.sockets, q.permits req s = true ∨ ∀ other ∈ q.sockets, q.permits req other = false := by
    by_cases any : ∃ s ∈ q.sockets, q.permits req s = true
    · obtain ⟨s, among, permits⟩ := any
      exact ⟨s, among, .inl permits⟩
    · obtain ⟨s, among⟩ := List.exists_mem_of_ne_nil _ some_
      exact ⟨s, among, .inr (by simpa using any)⟩
  obtain ⟨slot, at_⟩ := List.mem_iff_getElem?.mp among
  exact List.ne_nil_of_mem (Run.mem_sendQueues.mpr ⟨slot, s, at_, may, rfl⟩)

end Udp.Host
