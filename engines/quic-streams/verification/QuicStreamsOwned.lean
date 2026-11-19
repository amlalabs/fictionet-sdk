import QuicStreamsMemory

/-!
Owned application writes consume local storage, not peer flow-control
credit. The reference machine's byte history is proof state; a runtime
sender must retain only its bounded unsent and unacknowledged ranges.
These lemmas establish the changed protocol admission, not that live
storage refinement.
-/

namespace QuicStreamSpec

open scoped Classical

noncomputable section

theorem total_replace_same {m : Machine} {s t : Stream} {f : Stream → Nat}
    (member : m.streams s.id = some s) (same : f t = f s) :
    total (replace m s.id t) f = total m f := by
  refine total_congr (m := m) (m' := replace m s.id t) (f := f) ?_ rfl
  intro id
  by_cases equal : id = s.id
  · subst id
    simp [replace, member, same]
  · simp [replace, Function.update, equal]

/-- Transferring an owned range records its exact bytes, without a credit
request or grant. Queuing bytes cannot change sent offsets or final sizes. -/
theorem owned_write_taken {m : Machine} {s : Stream} (span : ByteStream.Service.Range)
    (connection : m.closed = false) (member : m.streams s.id = some s)
    (live : s.send = .ready ∨ s.send = .send) (notFinished : s.sendFinal = none)
    (range : s.sendBytes.length + span.bytes.length < bound)
    (room : WriteRoom s span.footprint)
    (sent : emitted m ≤ m.peerMaxData) (charged : claimed m ≤ m.peerMaxData) :
    let t := { s with sendBytes := s.sendBytes ++ span.bytes, writes := s.writes ++ [span.footprint], writeBlockedNotified := false }
    MachineStep m (.write s.id span) [] (replace m s.id t) ∧
      emitted (replace m s.id t) = emitted m ∧
      claimed (replace m s.id t) = claimed m := by
  dsimp only
  have emittedSame : emitted (replace m s.id { s with sendBytes := s.sendBytes ++ span.bytes, writes := s.writes ++ [span.footprint], writeBlockedNotified := false }) = emitted m :=
    total_replace_same member rfl
  have chargeSame : claimed (replace m s.id { s with sendBytes := s.sendBytes ++ span.bytes, writes := s.writes ++ [span.footprint], writeBlockedNotified := false }) = claimed m :=
    total_replace_same member rfl
  refine ⟨.stream connection member (.write live notFinished range room) ?_ ?_ ?_,
    emittedSame, chargeSame⟩
  · intro offset bytes fin impossible
    cases impossible
  · simpa only [emittedSame] using sent
  · simpa only [chargeSame] using charged

/-- A zero peer limit does not forbid an application transfer. It does
forbid transmitting any positive number of bytes. The caller still needs
local Room before using owned_write_taken. -/
theorem no_data_at_zero_credit {s t : Stream} {offset : Nat} {bytes : List UInt8}
    {fin : Bool} {effects : List Effect} (zero : s.peerLimit = 0)
    (step : StreamStep s (.transmit (.stream s.id offset bytes fin)) effects t) :
    bytes = [] := by
  cases step with
  | transmit _ _ _ _ _ credit _ _ _ _ _ =>
    have size : bytes.length = 0 := by omega
    exact List.length_eq_zero_iff.mp size

/-- Finishing a queued stream preserves the need for blocked reporting.
Finish fixes the final offset; it does not pretend queued bytes were sent. -/
theorem finish_keeps_waiting {s t : Stream} {effects : List Effect}
    (waiting : WriteWaiting s) (step : StreamStep s (.finish s.id) effects t) :
    WriteWaiting t := by
  cases step
  exact waiting

/-- The actual write step preserves the transferred range's content. -/
theorem owned_write_content {s t : Stream} {span : ByteStream.Service.Range}
    {effects : List Effect} (step : StreamStep s (.write s.id span) effects t) :
    t.sendBytes = s.sendBytes ++ span.bytes ∧ t.emitted = s.emitted ∧
      t.peerLimit = s.peerLimit ∧ effects = [] := by
  cases step
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms owned_write_taken
#print axioms no_data_at_zero_credit
#print axioms finish_keeps_waiting
#print axioms owned_write_content

end

end QuicStreamSpec

