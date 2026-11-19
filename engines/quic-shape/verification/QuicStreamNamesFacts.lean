module
public import QuicStreamsMemory
@[expose] public section

namespace QuicStreamSpec

/-- RFC 9000 section 2.1: a name at or above its type's mark has no row. The
converse does not hold: retirement deletes the row of a name below the mark
and keeps the mark (`MachineStep.retire`), so such a name is absent too. -/
theorem fresh_absent {m : Machine} (names : Names m) {id : Nat}
    (fresh : m.nextNames (id % 4) ≤ id / 4) : m.streams id = none := by
  cases lookup : m.streams id with
  | none => rfl
  | some s => exact False.elim (Nat.not_lt_of_ge fresh (names.keyed id s lookup).2.2)

/-- Open notifications form a contiguous arithmetic progression of IDs. -/
theorem createdIds_range {m : Machine} (names : Names m) (id : Nat) :
    createdIds m id =
      List.range' (4 * m.nextNames (id % 4) + id % 4) (id / 4 + 1 - m.nextNames (id % 4)) 4 := by
  unfold createdIds
  rw [List.filter_eq_self.mpr]
  · apply List.ext_getElem
    · simp
    · intro i l r
      simp only [List.getElem_map, List.getElem_range, List.getElem_range']
      omega
  · intro j member
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp member
    rw [decide_eq_true_eq]
    cases lookup : m.streams (4 * (m.nextNames (id % 4) + n) + id % 4) with
    | none => rfl
    | some s =>
      have below := (names.keyed _ s lookup).2.2
      have kind : (4 * (m.nextNames (id % 4) + n) + id % 4) % 4 = id % 4 := by omega
      rw [kind] at below
      omega

#print axioms createdIds_range

theorem closed_no_open {m next : Machine} {effects : List Effect} {dir : Dir}
    (closed : m.closed = true) (h : MachineStep m (.open dir) effects next) : False := by
  cases h with
  | stream _ _ step _ _ _ => cases step
  | «open» live _ _ _ => simp [closed] at live
  | blocked live _ _ => simp [closed] at live

theorem total_replace_preserved {m : Machine} {s t : Stream}
    (member : m.streams s.id = some s) (f : Stream → Nat) (same : f t = f s) :
    total (replace m s.id t) f = total m f := by
  apply total_congr
  · intro id
    by_cases hit : id = s.id
    · subst id
      simp [replace, member, same]
    · simp [replace, Function.update_of_ne hit]
  · rfl

#print axioms total_replace_preserved

def written (s : Stream) (span : ByteStream.Service.Range) : Stream :=
  { s with sendBytes := s.sendBytes ++ span.bytes,
           writes := s.writes ++ [span.footprint], writeBlockedNotified := false }

theorem write_absent {m : Machine} {id : Nat} {span : ByteStream.Service.Range}
    (absent : m.streams id = none) :
    ¬ ∃ effects next, MachineStep m (.write id span) effects next := by
  rintro ⟨_, _, step⟩
  cases step with
  | stream _ found action _ _ _ =>
    cases action
    simp [absent] at found

/-- A row that is still present accepts a priority change, whatever its
halves' states: a row terminal in both directions takes it until
`MachineStep.retire` deletes the row. -/
theorem priority_enabled {m : Machine} {s : Stream} (value : Nat)
    (live : m.closed = false) (member : m.streams s.id = some s) (flow : FlowControl m) :
    ∃ next, MachineStep m (.priority s.id value) [] next ∧
      next.streams s.id = some { s with priority := value } := by
  let t : Stream := { s with priority := value }
  have accounted (f : Stream → Nat) (preserved : f t = f s) :
      total (replace m s.id t) f = total m f := total_replace_preserved member f preserved
  refine ⟨replace m s.id t, .stream live member .priority ?_ ?_ ?_, ?_⟩
  · intro _ _ _ eq
    cases eq
  · unfold emitted
    rw [accounted _ rfl]
    exact flow.emittedLimit
  · unfold claimed
    rw [accounted _ rfl]
    exact flow.claimedLimit
  · simp [replace, t]

#print axioms priority_enabled

/-- RFC 9000 section 2.1: a name with no row takes no priority change. This
covers a retired name: its row is deleted and its ID is never used again. -/
theorem priority_absent {m : Machine} {id value : Nat} (absent : m.streams id = none) :
    ¬ ∃ effects next, MachineStep m (.priority id value) effects next := by
  rintro ⟨_, _, step⟩
  cases step with
  | stream _ found action _ _ _ =>
    cases action
    simp [absent] at found

#print axioms priority_absent

end QuicStreamSpec
