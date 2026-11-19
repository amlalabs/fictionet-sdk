module
public import QuicStreamsMemory
@[expose] public section

namespace QuicStreamSpec

/-- The four marks describe exactly which stream names have been created. -/
theorem names_absent_iff {m : Machine} (names : Names m) (id : Nat) :
    m.streams id = none ↔ m.nextNames (id % 4) ≤ id / 4 := by
  constructor
  · intro absent
    by_contra! lower
    have present := names.lower (id % 4) (id / 4) (by omega) lower
    have key : 4 * (id / 4) + id % 4 = id := by omega
    simp [key, absent] at present
  · intro fresh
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

/-- A retired row still participates in ordinary stream actions. Its
priority can change despite both halves having reached their terminal states. -/
theorem retired_priority_enabled {m : Machine} {s : Stream} (value : Nat)
    (live : m.closed = false) (member : m.streams s.id = some s)
    (retired : s.retired = true) (flow : FlowControl m) :
    ∃ next, MachineStep m (.priority s.id value) [] next ∧
      next.streams s.id = some { s with priority := value, retired := true } := by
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
  · simp [replace, t, retired]

#print axioms retired_priority_enabled

end QuicStreamSpec
