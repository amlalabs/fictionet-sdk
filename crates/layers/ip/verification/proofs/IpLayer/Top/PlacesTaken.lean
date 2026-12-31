import IpLayer.Inv.Owes

/-! # The places the reassemblies and the messages past the ring take

`State.taken` stays under the slots: it grows only by a reassembly that begins (`taken_opened`). -/

open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerQueue

private theorem messages_of_bytes (frames : List StackBoundary.Frame) : (frames.filter endsMessage).length =
    ((frames.map (·.bytes)).filter fun bytes => endsMessage ⟨[], bytes, 0⟩).length := by
  rw [List.filter_map, List.length_map]; rfl

/-- What is owed only gets less, or goes to another next hop. -/
theorem messages_le {after before : List StackBoundary.Frame}
    (kept : (after.map (·.bytes)).Sublist (before.map (·.bytes))) :
    (after.filter endsMessage).length ≤ (before.filter endsMessage).length := by
  rw [messages_of_bytes, messages_of_bytes]; exact (kept.filter _).length_le

/-- A check of what is owed that gives each frame back, to whatever next hop, or drops it. -/
theorem bytes_checked {check : StackBoundary.Frame → Option StackBoundary.Frame}
    (same : ∀ f f', check f = some f' → f'.bytes = f.bytes) :
    ∀ frames : List StackBoundary.Frame, ((frames.filterMap check).map (·.bytes)).Sublist (frames.map (·.bytes))
  | [] => .refl _
  | f :: rest => by
    cases checked : check f with
    | none => rw [List.filterMap_cons_none checked]; exact (bytes_checked same rest).cons _
    | some f' =>
      rw [List.filterMap_cons_some checked, List.map_cons, List.map_cons, same f f' checked]
      exact (bytes_checked same rest).cons_cons _

theorem taken_kept {q q' : State} (kept : (q'.owed.map (·.bytes)).Sublist (q.owed.map (·.bytes)))
    (table : q'.reasm.length ≤ q.reasm.length := by exact Nat.le_refl _) (ring : q'.ring = q.ring := by rfl) :
    q'.taken ≤ q.taken := by
  have := messages_le kept
  simp only [State.taken, State.waiting, State.messages, ring]; omega

/-- A table with some of the reassemblies takes no more places. -/
theorem taken_fewer {q : State} {table : List (Key × Reassembly)} (apart : table.Pairwise fun a b => a.1 ≠ b.1)
    (sub : ∀ e ∈ table, e ∈ q.reasm) : State.taken { q with reasm := table } ≤ q.taken :=
  taken_kept (.refl _) (List.subperm_of_subset (apart.imp fun apart same => apart (congrArg Prod.fst same)) sub).length_le

/-- A reassembly begins only where no waiting message has the place (`Unplaced`). -/
theorem taken_opened {q : State} {table : List (Key × Reassembly)}
    (grown : table.length ≤ q.reasm.length ∨
      (q.waiting = 0 ∨ q.taken < q.slots) ∧ table.length ≤ q.reasm.length + 1)
    (fits : table.length ≤ q.slots) (kept : q.taken ≤ q.slots) : State.taken { q with reasm := table } ≤ q.slots := by
  change table.length + q.waiting ≤ q.slots
  simp only [State.taken] at grown kept
  omega

/-- A message that comes to a ring with room, or from a reassembly that ended, takes no more places. -/
theorem taken_owing {q : State} {owe : List StackBoundary.Frame} {table : List (Key × Reassembly)}
    (one : (owe.filter endsMessage).length ≤ 1)
    (room : owe = [] ∧ table.length ≤ q.reasm.length ∨ q.messages < q.ring ∧ table.length ≤ q.reasm.length ∨
      table.length < q.reasm.length) :
    State.taken { q with owed := q.owed ++ owe, reasm := table } ≤ q.taken := by
  simp only [State.taken, State.waiting, State.messages, List.filter_append, List.length_append] at room ⊢
  rcases room with ⟨rfl, less⟩ | ⟨_, _⟩ | _
  · simp only [List.filter_nil, List.length_nil]; omega
  · omega
  · omega

/-- A message goes only while the ring has room for it. -/
theorem taken_sent {q : State} {owe : List StackBoundary.Frame} (one : (owe.filter endsMessage).length ≤ 1)
    (room : owe = [] ∨ q.messages < q.ring) : State.taken { q with owed := q.owed ++ owe } ≤ q.taken :=
  taken_owing (table := q.reasm) one (room.imp (⟨·, Nat.le_refl _⟩) (.inl ⟨·, Nat.le_refl _⟩))

/-- So what is owed then has a place in the ring, or nothing came. -/
theorem messages_sent {q : State} {owe : List StackBoundary.Frame} (one : (owe.filter endsMessage).length ≤ 1)
    (room : owe = [] ∨ q.messages < q.ring) :
    q.owed ++ owe = q.owed ∨ State.messages { q with owed := q.owed ++ owe } ≤ q.ring := by
  refine room.imp (fun none_ => by rw [none_, List.append_nil]) fun room => ?_
  simp only [State.messages, List.filter_append, List.length_append] at room ⊢
  omega

/-- One frame ends at most one message. -/
theorem ends_option (owe : Option StackBoundary.Frame) : (owe.toList.filter endsMessage).length ≤ 1 :=
  (List.length_filter_le _ _).trans (by cases owe <;> simp)

/-- A new datagram that is not `Unplaced` has a place that no waiting message has. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.room_of_placed {q : State} {k : Key} (placed : ¬ Unplaced q k) (new : ∀ r, (k, r) ∉ q.reasm) :
    q.waiting = 0 ∨ q.taken < q.slots := by
  have : ¬ (q.waiting ≠ 0 ∧ q.slots ≤ q.taken) := fun full => placed ⟨full, new⟩
  omega

end IpLayerQueue
