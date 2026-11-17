import LinkNeighbor

open Aeneas Aeneas.Std Result fictionet_engine_link

namespace LinkNeighborPackets

theorem pending_update_valid {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (valid : LinkNeighbor.PendingValid store)
    (index : Usize) (queue : fictionet_core.queue.Queue B Q) (packets : List B)
    (held : QueueProofs.Holds queue packets) :
    LinkNeighbor.PendingValid { store with pending := store.pending.set index queue } := by
  intro other inside
  have oldInside : other < store.pending.val.length := by simpa only [Array.set_val_eq, List.length_set] using inside
  by_cases same : index.val = other
  · subst other
    refine ⟨packets, ?_⟩
    simpa only [Array.set_val_eq, List.getElem_set_self] using held
  · obtain ⟨previous, previousHeld⟩ := valid other oldInside
    refine ⟨previous, ?_⟩
    simpa only [Array.set_val_eq, List.getElem_set, same, ↓reduceIte] using previousHeld

theorem release_outside {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (index : Usize) (outside : index ≥ N) :
    neighbor.Neighbors.release store index = ok (none, store) := by
  simp [neighbor.Neighbors.release, outside]

theorem release {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (index : Usize)
    (queue : fictionet_core.queue.Queue B Q) (packets : List B)
    (read : store.pending.val[index.val]? = some queue)
    (held : QueueProofs.Holds queue packets) :
    ∃ next rest, neighbor.Neighbors.release store index = ok (packets.head?, next) ∧
      next.rows = store.rows ∧ next.order = store.order ∧
      next.pending = store.pending.set index rest ∧ QueueProofs.Holds rest packets.tail := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp read
  have bounded : ¬ index ≥ N := by
    have length := store.pending.property
    intro outside
    have := (UScalar.le_equiv _ _).mp outside
    omega
  obtain ⟨⟨selected, back⟩, access, selectedValue, backValue⟩ :=
    TableProofs.ok_of_spec (Array.index_mut_usize_spec store.pending index inside)
  rw [value] at selectedValue
  subst selected
  subst back
  obtain ⟨rest, pop, restHeld⟩ := QueueProofs.pop_spec queue packets held
  refine ⟨{ store with pending := store.pending.set index rest }, rest, ?_, rfl, rfl, rfl, restHeld⟩
  simp only [neighbor.Neighbors.release, bounded, ↓reduceIte, access, bind_ok,
    uncurry_apply_pair, pop]

theorem retain_absent {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (index : Usize) (packet : B)
    (absent : fictionet_core.table.Table.get store.rows index = ok none) :
    neighbor.Neighbors.retain store index packet = ok (.Err packet, store) := by
  simp only [neighbor.Neighbors.retain, absent, bind_ok]

theorem retain_outside {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (index : Usize) (packet : B) (outside : index ≥ N) :
    neighbor.Neighbors.retain store index packet = ok (.Err packet, store) := by
  simp only [neighbor.Neighbors.retain, TableProofs.get_spec]
  cases (store.rows.rows.val[index.val]?).bind TableProofs.valueOf <;>
    simp only [bind_ok, outside, ↓reduceIte]

theorem retain {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (index : Usize) (entry : neighbor.Neighbor)
    (queue : fictionet_core.queue.Queue B Q) (packets : List B) (packet : B)
    (live : fictionet_core.table.Table.get store.rows index = ok (some entry))
    (read : store.pending.val[index.val]? = some queue)
    (held : QueueProofs.Holds queue packets) :
    ∃ result next,
      neighbor.Neighbors.retain store index packet = ok (result, next) ∧
      next.rows = store.rows ∧ next.order = store.order ∧
      ((packets.length < Q.val ∧ result = .Ok () ∧
        ∃ added, next.pending = store.pending.set index added ∧
          QueueProofs.Holds added (packets ++ [packet])) ∨
       (Q.val ≤ packets.length ∧ result = .Err packet ∧ next = store)) := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp read
  have bounded : ¬ index ≥ N := by
    have length := store.pending.property
    intro outside
    have := (UScalar.le_equiv _ _).mp outside
    omega
  obtain ⟨⟨selected, back⟩, access, selectedValue, backValue⟩ :=
    TableProofs.ok_of_spec (Array.index_mut_usize_spec store.pending index inside)
  rw [value] at selectedValue
  subst selected
  subst back
  obtain ⟨result, added, push, addedHeld⟩ := QueueProofs.push_spec queue packets held packet
  refine ⟨result, { store with pending := store.pending.set index added }, ?_, rfl, rfl, ?_⟩
  · simp only [neighbor.Neighbors.retain, live, bind_ok, bounded, ↓reduceIte,
      access, uncurry_apply_pair, push]
  · rcases addedHeld with ⟨room, success, ordered⟩ | ⟨full, refused, sameAdded⟩
    · exact Or.inl ⟨room, success, added, rfl, ordered⟩
    · refine Or.inr ⟨full, refused, ?_⟩
      have same : store.pending.set index added = store.pending := by
        apply (Array.eq_iff _ _).mpr
        simp only [Array.set_val_eq, sameAdded, ← value, List.set_getElem_self]
      rw [same]

theorem release_total {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (valid : LinkNeighbor.PendingValid store) (index : Usize) :
    ∃ result next, neighbor.Neighbors.release store index = ok (result, next) ∧
      LinkNeighbor.PendingValid next := by
  by_cases inside : index.val < store.pending.val.length
  · let queue := store.pending.val[index.val]
    obtain ⟨packets, held⟩ := valid index.val inside
    have read : store.pending.val[index.val]? = some queue := by
      simp only [List.getElem?_eq_getElem inside, queue]
    obtain ⟨next, rest, call, rows, order, pending, restHeld⟩ := release store index queue packets read held
    refine ⟨packets.head?, next, call, ?_⟩
    have same : next = { store with pending := store.pending.set index rest } := by
      cases next; cases store; simp_all
    rw [same]
    exact pending_update_valid store valid index rest packets.tail restHeld
  · have outside : index ≥ N := (UScalar.le_equiv _ _).mpr (by
      have length := store.pending.property
      omega)
    exact ⟨none, store, release_outside store index outside, valid⟩

theorem retain_total {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (valid : LinkNeighbor.PendingValid store)
    (index : Usize) (packet : B) :
    ∃ result next, neighbor.Neighbors.retain store index packet = ok (result, next) ∧
      LinkNeighbor.PendingValid next := by
  by_cases inside : index.val < store.pending.val.length
  · cases selected : (store.rows.rows.val[index.val]?).bind TableProofs.valueOf with
    | none =>
      have absent : fictionet_core.table.Table.get store.rows index = ok none := by
        rw [TableProofs.get_spec, selected]
      exact ⟨.Err packet, store, retain_absent store index packet absent, valid⟩
    | some entry =>
      have live : fictionet_core.table.Table.get store.rows index = ok (some entry) := by
        rw [TableProofs.get_spec, selected]
      let queue := store.pending.val[index.val]
      obtain ⟨packets, held⟩ := valid index.val inside
      have read : store.pending.val[index.val]? = some queue := by
        simp only [List.getElem?_eq_getElem inside, queue]
      obtain ⟨result, next, call, rows, order, effect⟩ := retain store index entry queue packets packet live read held
      refine ⟨result, next, call, ?_⟩
      rcases effect with ⟨_, _, added, pending, addedHeld⟩ | ⟨_, _, rfl⟩
      · have same : next = { store with pending := store.pending.set index added } := by
          cases next; cases store; simp_all
        rw [same]
        exact pending_update_valid store valid index added (packets ++ [packet]) addedHeld
      · exact valid
  · have outside : index ≥ N := (UScalar.le_equiv _ _).mpr (by
      have length := store.pending.property
      omega)
    exact ⟨.Err packet, store, retain_outside store index packet outside, valid⟩

theorem packet_bound {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (valid : LinkNeighbor.PendingValid store) :
    (store.pending.val.map (fun queue => queue.len.val)).sum ≤ N.val * Q.val := by
  have bound : ∀ count ∈ store.pending.val.map (fun queue => queue.len.val), count ≤ Q.val := by
    intro count member
    obtain ⟨queue, queueIn, rfl⟩ := List.mem_map.mp member
    obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp queueIn
    obtain ⟨packets, held⟩ := valid index inside
    rw [held.1]
    exact held.2.1
  by_cases empty : store.pending.val.map (fun queue => queue.len.val) = []
  · rw [empty]
    simp
  · have total := List.sum_le_max_mul_length_nat empty
    have largest := bound _ (List.max_mem empty)
    have totalBound := Nat.le_trans total (Nat.mul_le_mul_right _ largest)
    simpa only [List.length_map, store.pending.property, Nat.mul_comm] using totalBound

#print axioms release
#print axioms retain
#print axioms release_total
#print axioms retain_total
#print axioms packet_bound

end LinkNeighborPackets
