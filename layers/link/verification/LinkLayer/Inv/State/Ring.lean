import LinkLayer.Effect.PullPop
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.StationSend
import RfcFormLinkReading

/-! # Link layer verification: state invariant, readings, and low-level helpers

This file: `ringElems`, `ringElems_zero`, `ringElems_pop`, `ringElems_push`, `queue_up_spec`, `owe_up_spec`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

/-! ## Ring buffer helpers -/

/-- Elements of a ring buffer of capacity `cap`, in FIFO order. -/
def ringElems {α : Type} [Inhabited α] (buf : List α) (start len cap : Nat) : List α :=
  (List.range len).map fun i => buf.getD ((start + i) % cap) default

theorem ringElems_zero {α : Type} [Inhabited α] (buf : List α) (start cap : Nat) :
    ringElems buf start 0 cap = [] := rfl

theorem ringElems_pop {α : Type} [Inhabited α] (buf : List α) (start len cap : Nat)
    (_hcap : 0 < cap) :
    ringElems buf start (len + 1) cap =
      buf.getD (start % cap) default :: ringElems buf ((start + 1) % cap) len cap := by
  unfold ringElems
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ List.cons (by simp) ?_
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1
  rw [Nat.add_mod ((start + 1) % cap) i cap, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  omega

theorem ringElems_push {α : Type} [Inhabited α] (buf : List α) (start len cap : Nat) (x : α)
    (hbuf : buf.length = cap) (hstart : start < cap) (hlen : len < cap) :
    ringElems (buf.set ((start + len) % cap) x) start (len + 1) cap =
      ringElems buf start len cap ++ [x] := by
  unfold ringElems
  rw [List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    have hne : (start + i) % cap ≠ (start + len) % cap := by
      intro heq
      have h1 : (start + i) % cap = if start + i < cap then start + i else start + i - cap := by
        split <;> rename_i hc
        · exact Nat.mod_eq_of_lt hc
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (start + len) % cap = if start + len < cap then start + len else start + len - cap := by
        split <;> rename_i hc
        · exact Nat.mod_eq_of_lt hc
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at heq
      split at heq <;> split at heq <;> omega
    have hlt1 : (start + i) % cap < buf.length := by rw [hbuf]; exact Nat.mod_lt _ (by omega)
    have hlt2 : (start + i) % cap < (buf.set ((start + len) % cap) x).length := by
      rw [List.length_set]; exact hlt1
    rw [LinkStationSend.getD_eq _ _ _ hlt2, LinkStationSend.getD_eq _ _ _ hlt1,
      List.getElem_set_ne (Ne.symm hne)]
  · have hlt : (start + len) % cap < (buf.set ((start + len) % cap) x).length := by
      rw [List.length_set, hbuf]; exact Nat.mod_lt _ (by omega)
    rw [LinkStationSend.getD_eq _ _ _ hlt, List.getElem_set_self]

/-- What `queue_up_spec` gives about `s'`. -/
structure QueueUpSpecPost (s : ArrayLink) (item : OwedUp) (limit : Usize) (s' : ArrayLink) : Prop where
  run : fictionet_layer_link.Link.queue_up Mem s item limit = ok (true, s')
  start_eq : s'.owed_up_start = s.owed_up_start
  len_eq : s'.owed_up_len.val = s.owed_up_len.val + 1
  frame : s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  ring : ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32 =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [item]

/-- Enqueuing with room appends exactly one item to the native upward queue. -/
theorem queue_up_spec (s : ArrayLink) (item : OwedUp) (limit : Usize)
    (hs : s.owed_up_start.val < 32) (capacity : limit.val ≤ 32)
    (hlen : s.owed_up_len.val < limit.val) :
    ∃ s', QueueUpSpecPost s item limit s' := by
  have hlt : s.owed_up_len < limit := hlen
  obtain ⟨at', hat, hatv⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_up_start) (y := s.owed_up_len) (by scalar_tac))
  obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : Usize,
      (if at' ≥ 32#usize then at' - 32#usize else ok at') = ok at1 ∧
      at1.val = (s.owed_up_start.val + s.owed_up_len.val) % 32 := by
    by_cases hge : at' ≥ 32#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := at') (y := 32#usize) (by scalar_tac))
      refine ⟨r, hr, ?_⟩
      have h1 : s.owed_up_start.val + s.owed_up_len.val ≥ 32 := by scalar_tac
      have h2 : s.owed_up_start.val + s.owed_up_len.val - 32 < 32 := by omega
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]; scalar_tac
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      refine ⟨at', rfl, ?_⟩
      have hlt32 : s.owed_up_start.val + s.owed_up_len.val < 32 := by
        have : ¬ (at'.val ≥ 32) := fun hc => hge (by scalar_tac)
        omega
      rw [Nat.mod_eq_of_lt hlt32]; omega
  have hat1_32 : at1.val < 32 := by rw [hat1v]; omega
  have size : s.owed_up.val.length = 32 := s.owed_up.property
  obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.owed_up.to_slice at1 item (by simp [Slice.length, Array.val_to_slice, size]; exact hat1_32))
  obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
  let s' : ArrayLink := { s with owed_up := arrayMutBack s.owed_up pl1, owed_up_len := len1 }
  refine ⟨s', { run := ?_, start_eq := rfl, len_eq := by scalar_tac, frame := rfl, ring := ?_ }⟩
  · unfold fictionet_layer_link.Link.queue_up
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    rw [up_capacity_spec s, Std.bind_ok, hat, Std.bind_ok]
    rw [hat1, Std.bind_ok]
    rw [mem_owed_up_mut, array_as_mut_eq, Std.bind_ok]
    simp only [uncurry_apply_pair]
    rw [hpl1, Std.bind_ok]
    rw [hlen1, Std.bind_ok]
  have hbv : s'.owed_up.val = s.owed_up.val.set ((s.owed_up_start.val + s.owed_up_len.val) % 32) item := by
    change (arrayMutBack s.owed_up pl1).val = _
    have setValue : (s.owed_up.to_slice.set at1 item).val = s.owed_up.val.set at1.val item := by
      simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    have hpl1_val : pl1.val = s.owed_up.val.set at1.val item := by
      rw [hpl1v, setValue]
    rw [arrayMutBack_val s.owed_up pl1 (by rw [hpl1_val, List.length_set, size]; rfl), hpl1_val, hat1v]
  have hlen_eq : s'.owed_up_len.val = s.owed_up_len.val + 1 := by scalar_tac
  rw [hbv, hlen_eq]
  exact ringElems_push s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 item s.owed_up.property hs (by omega)

/-- What `owe_up_spec` gives about `s'`. -/
structure OweUpSpecPost (s : ArrayLink) (item : OwedUp) (s' : ArrayLink) : Prop where
  run : fictionet_layer_link.Link.owe_up Mem s item = ok (true, s')
  start_eq : s'.owed_up_start = s.owed_up_start
  len_eq : s'.owed_up_len.val = s.owed_up_len.val + 1
  frame : s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  ring : ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32 =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [item]

/-- Ordinary notices use the configured admission threshold and the shared FIFO. -/
theorem owe_up_spec (s : ArrayLink) (item : OwedUp)
    (hs : s.owed_up_start.val < 32)
    (hcap : s.upward_notices.val ≤ 32)
    (hlen : s.owed_up_len.val < s.upward_notices.val) :
    ∃ s', OweUpSpecPost s item s' := by
  obtain ⟨s', post⟩ :=
    queue_up_spec s item s.upward_notices hs hcap hlen
  refine ⟨s', { run := ?_, start_eq := post.start_eq, len_eq := post.len_eq,
                frame := post.frame, ring := post.ring }⟩
  unfold fictionet_layer_link.Link.owe_up
  exact post.run

/-- What `fail_due_arp_step` gives about `updated`, `next`. -/
structure FailDueArpStepPost (s : ArrayLink) (now : U64) (index : Usize) (row : Neighbour) (updated : ArrayLink) (next : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.fail_due_arp_loop Mem s now index =
      fictionet_layer_link.Link.fail_due_arp_loop Mem updated now next
  next_eq : next.val = index.val + 1
  frame : updated = { s with
      neighbours := updated.neighbours, owed_up := updated.owed_up, owed_up_len := updated.owed_up_len }
  rows : updated.neighbours.val = s.neighbours.val.set index.val
      { row with kept := .Empty, «until» := core.num.U64.saturating_add now s.unreachable_ms, want := .No }
  count : updated.owed_up_len.val = s.owed_up_len.val + 1
  items : ringElems updated.owed_up.val updated.owed_up_start.val updated.owed_up_len.val 32 =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [.Unreachable4 row.address]

/-- A due IPv4 row with queue space is put into cooldown and its notice is appended
before the scan continues. -/
theorem fail_due_arp_step (s : ArrayLink) (now : U64) (index : Usize) (row : Neighbour)
    (entry : s.neighbours.val[index.val]? = some row) (pending : row.kept = .Unresolved)
    (attempts : row.sent = ARP_ATTEMPTS) (elapsed : spaced row.asked now = ok true)
    (start : s.owed_up_start.val < 32) (room : s.owed_up_len.val < 32) :
    ∃ updated next, FailDueArpStepPost s now index row updated next := by
  obtain ⟨indexBound, _⟩ := List.getElem?_eq_some_iff.mp entry
  have sliceBound : index.val < s.neighbours.to_slice.length := by
    simpa [Slice.length, Array.val_to_slice] using indexBound
  have length : fictionet_layer_link.Link.neighbours_len Mem s = ok 8#usize := by
    unfold fictionet_layer_link.Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  have indexEight : index.val < 8 := by
    have size : s.neighbours.val.length = 8 := s.neighbours.property
    omega
  have atEntry : index < 8#usize := by scalar_tac
  have rowValue : (s.neighbours.val[index.val]'indexBound) = row := by
    rw [List.getElem?_eq_getElem indexBound] at entry
    exact Option.some.inj entry
  obtain ⟨read, readResult, readValue⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index sliceBound)
  have readRow : read = row := by
    exact (by simpa only [Array.val_to_slice] using readValue : read = _).trans rowValue
  obtain ⟨queued, queue_up_post⟩ :=
    queue_up_spec s (.Unreachable4 row.address) 32#usize start (by decide) room
  have queuedRun := queue_up_post.run
  have queuedLength := queue_up_post.len_eq
  have queuedState := queue_up_post.frame
  have queue := queue_up_post.ring
  have neighbours : queued.neighbours = s.neighbours := by
    have frame := congrArg (fun q : ArrayLink => q.neighbours) queuedState
    exact frame
  have unreachable : queued.unreachable_ms = s.unreachable_ms := by
    have frame := congrArg (fun q : ArrayLink => q.unreachable_ms) queuedState
    exact frame
  obtain ⟨⟨current, replace⟩, updateRun, updateValue, updateBack⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice index sliceBound)
  have currentRow : current = row := by
    exact (by simpa only [Array.val_to_slice] using updateValue : current = _).trans rowValue
  have canAdvance : index.val + (1#usize).val ≤ Usize.max := by
    have maxEight : 8 ≤ Usize.max := by
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.numBits, bits]
    change index.val + 1 ≤ Usize.max
    omega
  obtain ⟨next, add, nextValue⟩ :=
    LinkStationSend.ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) canAdvance)
  let cooled : Neighbour :=
    { row with kept := .Empty, «until» := core.num.U64.saturating_add now queued.unreachable_ms, want := .No }
  let updated : ArrayLink :=
    { queued with neighbours := arrayMutBack s.neighbours (replace cooled) }
  refine ⟨updated, next, { run := ?_,
                           next_eq := nextValue,
                           frame := ?_,
                           rows := ?_,
                           count := queuedLength,
                           items := queue }⟩
  · rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, length, Std.bind_ok, ite_eq_left atEntry]
    simp only [array_as_ref_eq, Std.bind_ok, readResult, readRow, pending, attempts, elapsed,
      up_capacity_spec s, queuedRun, add, ↓reduceIte, lift]
    simp only [array_as_mut_eq, Std.bind_ok]
    change ((if true = true then do
          let (current, replace) ← queued.neighbours.to_slice.index_mut_usize index
          let cooledRow := { current with
            kept := Kept.Empty, «until» := core.num.U64.saturating_add now queued.unreachable_ms, want := Want.No }
          ok { queued with neighbours := arrayMutBack queued.neighbours (replace cooledRow) }
        else ok queued) >>= fun updatedState =>
      fictionet_layer_link.Link.fail_due_arp_loop Mem updatedState now next) = _
    rw [ite_eq_left (show true = true from rfl), neighbours, updateRun, Std.bind_ok, currentRow]
    change (ok updated >>= fun updatedState =>
      fictionet_layer_link.Link.fail_due_arp_loop Mem updatedState now next) = _
    simp only [Bind.bind, Std.bind_ok]
  · have frame := congrArg (fun q : ArrayLink => { q with neighbours := updated.neighbours }) queuedState
    exact frame
  · change (arrayMutBack s.neighbours (replace cooled)).val = _
    have value : (replace cooled).val = s.neighbours.val.set index.val cooled := by
      rw [updateBack]
      simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    rw [arrayMutBack_val _ _ (by rw [value, List.length_set]; exact s.neighbours.property), value]
    simp only [cooled, unreachable]

/-- One ARP failure updates its slot and appends its notice in the same step. -/
structure ArpFailureUpdate (now : U64) (index : Nat) (before after : ArrayLink) (row : Neighbour) : Prop where
  entry : before.neighbours.val[index]? = some row
  due : ArpFailureDue row now
  room : before.owed_up_len.val < 32
  fields : after = { before with
    neighbours := after.neighbours, owed_up := after.owed_up, owed_up_len := after.owed_up_len }
  neighbours : after.neighbours.val = before.neighbours.val.set index
    { row with kept := .Empty, «until» := core.num.U64.saturating_add now before.unreachable_ms, want := .No }
  length : after.owed_up_len.val = before.owed_up_len.val + 1
  queue : ringElems after.owed_up.val after.owed_up_start.val after.owed_up_len.val 32 =
    ringElems before.owed_up.val before.owed_up_start.val before.owed_up_len.val 32 ++ [.Unreachable4 row.address]

/-- The ARP failure scan visits rows in order, with one queued notice for each cooled row. -/
inductive ArpFailureScan (now : U64) :
    Nat → ArrayLink → ArrayLink → List U32 → Prop where
  | done (s : ArrayLink) : ArpFailureScan now 8 s s []
  | skip {index : Nat} {s final : ArrayLink} {row : Neighbour} {failed : List U32}
      (entry : s.neighbours.val[index]? = some row)
      (blocked : s.owed_up_len.val = 32 ∨ ¬ ArpFailureDue row now)
      (rest : ArpFailureScan now (index + 1) s final failed) :
      ArpFailureScan now index s final failed
  | expire {index : Nat} {s updated final : ArrayLink} {row : Neighbour} {failed : List U32}
      (step : ArpFailureUpdate now index s updated row)
      (rest : ArpFailureScan now (index + 1) updated final failed) :
      ArpFailureScan now index s final (row.address :: failed)

/-- The native scan has a complete finite trace of skipped and failed rows. -/
theorem fail_due_arp_read (s : ArrayLink) (now : U64)
    (start : s.owed_up_start.val < 32) (length : s.owed_up_len.val ≤ 32) :
    ∃ final failed, fictionet_layer_link.Link.fail_due_arp Mem s now = ok final ∧
      ArpFailureScan now 0 s final failed := by
  classical
  have count (state : ArrayLink) : fictionet_layer_link.Link.neighbours_len Mem state = ok 8#usize := by
    unfold fictionet_layer_link.Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, state.neighbours.property]
  have scan : ∀ (fuel : Nat) (index : Usize) (state : ArrayLink),
      8 - index.val = fuel → index.val ≤ 8 → state.owed_up_start.val < 32 → state.owed_up_len.val ≤ 32 →
      ∃ final failed, fictionet_layer_link.Link.fail_due_arp_loop Mem state now index = ok final ∧
        ArpFailureScan now index.val state final failed := by
    intro fuel
    induction fuel with
    | zero =>
      intro index state remaining upper head size
      have atEnd : ¬ index < 8#usize := by scalar_tac
      have last : index.val = 8 := by omega
      rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_right atEnd]
      exact ⟨state, [], rfl, by rw [last]; exact .done state⟩
    | succ fuel ih =>
      intro index state remaining upper head size
      have inArena : index.val < state.neighbours.val.length := by
        have rows : state.neighbours.val.length = 8 := state.neighbours.property
        omega
      let row := state.neighbours.val[index.val]'inArena
      have entry : state.neighbours.val[index.val]? = some row := List.getElem?_eq_getElem inArena
      by_cases blocked : state.owed_up_len.val = 32 ∨ ¬ ArpFailureDue row now
      · obtain ⟨next, nextValue, native⟩ := fail_due_arp_skip state now index row entry blocked
        obtain ⟨final, failed, run, rest⟩ := ih next state (by omega) (by omega) head size
        rw [native, run]
        exact ⟨final, failed, rfl, .skip entry blocked (by simpa only [nextValue] using rest)⟩
      · have due : ArpFailureDue row now := Classical.not_not.mp (fun notDue => blocked (Or.inr notDue))
        have room : state.owed_up_len.val < 32 := by
          have notFull : state.owed_up_len.val ≠ 32 := fun full => blocked (Or.inl full)
          omega
        obtain ⟨updated, next, fail_due_arp_step_post⟩ :=
          fail_due_arp_step state now index row entry due.1 due.2.1 due.2.2 head room
        have native := fail_due_arp_step_post.run
        have nextValue := fail_due_arp_step_post.next_eq
        have frame := fail_due_arp_step_post.frame
        have rows := fail_due_arp_step_post.rows
        have count := fail_due_arp_step_post.count
        have items := fail_due_arp_step_post.items
        have updatedHead : updated.owed_up_start.val < 32 := by
          have startFrame := congrArg (fun s : ArrayLink => s.owed_up_start) frame
          rw [startFrame]
          exact head
        obtain ⟨final, failed, run, rest⟩ :=
          ih next updated (by omega) (by omega) updatedHead (by omega)
        rw [native, run]
        exact ⟨final, row.address :: failed, rfl,
          .expire ⟨entry, due, room, frame, rows, count, items⟩ (by simpa only [nextValue] using rest)⟩
  exact scan 8 0#usize s rfl (by decide) start length

/-- A live IPv4 resolution needs an upward slot until it completes. -/
def isPendingArp (row : Neighbour) : Bool :=
  match row.kept with
  | .Unresolved => true
  | _ => false

/-- A live IPv6 multicast resolution needs an upward slot until it completes. -/
def isPendingNd (row : nd.Neighbour6) : Bool :=
  (row.address != 0#u128 && decide (¬ row.failed = true)) &&
    match row.entry.reach with
    | .Incomplete => true
    | _ => false

def pendingArpCount (s : ArrayLink) : Nat := s.neighbours.val.countP isPendingArp

def pendingNdCount (s : ArrayLink) : Nat := s.nd.cache.val.countP isPendingNd

/-- Every live resolution owns room for one terminal notice in the shared ring. -/
def ResolutionCapacity (s : ArrayLink) : Prop :=
  s.owed_up_len.val + pendingArpCount s + pendingNdCount s ≤ 32

theorem pending_arp_count_le (s : ArrayLink) : pendingArpCount s ≤ 8 := by
  have h := List.countP_le_length (p := isPendingArp) (l := s.neighbours.val)
  have length : s.neighbours.val.length = 8 := s.neighbours.property
  exact Nat.le_trans h (by rw [length])

theorem pending_nd_count_le (s : ArrayLink) : pendingNdCount s ≤ 8 := by
  have h := List.countP_le_length (p := isPendingNd) (l := s.nd.cache.val)
  have length : s.nd.cache.val.length = 8 := s.nd.cache.property
  exact Nat.le_trans h (by rw [length])

theorem resolution_capacity_of_ordinary_length (s : ArrayLink) (ordinary : s.owed_up_len.val ≤ 16) :
    ResolutionCapacity s := by
  have arp := pending_arp_count_le s
  have nd := pending_nd_count_le s
  unfold ResolutionCapacity
  omega

theorem ResolutionCapacity.room_for_arp {s : ArrayLink} (cap : ResolutionCapacity s)
    {row : Neighbour} (mem : row ∈ s.neighbours.val) (pending : row.kept = .Unresolved) :
    s.owed_up_len.val < 32 := by
  have positive : 0 < pendingArpCount s :=
    List.countP_pos_iff.mpr ⟨row, mem, by simp [isPendingArp, pending]⟩
  unfold ResolutionCapacity at cap
  omega

theorem ResolutionCapacity.room_for_nd {s : ArrayLink} (cap : ResolutionCapacity s)
    {row : nd.Neighbour6} (mem : row ∈ s.nd.cache.val)
    (pending : isPendingNd row = true) :
    s.owed_up_len.val < 32 := by
  have positive : 0 < pendingNdCount s := List.countP_pos_iff.mpr ⟨row, mem, pending⟩
  unfold ResolutionCapacity at cap
  omega

theorem ResolutionCapacity.frame {s after : ArrayLink} (cap : ResolutionCapacity s)
    (arp : after.neighbours = s.neighbours) (nd : after.nd.cache = s.nd.cache)
    (len : after.owed_up_len.val ≤ s.owed_up_len.val) :
    ResolutionCapacity after := by
  unfold ResolutionCapacity pendingArpCount pendingNdCount at *
  rw [arp, nd]
  omega

private theorem countP_set_slot {α : Type} (predicate : α → Bool) (rows : List α) (index : Nat)
    (row replace : α) (read : rows[index]? = some row) :
    (rows.set index replace).countP predicate + (if predicate row then 1 else 0) =
      rows.countP predicate + (if predicate replace then 1 else 0) := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp read
  have parts : rows = rows.take index ++ rows[index] :: rows.drop (index + 1) := by
    conv_lhs => rw [← List.take_append_drop index rows, List.drop_eq_getElem_cons inside]
  have take : (rows.take index).length = index := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]
  have updated : rows.set index replace = rows.take index ++ replace :: rows.drop (index + 1) := by
    conv_lhs =>
      rw [parts, List.set_append, take, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.set_cons_zero]
  conv_lhs => rw [updated]
  conv_rhs => rw [parts]
  simp only [List.countP_append, List.countP_cons, eq]
  omega

theorem ResolutionCapacity.replace_arp {s after : ArrayLink} (cap : ResolutionCapacity s)
    {index : Nat} {row replace : Neighbour} (read : s.neighbours.val[index]? = some row)
    (arp : after.neighbours.val = s.neighbours.val.set index replace)
    (nd : after.nd.cache = s.nd.cache)
    (changeInUse : after.owed_up_len.val + (if isPendingArp replace then 1 else 0) ≤
      s.owed_up_len.val + (if isPendingArp row then 1 else 0)) :
    ResolutionCapacity after := by
  have changeInCount := countP_set_slot isPendingArp s.neighbours.val index row replace read
  unfold ResolutionCapacity pendingArpCount pendingNdCount at *
  rw [arp, nd]
  omega

theorem ResolutionCapacity.replace_nd {s after : ArrayLink} (cap : ResolutionCapacity s)
    {index : Nat} {row replace : nd.Neighbour6} (read : s.nd.cache.val[index]? = some row)
    (arp : after.neighbours = s.neighbours)
    (nd : after.nd.cache.val = s.nd.cache.val.set index replace)
    (changeInUse : after.owed_up_len.val + (if isPendingNd replace then 1 else 0) ≤
      s.owed_up_len.val + (if isPendingNd row then 1 else 0)) :
    ResolutionCapacity after := by
  have changeInCount := countP_set_slot isPendingNd s.nd.cache.val index row replace read
  unfold ResolutionCapacity pendingArpCount pendingNdCount at *
  rw [arp, nd]
  omega

/-- ARP transfers one outstanding resolution's reservation to the queued notice. -/
theorem ArpFailureUpdate.preserves_capacity {s after : ArrayLink} {now : U64}
    {index : Nat} {row : Neighbour} (run : ArpFailureUpdate now index s after row)
    (cap : ResolutionCapacity s) :
    ResolutionCapacity after := by
  have cache : after.nd.cache = s.nd.cache := by conv_lhs => rw [run.fields]
  refine cap.replace_arp run.entry run.neighbours cache ?_
  simp [isPendingArp, run.due.1, run.length]

theorem ArpFailureScan.preserves_capacity {s final : ArrayLink} {now : U64}
    {index : Nat} {failed : List U32} (scan : ArpFailureScan now index s final failed)
    (cap : ResolutionCapacity s) :
    ResolutionCapacity final := by
  induction scan with
  | done => exact cap
  | skip _ _ _ rest => exact rest cap
  | expire step _ rest => exact rest (step.preserves_capacity cap)

private theorem count_resolution_slots {Row : Type} (pending : Row → Bool)
    (scan : Slice Row → Usize → Usize → Result Usize)
    (unroll : ∀ sl tally index,
      scan sl tally index = if index < sl.len then do
        let row ← sl.index_usize index
        let total ← if pending row then tally + 1#usize else ok tally
        let next ← index + 1#usize
        scan sl total next
      else ok tally)
    (sl : Slice Row) (length : sl.val.length = 8) :
    ∀ fuel (index tally : Usize), 8 - index.val = fuel → tally.val ≤ index.val →
      index.val ≤ 8 →
      ∃ result, scan sl tally index = ok result ∧
        result.val = tally.val + (sl.val.drop index.val).countP pending := by
  have slots : sl.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, length]
  intro fuel
  induction fuel with
  | zero =>
    intro index tally remaining counted atMost
    have atEnd : ¬ index < sl.len := by rw [slots]; scalar_tac
    rw [unroll, ite_eq_right atEnd]
    have empty : sl.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨tally, rfl, by rw [empty]; rfl⟩
  | succ fuel ih =>
    intro index tally remaining counted atMost
    have within : index.val < sl.val.length := by omega
    have atRow : index < sl.len := by rw [slots]; scalar_tac
    rw [unroll, ite_eq_left atRow]
    obtain ⟨row, read, value⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec sl index (by simpa [Slice.length] using within))
    rw [read, Std.bind_ok]
    have drop : sl.val.drop index.val = row :: sl.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons within, value]
    obtain ⟨next, advance, nextVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    change next.val = index.val + 1 at nextVal
    cases matchPending : pending row with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, Std.bind_ok, advance, Std.bind_ok]
      obtain ⟨total, run, totalVal⟩ := ih next tally (by omega) (by omega) (by omega)
      refine ⟨total, run, ?_⟩
      simp [drop, matchPending, totalVal, nextVal]
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨incremented, step, incrementedVal⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := tally) (y := 1#usize) (by scalar_tac))
      change incremented.val = tally.val + 1 at incrementedVal
      rw [step, Std.bind_ok, advance, Std.bind_ok]
      obtain ⟨total, run, totalVal⟩ := ih next incremented (by omega) (by omega) (by omega)
      refine ⟨total, run, ?_⟩
      simp only [drop, matchPending, List.countP_cons, ite_true, totalVal, nextVal, incrementedVal]
      omega

private theorem count_arp_resolutions (s : ArrayLink) :
    ∃ count, Link.has_resolution_credit_loop0 s.neighbours.to_slice 0#usize 0#usize = ok count ∧
      count.val = pendingArpCount s := by
  have unroll (sl : Slice Neighbour) (tally index : Usize) :
      Link.has_resolution_credit_loop0 sl tally index = if index < sl.len then do
        let row ← sl.index_usize index
        let total ← if isPendingArp row then tally + 1#usize else ok tally
        let next ← index + 1#usize
        Link.has_resolution_credit_loop0 sl total next
      else ok tally := by
    rw [Link.has_resolution_credit_loop0.eq_1]
    split
    · congr 1
      funext row
      cases kind : row.kept <;> simp [isPendingArp, kind, Std.bind_ok]
    · rfl
  obtain ⟨total, run, val⟩ := count_resolution_slots isPendingArp _ unroll s.neighbours.to_slice
    (by rw [Array.val_to_slice]; exact s.neighbours.property) 8 0#usize 0#usize (by decide)
      (by decide) (by decide)
  exact ⟨total, run, by simpa [pendingArpCount, Array.val_to_slice] using val⟩

private theorem count_nd_resolutions (s : ArrayLink) :
    ∃ count, Link.has_resolution_credit_loop1 s.nd.cache.to_slice 0#usize 0#usize = ok count ∧
      count.val = pendingNdCount s := by
  have unroll (sl : Slice nd.Neighbour6) (tally index : Usize) :
      Link.has_resolution_credit_loop1 sl tally index = if index < sl.len then do
        let row ← sl.index_usize index
        let total ← if isPendingNd row then tally + 1#usize else ok tally
        let next ← index + 1#usize
        Link.has_resolution_credit_loop1 sl total next
      else ok tally := by
    rw [Link.has_resolution_credit_loop1.eq_1]
    split
    · congr 1
      funext row
      cases kind : row.entry.reach <;> simp [isPendingNd, kind, Std.bind_ok]
    · rfl
  obtain ⟨total, run, val⟩ := count_resolution_slots isPendingNd _ unroll s.nd.cache.to_slice
    (by rw [Array.val_to_slice]; exact s.nd.cache.property) 8 0#usize 0#usize (by decide)
      (by decide) (by decide)
  exact ⟨total, run, by simpa [pendingNdCount, Array.val_to_slice] using val⟩

/-- Native admission checks both live resolutions and all unread reports. -/
theorem has_resolution_credit_spec (s : ArrayLink) (ipv6 : Bool)
    (width : s.owed_up_len.val ≤ 32) :
    Link.has_resolution_credit Mem s ipv6 = ok (decide (
      (let reserve := if !ipv6 && pendingNdCount s = 0 then 1 else 0
       pendingArpCount s + pendingNdCount s + reserve < 16 ∧
       s.owed_up_len.val + pendingArpCount s + pendingNdCount s + reserve < 32))) := by
  obtain ⟨arp, arpRun, arpVal⟩ := count_arp_resolutions s
  obtain ⟨nd, ndRun, ndVal⟩ := count_nd_resolutions s
  have arpBound := pending_arp_count_le s
  have ndBound := pending_nd_count_le s
  obtain ⟨sum, sumRun, sumVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := arp) (y := nd) (by scalar_tac))
  let reserveU : Usize := if !ipv6 && nd = 0#usize then 1#usize else 0#usize
  have reserveRun :
      (if (¬ ipv6) && (nd = 0#usize) then ok 1#usize else ok 0#usize) = ok reserveU := by
    cases ipv6 <;> by_cases hnd : nd = 0#usize <;> simp [reserveU, hnd]
  have reserveBound : reserveU.val ≤ 1 := by
    dsimp [reserveU]
    split_ifs <;> decide
  have h0 : (0#usize).val = 0 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h32 : (32#usize).val = 32 := rfl
  have reserveEq : reserveU.val = (if !ipv6 && pendingNdCount s = 0 then 1 else 0) := by
    dsimp [reserveU]
    have hnd0 : nd = 0#usize ↔ pendingNdCount s = 0 := by
      constructor <;> intro h
      · rw [← ndVal, h]; rfl
      · apply UScalar.eq_of_val_eq; rw [ndVal, h, h0]
    cases ipv6 <;> by_cases h : nd = 0#usize <;> simp [h, hnd0.mp];
      simp [mt hnd0.mpr, h]
  obtain ⟨totalPending, totalPendingRun, totalPendingVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := sum) (y := reserveU) (by scalar_tac))
  obtain ⟨used0, used0Run, used0Val⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_up_len) (y := sum) (by scalar_tac))
  obtain ⟨used, usedRun, usedVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := used0) (y := reserveU) (by scalar_tac))
  have liveLimit : (totalPending < 16#usize) ↔
      pendingArpCount s + pendingNdCount s + (if !ipv6 && pendingNdCount s = 0 then 1 else 0) < 16 := by
    change totalPending.val < (16#usize).val ↔ _
    rw [h16]; omega
  have physicalLimit :
      (used < 32#usize) ↔
      s.owed_up_len.val + pendingArpCount s + pendingNdCount s +
        (if !ipv6 && pendingNdCount s = 0 then 1 else 0) < 32 := by
    change used.val < (32#usize).val ↔ _
    rw [h32]; omega
  have cacheSliceLen : (Slice.len s.nd.cache.to_slice).val = 8 := by
    simp [Slice.len, Array.val_to_slice, s.nd.cache.property]
  have nbSliceLen : (Slice.len s.neighbours.to_slice).val = 8 := by
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  obtain ⟨credits, creditsRun, creditsVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := Slice.len s.neighbours.to_slice) (y := Slice.len s.nd.cache.to_slice)
      (by scalar_tac))
  have creditsEq : credits = 16#usize := UScalar.eq_of_val_eq (by rw [h16]; omega)
  unfold Link.has_resolution_credit
  rw [mem_nb_ref, Std.bind_ok, arpRun, Std.bind_ok]
  rw [mem_cache_ref, Std.bind_ok, ndRun, Std.bind_ok]
  rw [sumRun, Std.bind_ok, reserveRun, Std.bind_ok]
  dsimp only
  rw [creditsRun, Std.bind_ok, creditsEq, totalPendingRun, Std.bind_ok]
  by_cases hlt : totalPending < 16#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), used0Run, Std.bind_ok, usedRun, Std.bind_ok,
      up_capacity_spec, Std.bind_ok, ok.injEq, decide_eq_decide]
    exact ⟨fun h => ⟨liveLimit.mp hlt, physicalLimit.mp h⟩, fun ⟨_, h⟩ => physicalLimit.mpr h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), ok.injEq, eq_comm, decide_eq_false_iff_not]
    exact fun ⟨hp1, _⟩ => hlt (liveLimit.mpr hp1)

theorem pending_arp_count_lt_of_available_slot {s : ArrayLink} {row : Neighbour}
    (member : row ∈ s.neighbours.val) (notPending : isPendingArp row = false) :
    pendingArpCount s < 8 := by
  have length : s.neighbours.val.length = 8 := s.neighbours.property
  apply Nat.lt_of_lt_of_le (List.countP_lt_length_iff.mpr ⟨row, member, by simp [notPending]⟩)
  rw [length]

theorem pending_nd_count_lt_of_available_slot {s : ArrayLink} {row : nd.Neighbour6}
    (member : row ∈ s.nd.cache.val) (notPending : isPendingNd row = false) :
    pendingNdCount s < 8 := by
  have length : s.nd.cache.val.length = 8 := s.nd.cache.property
  apply Nat.lt_of_lt_of_le (List.countP_lt_length_iff.mpr ⟨row, member, by simp [notPending]⟩)
  rw [length]

/-- When a default table has a slot for a new resolution, denial of its
reservation implies unread upward work will wake the driver. -/
theorem denied_resolution_has_upward_work {s : ArrayLink} {ipv6 : Bool}
    (width : s.owed_up_len.val ≤ 32)
    (available : if ipv6 then pendingNdCount s < 8 else pendingArpCount s < 8)
    (denied : Link.has_resolution_credit Mem s ipv6 = ok false) :
    0 < s.owed_up_len.val := by
  have arp := pending_arp_count_le s
  have nd := pending_nd_count_le s
  rw [has_resolution_credit_spec s ipv6 width, ok.injEq, decide_eq_false_iff_not] at denied
  by_contra noWork
  apply denied
  cases ipv6
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, decide_eq_true_eq] at available denied
    split_ifs at denied <;> omega
  · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true] at available denied
    omega

/-- Once the native admission guard succeeds, a single new live row can
use its reservation without displacing any previously admitted report. -/
theorem ResolutionCapacity.admitted {s after : ArrayLink} {ipv6 : Bool}
    (width : s.owed_up_len.val ≤ 32)
    (guard : Link.has_resolution_credit Mem s ipv6 = ok true)
    (sameLength : after.owed_up_len = s.owed_up_len)
    (oneNew : pendingArpCount after + pendingNdCount after ≤
      pendingArpCount s + pendingNdCount s + 1) :
    ResolutionCapacity after := by
  rw [has_resolution_credit_spec s ipv6 width, ok.injEq, decide_eq_true_eq] at guard
  unfold ResolutionCapacity
  rw [sameLength]
  have available := guard.2
  omega

/-! ## Conversions between translated interface types and `Link.Calls` -/

/-- `SendRefusal` translated to `StackBoundary.SendRefusal`. -/
def readSendRefusal : fictionet_interface_datagrams.SendRefusal → StackBoundary.SendRefusal
  | .Arguments => .arguments
  | .NoRoute => .noRoute
  | .TooLarge _ => .tooLarge
  | .LocalNetwork => .localNetwork
  | .AddressUnreachable6 => .addressUnreachable6

/-- `Address` to its wire octets. -/
def readAddress : fictionet_core.addresses.Address → _root_.Link.Bytes
  | .V4 a => a.val.map _root_.Link.ofWire
  | .V6 a => a.val.map _root_.Link.ofWire

/-- `LinkCast` to `StackBoundary.LinkCast`. -/
def readCast : fictionet_interface_packets.LinkCast → StackBoundary.LinkCast
  | .Unicast => .unicast
  | .Multicast => .multicast
  | .Broadcast => .broadcast

/-- `LinkFailure` to `StackBoundary.LinkFailure`. -/
def readLinkFailure (f : fictionet_interface_packets.LinkFailure) : StackBoundary.LinkFailure where
  ipv6 := match f.destination with | .V4 _ => false | .V6 _ => true
  source := readAddress f.source
  destination := readAddress f.destination
  tos := f.tos.val
  nextHop := readAddress f.next_hop

/-- `IpInput` to `StackBoundary.IpInput`. -/
def readIpInput :
    fictionet_interface_packets.IpInput (Slice U8) → StackBoundary.IpInput _root_.Link.Bytes
  | .Ipv4 b c => .ipv4 (b.val.map _root_.Link.ofWire) (readCast c)
  | .Ipv6 b m => .ipv6 (b.val.map _root_.Link.ofWire) m
  | .Failure f => .failure (readLinkFailure f)

/-- `AddressReport` to `StackBoundary.AddressReport`. -/
def readAddressReport : fictionet_interface_packets.AddressReport → StackBoundary.AddressReport
  | .Assigned a => .assigned (bytes16 a)
  | .Duplicate a d => .duplicate (bytes16 a) d
  | .Preferred a => .preferred (bytes16 a)
  | .Deprecated a => .deprecated (bytes16 a)
  | .Invalid a => .invalid (bytes16 a)

/-- `LinkParameters` to `StackBoundary.LinkParameters`: the router zero is
none. -/
def readParameters (p : fictionet_interface_packets.LinkParameters) : StackBoundary.LinkParameters :=
  ⟨p.link_mtu.val, p.cur_hop_limit.val, if p.router = 0#u128 then none else some (bytes16 p.router)⟩

/-- A native router address as the RFC state's: zero is none. -/
def routerOf (r : U128) : Option _root_.Link.Nd.Ip6 :=
  if r = 0#u128 then none else some (ip6Of r)

theorem readParameters_eq (p : fictionet_interface_packets.LinkParameters) :
    readParameters p =
      ⟨p.link_mtu.val, p.cur_hop_limit.val, (routerOf p.router).map (·.toList)⟩ := by
  unfold readParameters routerOf
  split <;> simp [ip6Of_toList]

/-- `ToIp` to `Link.Calls.Up`. -/
def readToIp : fictionet_interface_packets.ToIp (Slice U8) → _root_.Link.Calls.Up
  | .Packet i => .ip (readIpInput i)
  | .Address r => .report (readAddressReport r)
  | .Parameters p => .parameters (readParameters p)
  | .Unreachable u => .unreachable (readAddress u.next_hop)

/-- `OwedUp` to `Link.Calls.Up`. -/
def readOwedUp : OwedUp → _root_.Link.Calls.Up
  | .Address r => .report (readAddressReport r)
  | .Parameters p => .parameters (readParameters p)
  | .Unreachable h _ => .unreachable (bytes16 h)
  | .Unreachable4 h => .unreachable (bytes4 h)

/-- The native notice represented by one queued item. -/
def queuedNotice : OwedUp → fictionet_interface_packets.ToIp (Slice U8)
  | .Address report => .Address report
  | .Parameters parameters => .Parameters parameters
  | .Unreachable hop resolution => .Unreachable
      { next_hop := .V6 (core.num.U128.to_be_bytes hop), resolution, packet := EMPTY_PACKET.to_slice }
  | .Unreachable4 hop => .Unreachable
      { next_hop := .V4 (core.num.U32.to_be_bytes hop), resolution := 0#u64, packet := EMPTY_PACKET.to_slice }

theorem read_queuedNotice (item : OwedUp) : readToIp (queuedNotice item) = readOwedUp item := by
  cases item with
  | Address _ | Parameters _ => rfl
  | Unreachable hop _ =>
    simp only [queuedNotice, readToIp, readOwedUp, readAddress, bytes16]
    rw [CodecMeaning.u128_to_be_bytes]
  | Unreachable4 hop =>
    simp only [queuedNotice, readToIp, readOwedUp, readAddress, bytes4]
    rw [CodecMeaning.u32_to_be_bytes]

/-- Before either timer is due, a pull returns the FIFO head and can use
the place freed by that pop to retry the router report. -/
theorem pull_queued_notice_before_due (s : ArrayLink) (now : U64) (item : OwedUp)
    (head : Std.Array.index_usize s.owed_up s.owed_up_start = ok item)
    (nonempty : 0 < s.owed_up_len.val)
    (start : s.owed_up_start.val < 32)
    (ndQuiet : max (min now.val (U64.max - 1)) s.now.val < s.due.val)
    (arpQuiet : max (min now.val (U64.max - 1)) s.now.val < s.arp_due.val) :
    ∃ nextStart nextLength,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Mem s now = (do
          let popped := { s with now := if callNow now > s.now then callNow now else s.now
                                 owed_up_start := nextStart, owed_up_len := nextLength }
          let out ← LinkEffect.retryAfterPop Mem s popped
          ok (.Up (queuedNotice item), out)) ∧
      nextStart.val = (s.owed_up_start.val + 1) % 32 ∧ nextLength.val + 1 = s.owed_up_len.val := by
  let t : U64 := if callNow now > s.now then callNow now else s.now
  have time : t.val = max (min now.val (U64.max - 1)) s.now.val := by
    dsimp only [t]; rw [advance_now_val]; omega
  have ndNotDue : ¬ t ≥ s.due := by
    change ¬ s.due.val ≤ t.val
    rw [time]; omega
  have arpNotDue : ¬ t ≥ s.arp_due := by
    change ¬ s.arp_due.val ≤ t.val
    rw [time]; omega
  have hasHead : s.owed_up_len ≠ 0#usize := by
    intro zero; rw [zero] at nonempty; scalar_tac
  obtain ⟨nextStart, advance, advanceVal⟩ := after_spec s.owed_up_start 32#usize start (by scalar_tac)
  obtain ⟨nextLength, shorten, shortenVal⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
  refine ⟨nextStart, nextLength, ?_, ?_, by scalar_tac⟩
  swap
  · exact advanceVal
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  simp only [hasHead, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold Link.pull_owed
  rw [advance_spec, Std.bind_ok]
  dsimp only
  rw [ite_eq_right ndNotDue, Std.bind_ok]
  dsimp only
  rw [ite_eq_right arpNotDue, Std.bind_ok]
  have empty : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
  have headSlice : Slice.index_usize s.owed_up.to_slice s.owed_up_start = ok item := by
    obtain ⟨item', hslice, hslice_v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed_up.to_slice s.owed_up_start
        (by simpa [Slice.length, Array.val_to_slice, s.owed_up.property] using start))
    obtain ⟨item'', harr, harr_v⟩ := LinkStationSend.ok_of_spec
      (Std.Array.index_usize_spec s.owed_up s.owed_up_start
        (by simpa [s.owed_up.property] using start))
    rw [head, ok.injEq] at harr
    subst harr
    simp only [Array.val_to_slice] at hslice_v
    rw [hslice, hslice_v, ← harr_v]
  cases medium : s.medium <;> cases item <;>
    simp [hasHead, headSlice, up_capacity_spec, advance, shorten, empty, queuedNotice,
      lift, Std.bind_ok, LinkEffect.retryAfterPop, medium]

/-- `Address4Request` to `StackBoundary.Address4Request`. -/
def readAddress4Request : fictionet_interface_packets.Address4Request → StackBoundary.Address4Request
  | .Install a => .install (bytes4 a)
  | .Withdraw a => .withdraw (bytes4 a)

/-- `AddressRequest` to `StackBoundary.AddressRequest`. -/
def readAddressRequest : fictionet_interface_packets.AddressRequest → StackBoundary.AddressRequest
  | .Install a anycast pref val =>
      .install (bytes16 a) anycast (pref.map (·.val)) (val.map (·.val))
  | .Withdraw a => .withdraw (bytes16 a)

/-- `Confirm` to `StackBoundary.Confirm`. -/
def readConfirm (c : fictionet_interface_packets.Confirm) : StackBoundary.Confirm :=
  ⟨bytes16 c.neighbor⟩

/-- `LinkCall` to `Link.Calls.Above`. -/
def readLinkCall : fictionet_interface_packets.LinkCall → _root_.Link.Calls.Above
  | .Address4 r => .address4 (readAddress4Request r)
  | .Address r => .request (readAddressRequest r)
  | .Confirm c => .confirm (readConfirm c)
  | .Report a => .queryReport (bytes16 a)
  | .Parameters => .queryParameters

/-- `LinkAnswer` to `Link.Calls.Up`. -/
def readLinkAnswer : fictionet_interface_packets.LinkAnswer → _root_.Link.Calls.Up
  | .Done => .answerDone
  | .Reported r => .answerReport (some (readAddressReport r))
  | .Unreported => .answerReport none
  | .Parameters p => .answerParameters (readParameters p)

/-- The `Reading` for `Link`. -/
def linkReading :
    Machines.Reading _root_.Link.Calls.Below _root_.Link.Calls.Up _root_.Link.Calls.Above
      _root_.Link.Calls.Down
      (Machines.Calls.Took (fictionet_interface_frames.Wire (Slice U8))
        fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Told (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_packets.LinkAnswer fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Asked (fictionet_interface_packets.Frame U32)
        fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
      (Machines.Calls.Item fictionet_interface_frames.Device fictionet_interface_frames.Device) where
  below _ t := match t with
    | .record w => .frame (w.bytes.val.map _root_.Link.ofWire)
    | .never f => .deviceRefused (readSendRefusal f)
  above _ a := match a with
    | .unit rq body => .send ⟨readAddress rq.next_hop, body.map _root_.Link.ofWire, rq.tos.val⟩
    | .request rq => .sendRequest (readAddress rq.next_hop) rq.bytes.val
    | .refusal _ => .taken
    | .call q => readLinkCall q
  up t u := match t with
    | .record x => u = readToIp x
    | .answer a => u = readLinkAnswer a
    | .never f => u = .sendRefused (readSendRefusal f)
  down d o := match d with
    | .unit _ body => o = .frame (body.map _root_.Link.ofWire)
    | .request _ => o = .deviceRequest
    | .refusal _ => False
  deferred _ := some .later

/-- `LinkLayerState.linkReading` is equal to the shared `core/verification`
reading `_root_.Link.Calls.linkReading`. -/
theorem linkReading_eq_core : linkReading = _root_.Link.Calls.linkReading := by
  unfold linkReading _root_.Link.Calls.linkReading
  congr 1
  · funext _ a
    cases a with
    | unit rq _ => cases rq.next_hop <;> rfl
    | request rq => cases rq.next_hop <;> rfl
    | refusal _ => rfl
    | call q =>
      cases q with
      | Address4 r => cases r <;> rfl
      | Address r => cases r <;> rfl
      | Confirm _ | Report _ | Parameters => rfl
  · funext t u
    cases t with
    | record x =>
      cases x with
      | Packet i =>
        cases i with
        | Ipv4 _ c => cases c <;> rfl
        | Ipv6 _ _ => rfl
        | Failure fl => cases fl.source <;> cases fl.destination <;> cases fl.next_hop <;> rfl
      | Address r => cases r <;> rfl
      | Parameters _ => rfl
      | Unreachable un => cases un.next_hop <;> rfl
    | answer a =>
      cases a with
      | Done | Unreported | Parameters _ => rfl
      | Reported r => cases r <;> rfl
    | never f => cases f <;> rfl

/-- The API of `ArrayLink`: admits every `LinkCall` unconditionally. -/
def linkApi : Machines.Calls.Api ArrayLink fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer where
  call s now q := fictionet_layer_link.Link.call Mem s now q
  admits _ _ := True

/-- The `Link.Calls.Config` for an Ethernet link with MAC `address` and initial
`ReachableTime` `reachable`, holding a failed neighbour `unreachable`
milliseconds. -/
def linkCfg (address : Std.Array U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false)
    (reachable unreachable upwardNotices deviceMtu : Nat) :
    _root_.Link.Calls.Config where
  station :=
    { st := ⟨_root_.Link.Arp.hrdEthernet, address.val.map _root_.Link.ofWire, []⟩
      recog := ⟨macOf address, individual, _root_.Link.Eth.isGroup, fun _ g => g, false⟩
      timeout := KEEP_MS.val
      flushes := ⟨by simp, by simp [KEEP_MS]⟩
      deviceMtu := deviceMtu }
  vars₀ := ⟨deviceMtu, 0, 30000, reachable, 1000⟩
  transmits := 1
  loopback := false
  maxRtrAdvInterval := 600
  minRtrAdvInterval := 198
  timerSlack := 1000
  bareIp := false
  maxAddrs4 := some 4
  maxAddrs6 := some 4
  maxRouters := some 2
  maxOwedUp := some upwardNotices
  maxResolutionOwedUp := some 32
  supportsLifetimes := false
  unreachableMs := unreachable
  answerOnlyKnownNs := true
  allowClaimEviction := true
  deviceMtu := deviceMtu
  configuredMtuBound := true
  enhancedDad := true

/-- `linkCfg` agrees with the shared `linkLayerConfig` when the MAC is
individual and the first `sample_from` on the source's stream returns `rm`. -/
theorem linkCfg_eq_linkLayerConfig (address : Std.Array U8 6#usize)
    (source : fictionet_core.entropy.NdSource)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false)
    (rm unreachable : U64) (upwardNotices : Usize) (routerPlaces : Nat)
    (hrouters : max 2 routerPlaces = 2) (deviceMtu : U32)
    (st' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (hsam : (do let r ← source.into_stream; nd.sample_from r nd.REACHABLE_TIME_MS) = ok (rm, st')) :
    linkCfg address individual rm.val unreachable.val upwardNotices.val deviceMtu.val =
      _root_.Link.Calls.linkLayerConfig address source false nd.sample_from KEEP_MS unreachable
        upwardNotices nd.REACHABLE_TIME_MS routerPlaces deviceMtu := by
  have hmac : _root_.Link.Calls.linkMacOrDefault address = macOf address :=
    _root_.Link.Calls.linkMacOrDefault_eq_of_individual address individual
  have hkeep : max 1 KEEP_MS.val = KEEP_MS.val := by simp [KEEP_MS]
  unfold linkCfg _root_.Link.Calls.linkLayerConfig
  obtain ⟨r, hr⟩ : ∃ r, source.into_stream = ok r := by
    cases h : source.into_stream with
    | ret r => exact ⟨r, rfl⟩
    | _ => simp [h] at hsam
  simp only [hr, Std.bind_ok] at hsam
  simp only [hr, bind_tc_ok, hsam, Result.match, Bool.false_eq_true, ↓reduceIte, hkeep, hrouters]
  congr 1
  congr 1
  have hrec : ∀ (m : _root_.Link.Eth.Mac) (hm : _root_.Link.Eth.isGroup m = false),
      macOf address = m →
      ({ station := macOf address, station_individual := individual, active := _root_.Link.Eth.isGroup,
         active_group := fun _ g => g, promiscuous := false } : _root_.Link.Eth.Recognition) =
      { station := m, station_individual := hm, active := _root_.Link.Eth.isGroup,
        active_group := fun _ g => g, promiscuous := false } := fun _ _ h => by subst h; rfl
  exact hrec _ _ hmac.symm

end LinkLayerState
