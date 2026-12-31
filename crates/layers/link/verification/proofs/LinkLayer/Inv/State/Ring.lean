import LinkLayer.Top.Form.Requests
import LinkLayer.Effect.Pull
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.StationSend
import RfcFormLinkReading
import LinkLayer.Effect.Constants
import LinkLayer.Effect.Emptied
import LinkLayer.Effect.OweUp

/-! # Link layer verification: state invariant, readings, and low-level helpers

This file: `ringElems`, `ringElems_zero`, `ringElems_pop`, `ringElems_push`, `queue_up_spec`, `owe_up_spec`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Ring buffer helpers -/

/-- Elements of a ring buffer of capacity `cap`, in FIFO order. -/
def ringElems {α : Type} [Inhabited α] (buf : List α) (start len cap : Nat) : List α :=
  (List.range len).map fun i => buf.getD ((start + i) % cap) default

/-- A place of a ring, `offset` steps past `start`. -/
theorem ring_at_spec (start offset size : Usize) (hs : start.val < size.val) (ho : offset.val < size.val) :
    ∃ r, ring_at start offset size = ok r ∧ r.val = (start.val + offset.val) % size.val := by
  unfold ring_at
  obtain ⟨toEnd, rest, restVal⟩ := Library.sub_ok size start hs.le
  rw [rest, Std.bind_ok]
  by_cases wraps : offset ≥ toEnd
  · obtain ⟨r, run, value⟩ := Library.sub_ok offset toEnd wraps
    have wraps : toEnd.val ≤ offset.val := wraps
    refine ⟨r, by rw [ite_eq_left ‹_›, run], ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have short : offset.val < toEnd.val := Nat.lt_of_not_le wraps
    obtain ⟨r, run, value⟩ := Library.usize_add_ok start offset (by scalar_tac)
    exact ⟨r, by rw [ite_eq_right wraps, run], by rw [value, Nat.mod_eq_of_lt (by omega)]⟩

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

/-- The place after the first notice's. -/
theorem up_next_spec (s : lm.State) (head : s.owed_up_start.val < s.owed_up.val.length) :
    ∃ next, after s.owed_up_start s.owed_up.to_slice.len = ok next ∧
      next.val = (s.owed_up_start.val + 1) % s.owed_up.val.length ∧ next.val < s.owed_up.val.length := by
  obtain ⟨next, run, value⟩ := after_spec s.owed_up_start s.owed_up.to_slice.len (by simpa using head) (by scalar_tac)
  rw [_root_.Link.Calls.LinkMemory.up_slice_len] at value
  exact ⟨next, run, value, value ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt head)⟩

/-- The notices are the first and those from the next place on. -/
theorem up_pop {s : lm.State} {item : OwedUp} {next left : Usize} (head : s.owed_up_start.val < s.owed_up.val.length)
    (one : s.owed_up_len.val = left.val + 1) (value : next.val = (s.owed_up_start.val + 1) % s.owed_up.val.length)
    (first : item = s.owed_up.val[s.owed_up_start.val]) :
    ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length =
      item :: ringElems s.owed_up.val next.val left.val s.owed_up.val.length := by
  rw [one, ringElems_pop _ _ _ _ (Nat.zero_lt_of_lt head), Nat.mod_eq_of_lt head, LinkStationSend.getD_eq _ _ _ head,
    value, first]

/-- What `queue_up_spec` gives about `s'`. -/
structure QueueUpSpecPost (s : lm.State) (item : OwedUp) (limit : Usize) (s' : lm.State) : Prop where
  run : fictionet_layer_link.Link.queue_up lm.mem s item limit = ok (true, s')
  start_eq : s'.owed_up_start = s.owed_up_start
  len_eq : s'.owed_up_len.val = s.owed_up_len.val + 1
  frame : s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  ring : ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val s'.owed_up.val.length =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length ++ [item]

/-- Enqueuing with room appends exactly one item to the native upward queue. -/
theorem queue_up_spec (s : lm.State) (item : OwedUp) (limit : Usize)
    (hs : s.owed_up_start.val < s.owed_up.val.length) (capacity : limit.val ≤ s.owed_up.val.length)
    (hlen : s.owed_up_len.val < limit.val) :
    ∃ s', QueueUpSpecPost s item limit s' := by
  have places := up_slice_len s.owed_up
  obtain ⟨at1, next, hat1v⟩ := ring_at_spec s.owed_up_start s.owed_up_len s.owed_up.to_slice.len (by omega) (by omega)
  rw [places] at hat1v
  have small : (s.owed_up_start.val + s.owed_up_len.val) % s.owed_up.val.length < s.owed_up.val.length :=
    Nat.mod_lt _ (by omega)
  obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.owed_up.to_slice at1 item (by simpa only [up_slice_length, hat1v] using small))
  obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
  let s' : lm.State := { s with owed_up := s.owed_up.back pl1, owed_up_len := len1 }
  refine ⟨s', { run := ?_, start_eq := rfl, len_eq := by scalar_tac, frame := rfl, ring := ?_ }⟩
  · exact (LinkEffect.queue_up_effect lm.mem s item limit true s').mpr (.queued hlen (up_capacity_spec s) next
      (by rw [mem_owed_up_mut]) hpl1 (by simpa using hlen1v))
  have hbv : s'.owed_up.val = s.owed_up.val.set ((s.owed_up_start.val + s.owed_up_len.val) % s.owed_up.val.length) item := by
    change (s.owed_up.back pl1).val = _
    have setValue : (s.owed_up.to_slice.set at1 item).val = s.owed_up.val.set at1.val item := by
      simp [Slice.set, Slice.setAtNat, up_slice_val]
    have hpl1_val : pl1.val = s.owed_up.val.set at1.val item := by
      rw [hpl1v, setValue]
    rw [s.owed_up.back_val pl1 (by rw [hpl1_val, List.length_set]), hpl1_val, hat1v]
  have hlen_eq : s'.owed_up_len.val = s.owed_up_len.val + 1 := by scalar_tac
  rw [hbv, hlen_eq, List.length_set]
  exact ringElems_push s.owed_up.val s.owed_up_start.val s.owed_up_len.val _ item rfl hs (by omega)

/-- What `owe_up_spec` gives about `s'`. -/
structure OweUpSpecPost (s : lm.State) (item : OwedUp) (s' : lm.State) : Prop where
  run : fictionet_layer_link.Link.owe_up lm.mem s item = ok (true, s')
  start_eq : s'.owed_up_start = s.owed_up_start
  len_eq : s'.owed_up_len.val = s.owed_up_len.val + 1
  frame : s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  ring : ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val s'.owed_up.val.length =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length ++ [item]

/-- Ordinary notices use the configured admission threshold and the shared FIFO. -/
theorem owe_up_spec (s : lm.State) (item : OwedUp)
    (hs : s.owed_up_start.val < s.owed_up.val.length)
    (hcap : s.upward_notices.val ≤ s.owed_up.val.length)
    (hlen : s.owed_up_len.val < s.upward_notices.val) :
    ∃ s', OweUpSpecPost s item s' := by
  obtain ⟨s', post⟩ := queue_up_spec s item s.upward_notices hs hcap hlen
  exact ⟨s', { run := (LinkEffect.owe_up_run lm.mem).mpr post.run, start_eq := post.start_eq,
               len_eq := post.len_eq, frame := post.frame, ring := post.ring }⟩

/-- One ARP failure updates its slot and appends its notice in the same step. -/
structure ArpFailureUpdate (now : U64) (index : Nat) (before after : lm.State) (row : Neighbour) : Prop where
  entry : before.neighbours.val[index]? = some row
  due : ArpFailureDue row now
  room : before.owed_up_len.val < before.owed_up.val.length
  fields : after = { before with
    neighbours := after.neighbours, owed_up := after.owed_up, owed_up_len := after.owed_up_len }
  neighbours : after.neighbours.val = before.neighbours.val.set index
    (LinkEffect.failedRow row (core.num.U64.saturating_add now before.unreachable_ms))
  length : after.owed_up_len.val = before.owed_up_len.val + 1
  places : after.owed_up.val.length = before.owed_up.val.length
  queue : ringElems after.owed_up.val after.owed_up_start.val after.owed_up_len.val after.owed_up.val.length =
    ringElems before.owed_up.val before.owed_up_start.val before.owed_up_len.val before.owed_up.val.length ++ [.Unreachable4 row.address]

/-- The ARP failure scan visits rows in order, with one queued notice for each cooled row. -/
inductive ArpFailureScan (now : U64) :
    Nat → lm.State → lm.State → List U32 → Prop where
  | done (s : lm.State) : ArpFailureScan now s.neighbours.val.length s s []
  | skip {index : Nat} {s final : lm.State} {row : Neighbour} {failed : List U32}
      (entry : s.neighbours.val[index]? = some row)
      (blocked : s.owed_up_len.val = s.owed_up.val.length ∨ ¬ ArpFailureDue row now)
      (rest : ArpFailureScan now (index + 1) s final failed) :
      ArpFailureScan now index s final failed
  | expire {index : Nat} {s updated final : lm.State} {row : Neighbour} {failed : List U32}
      (step : ArpFailureUpdate now index s updated row)
      (rest : ArpFailureScan now (index + 1) updated final failed) :
      ArpFailureScan now index s final (row.address :: failed)

/-- The scan keeps the places of the ring. -/
theorem ArpFailureScan.places {now : U64} {i : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) : final.owed_up.val.length = s.owed_up.val.length := by
  induction scan with
  | done s => rfl
  | skip _ _ _ ih => exact ih
  | expire step _ ih => exact ih.trans step.places

/-- The scan appends one `Unreachable4` notice per failed address to the upper ring. -/
theorem ArpFailureScan.ring_eq {now : U64} {i : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    ringElems final.owed_up.val final.owed_up_start.val final.owed_up_len.val final.owed_up.val.length =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length ++
        failed.map OwedUp.Unreachable4 := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih => rw [ih, step.queue, List.append_assoc]; rfl

/-- The scan grows `owed_up_len` by the number of failed addresses. -/
theorem ArpFailureScan.len_eq {now : U64} {i : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    final.owed_up_len.val = s.owed_up_len.val + failed.length := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih => rw [ih, step.length]; simp; omega

/-- A scan that failed no row leaves the state unchanged. -/
theorem ArpFailureScan.nil_eq {now : U64} {i : Nat} {s final : lm.State}
    (scan : ArpFailureScan now i s final []) : final = s := by
  generalize h : ([] : List U32) = fs at scan
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih h
  | expire _ _ _ => cases h

/-- A live IPv4 resolution needs an upward slot until it completes. -/
def isPendingArp (row : Neighbour) : Bool :=
  LinkEffect.isPending row.kept

/-- A live IPv6 multicast resolution needs an upward slot until it completes. -/
def isPendingNd (row : nd.Neighbour6) : Bool :=
  (row.address != 0#u128 && decide (¬ row.failed = true)) &&
    match row.entry.reach with
    | .Incomplete => true
    | _ => false

def pendingArpCount (s : lm.State) : Nat := s.neighbours.val.countP isPendingArp

def pendingNdCount (s : lm.State) : Nat := s.nd.cache.val.countP isPendingNd

/-- Every live resolution owns room for one terminal notice in the shared ring. -/
def ResolutionCapacity (s : lm.State) : Prop :=
  s.owed_up_len.val + pendingArpCount s + pendingNdCount s ≤ s.owed_up.val.length

theorem pending_arp_count_le (s : lm.State) : pendingArpCount s ≤ s.neighbours.val.length :=
  List.countP_le_length

theorem pending_nd_count_le (s : lm.State) : pendingNdCount s ≤ s.nd.cache.val.length :=
  List.countP_le_length

theorem resolution_capacity_of_ordinary_length (s : lm.State) (room : EnoughPlaces s)
    (ordinary : s.owed_up_len.val ≤ s.upward_notices.val) : ResolutionCapacity s := by
  have arp := pending_arp_count_le s
  have nd := pending_nd_count_le s
  unfold ResolutionCapacity
  have most := room.lookups
  omega

theorem ResolutionCapacity.room_for_arp {s : lm.State} (cap : ResolutionCapacity s)
    {row : Neighbour} (mem : row ∈ s.neighbours.val) (pending : LinkEffect.isPending row.kept) :
    s.owed_up_len.val < s.owed_up.val.length := by
  have positive : 0 < pendingArpCount s :=
    List.countP_pos_iff.mpr ⟨row, mem, by simp [isPendingArp, pending]⟩
  unfold ResolutionCapacity at cap
  omega

theorem ResolutionCapacity.room_for_nd {s : lm.State} (cap : ResolutionCapacity s)
    {row : nd.Neighbour6} (mem : row ∈ s.nd.cache.val)
    (pending : isPendingNd row = true) :
    s.owed_up_len.val < s.owed_up.val.length := by
  have positive : 0 < pendingNdCount s := List.countP_pos_iff.mpr ⟨row, mem, pending⟩
  unfold ResolutionCapacity at cap
  omega

theorem ResolutionCapacity.frame {s after : lm.State} (cap : ResolutionCapacity s)
    (arp : after.neighbours = s.neighbours) (nd : after.nd.cache = s.nd.cache)
    (len : after.owed_up_len.val ≤ s.owed_up_len.val)
    (places : after.owed_up.val.length = s.owed_up.val.length := by rfl) : ResolutionCapacity after := by
  unfold ResolutionCapacity pendingArpCount pendingNdCount at *
  rw [arp, nd, places]
  omega

/-- A row replaced changes a count by what the two rows count. -/
theorem countP_set_slot {α : Type} (predicate : α → Bool) (rows : List α) (index : Nat)
    (row replace : α) (read : rows[index]? = some row) :
    (rows.set index replace).countP predicate + (if predicate row then 1 else 0) =
      rows.countP predicate + (if predicate replace then 1 else 0) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact Library.countP_set_eq rows predicate index inside replace

theorem ResolutionCapacity.replace_arp {s after : lm.State} (cap : ResolutionCapacity s)
    {index : Nat} {row replace : Neighbour} (read : s.neighbours.val[index]? = some row)
    (arp : after.neighbours.val = s.neighbours.val.set index replace)
    (nd : after.nd.cache = s.nd.cache)
    (changeInUse : after.owed_up_len.val + (if isPendingArp replace then 1 else 0) ≤
      s.owed_up_len.val + (if isPendingArp row then 1 else 0))
    (places : after.owed_up.val.length = s.owed_up.val.length := by rfl) :
    ResolutionCapacity after := by
  have changeInCount := countP_set_slot isPendingArp s.neighbours.val index row replace read
  unfold ResolutionCapacity pendingArpCount pendingNdCount at *
  rw [arp, nd, places]
  omega

theorem ResolutionCapacity.replace_nd {s after : lm.State} (cap : ResolutionCapacity s)
    {index : Nat} {row replace : nd.Neighbour6} (read : s.nd.cache.val[index]? = some row)
    (arp : after.neighbours = s.neighbours)
    (nd : after.nd.cache.val = s.nd.cache.val.set index replace)
    (changeInUse : after.owed_up_len.val + (if isPendingNd replace then 1 else 0) ≤
      s.owed_up_len.val + (if isPendingNd row then 1 else 0))
    (places : after.owed_up.val.length = s.owed_up.val.length := by rfl) :
    ResolutionCapacity after := by
  have changeInCount := countP_set_slot isPendingNd s.nd.cache.val index row replace read
  unfold ResolutionCapacity pendingArpCount pendingNdCount at *
  rw [arp, nd, places]
  omega

/-- ARP transfers one outstanding resolution's reservation to the queued notice. -/
theorem ArpFailureUpdate.preserves_capacity {s after : lm.State} {now : U64}
    {index : Nat} {row : Neighbour} (run : ArpFailureUpdate now index s after row)
    (cap : ResolutionCapacity s) :
    ResolutionCapacity after := by
  have cache : after.nd.cache = s.nd.cache := by conv_lhs => rw [run.fields]
  refine cap.replace_arp run.entry run.neighbours cache ?_ run.places
  simp [isPendingArp, run.due.1, run.length]

theorem ArpFailureScan.preserves_capacity {s final : lm.State} {now : U64}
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
    (sl : Slice Row) :
    ∀ fuel (index tally : Usize), sl.val.length - index.val = fuel → tally.val ≤ index.val →
      index.val ≤ sl.val.length →
      ∃ result, scan sl tally index = ok result ∧
        result.val = tally.val + (sl.val.drop index.val).countP pending := by
  have slots : sl.len.val = sl.val.length := Slice.len_val sl
  have most := sl.property
  intro fuel
  induction fuel with
  | zero =>
    intro index tally remaining counted atMost
    have atEnd : ¬ index < sl.len := by scalar_tac
    rw [unroll, ite_eq_right atEnd]
    have empty : sl.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨tally, rfl, by rw [empty]; rfl⟩
  | succ fuel ih =>
    intro index tally remaining counted atMost
    have within : index.val < sl.val.length := by omega
    have atRow : index < sl.len := by scalar_tac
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

private theorem count_arp_resolutions (s : lm.State) :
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
      cases kind : row.kept <;> simp [isPendingArp, LinkEffect.pending_eq, kind, Std.bind_ok]
    · rfl
  obtain ⟨total, run, val⟩ := count_resolution_slots isPendingArp _ unroll s.neighbours.to_slice _ 0#usize 0#usize rfl
    (Nat.le_refl _) (Nat.zero_le _)
  exact ⟨total, run, by simpa [pendingArpCount, nb_slice_val] using val⟩

private theorem count_nd_resolutions (s : lm.State) :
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
  obtain ⟨total, run, val⟩ := count_resolution_slots isPendingNd _ unroll s.nd.cache.to_slice _ 0#usize 0#usize rfl
    (Nat.le_refl _) (Nat.zero_le _)
  exact ⟨total, run, by simpa [pendingNdCount, cache_slice_val] using val⟩

/-- A lookup needs room for the notice of its end, beside those of the lookups under way and the unread ones. -/
theorem has_resolution_credit_spec (s : lm.State) (ipv6 : Bool)
    (width : s.owed_up_len.val ≤ s.owed_up.val.length) (room : EnoughPlaces s) :
    Link.has_resolution_credit lm.mem s ipv6 = ok (decide (
      s.owed_up_len.val + pendingArpCount s + pendingNdCount s + (if !ipv6 && pendingNdCount s = 0 then 1 else 0) <
        s.owed_up.val.length)) := by
  obtain ⟨arp, arpRun, arpVal⟩ := count_arp_resolutions s
  obtain ⟨nd, ndRun, ndVal⟩ := count_nd_resolutions s
  have arpBound := pending_arp_count_le s
  have ndBound := pending_nd_count_le s
  have most := room.lookups
  have some6 := room.neighbour6
  obtain ⟨sum, sumRun, sumVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := arp) (y := nd) (by scalar_tac))
  let reserveU : Usize := if !ipv6 && nd = 0#usize then 1#usize else 0#usize
  have reserveRun :
      (if (¬ ipv6) && (nd = 0#usize) then ok 1#usize else ok 0#usize) = ok reserveU := by
    cases ipv6 <;> by_cases hnd : nd = 0#usize <;> simp [reserveU, hnd]
  have h0 : (0#usize).val = 0 := rfl
  have places := up_slice_len s.owed_up
  have widest := _root_.Link.Calls.LinkMemory.up_length_le s.owed_up
  have reserveEq : reserveU.val = (if !ipv6 && pendingNdCount s = 0 then 1 else 0) := by
    dsimp [reserveU]
    have hnd0 : nd = 0#usize ↔ pendingNdCount s = 0 := by
      constructor <;> intro h
      · rw [← ndVal, h]; rfl
      · apply UScalar.eq_of_val_eq; rw [ndVal, h, h0]
    cases ipv6 <;> by_cases h : nd = 0#usize <;> simp [h, hnd0.mp];
      simp [mt hnd0.mpr, h]
  have fits : sum.val + reserveU.val ≤ Usize.max := by
    rw [sumVal, arpVal, ndVal, reserveEq]
    split_ifs with none_
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at none_
      have := none_.2
      omega
    · omega
  obtain ⟨wanted, wantedRun, wantedVal⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := sum) (y := reserveU) fits)
  obtain ⟨left, leftRun, leftVal⟩ := Library.sub_ok s.owed_up.to_slice.len s.owed_up_len (by rw [places]; exact width)
  have physicalLimit : wanted < left ↔
      s.owed_up_len.val + pendingArpCount s + pendingNdCount s +
        (if !ipv6 && pendingNdCount s = 0 then 1 else 0) < s.owed_up.val.length := by
    change wanted.val < left.val ↔ _
    rw [places] at leftVal
    omega
  unfold Link.has_resolution_credit
  rw [mem_nb_ref, Std.bind_ok, arpRun, Std.bind_ok]
  rw [mem_cache_ref, Std.bind_ok, ndRun, Std.bind_ok]
  rw [sumRun, Std.bind_ok, reserveRun, Std.bind_ok]
  rw [wantedRun, Std.bind_ok, up_capacity_spec, Std.bind_ok, leftRun, Std.bind_ok, ok.injEq, decide_eq_decide]
  exact physicalLimit

/-- A lookup is refused only while Link owes IP a notice, where some row looks no address up or the ring has a place
for a notice of another kind. -/
theorem denied_resolution_has_upward_work {s : lm.State} {ipv6 : Bool} (width : s.owed_up_len.val ≤ s.owed_up.val.length)
    (room : EnoughPlaces s)
    (spare : (∃ row ∈ s.neighbours.val, isPendingArp row = false) ∨ 0 < s.upward_notices.val)
    (denied : Link.has_resolution_credit lm.mem s ipv6 = ok false) : 0 < s.owed_up_len.val := by
  have arp : pendingArpCount s < s.neighbours.val.length ∨ 0 < s.upward_notices.val := by
    refine spare.imp_left fun ⟨row, member, settled⟩ => lt_of_le_of_ne (pending_arp_count_le s) fun all => ?_
    exact Bool.false_ne_true (settled.symm.trans (List.countP_eq_length.mp all row member))
  have most4 := pending_arp_count_le s
  have most6 := pending_nd_count_le s
  rw [has_resolution_credit_spec s ipv6 width room, ok.injEq, decide_eq_false_iff_not] at denied
  have most := room.lookups
  have some6 := room.neighbour6
  split_ifs at denied with none_
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at none_
    have := none_.2
    omega
  · omega

/-- Once the native admission guard succeeds, a single new live row can
use its reservation without displacing any previously admitted report. -/
theorem ResolutionCapacity.admitted {s after : lm.State} {ipv6 : Bool}
    (width : s.owed_up_len.val ≤ s.owed_up.val.length) (room : EnoughPlaces s)
    (guard : Link.has_resolution_credit lm.mem s ipv6 = ok true)
    (sameLength : after.owed_up_len = s.owed_up_len)
    (oneNew : pendingArpCount after + pendingNdCount after ≤
      pendingArpCount s + pendingNdCount s + 1)
    (places : after.owed_up.val.length = s.owed_up.val.length := by rfl) : ResolutionCapacity after := by
  rw [has_resolution_credit_spec s ipv6 width room, ok.injEq, decide_eq_true_eq] at guard
  unfold ResolutionCapacity
  rw [sameLength, places]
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
  | .Unreachable u => .unreachable (readAddress u.next_hop) (match u.reason with | .NoAnswer => true | _ => false)

/-- `OwedUp` to `Link.Calls.Up`. -/
def readOwedUp : OwedUp → _root_.Link.Calls.Up
  | .Address r => .report (readAddressReport r)
  | .Parameters p => .parameters (readParameters p)
  | .Unreachable h => .unreachable (bytes16 h) true
  | .NoSource h => .unreachable (bytes16 h) false
  | .GivenUp h => .unreachable (bytes16 h) false
  | .Unreachable4 h => .unreachable (bytes4 h) true

theorem read_queuedNotice (item : OwedUp) : readToIp (queuedNotice item) = readOwedUp item := by
  cases item with
  | Address _ | Parameters _ => rfl
  | Unreachable hop | NoSource hop | GivenUp hop =>
    simp only [queuedNotice, readToIp, readOwedUp, readAddress, bytes16]
    rw [CodecMeaning.u128_to_be_bytes]
  | Unreachable4 hop =>
    simp only [queuedNotice, readToIp, readOwedUp, readAddress, bytes4]
    rw [CodecMeaning.u32_to_be_bytes]

/-- Before either timer is due, a pull returns the FIFO head and can use
the place freed by that pop to retry the router report. -/
theorem pull_queued_notice_before_due (s : lm.State) (now : U64) (item : OwedUp)
    (head : Slice.index_usize s.owed_up.to_slice s.owed_up_start = ok item)
    (nonempty : 0 < s.owed_up_len.val)
    (start : s.owed_up_start.val < s.owed_up.val.length)
    (ndQuiet : max (min now.val (U64.max - 1)) s.now.val < s.due.val)
    (arpQuiet : max (min now.val (U64.max - 1)) s.now.val < s.arp_due.val) :
    ∃ nextStart nextLength,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        lm.mem s now = (do
          let popped := { s with now := if callNow now > s.now then callNow now else s.now
                                 owed_up_start := nextStart, owed_up_len := nextLength }
          let out ← LinkEffect.retryAfterPop lm.mem s popped
          ok (.Up (queuedNotice item), out)) ∧
      nextStart.val = (s.owed_up_start.val + 1) % s.owed_up.val.length ∧ nextLength.val + 1 = s.owed_up_len.val := by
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
  obtain ⟨nextStart, advance, advanceVal⟩ := after_spec s.owed_up_start s.owed_up.to_slice.len
    (by rwa [up_slice_len]) (by scalar_tac)
  obtain ⟨nextLength, shorten, shortenVal⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
  refine ⟨nextStart, nextLength, ?_, ?_, by scalar_tac⟩
  swap
  · rwa [up_slice_len] at advanceVal
  have busy : ¬ LinkEffect.Quiet s now := by simp [LinkEffect.Quiet, hasHead]
  have passes : LinkEffect.Swept lm.mem s now { s with now := t } { s with now := t } :=
    ⟨ite_eq_right ndNotDue, ite_eq_right arpNotDue⟩
  rw [LinkEffect.pull_busy lm.mem busy, LinkEffect.pull_owed_first lm.mem passes (mem_owed_up_ref _) head
    (up_capacity_spec _) advance (len := nextLength) (by scalar_tac)]
  rfl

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

/-- The API of `lm.State`: admits every `LinkCall` unconditionally. -/
def linkApi : Machines.Calls.Api lm.State fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer where
  call s now q := fictionet_layer_link.Link.call lm.mem s now q
  admits _ _ := True

/-- The `Link.Calls.Config` for an Ethernet link with MAC `address` and initial
`ReachableTime` `reachable`, holding a failed neighbour `unreachable`
milliseconds. -/
def linkCfg (address : Std.Array U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false)
    (reachable unreachable upwardNotices noticePlaces deviceMtu : Nat) :
    _root_.Link.Calls.Config where
  station :=
    { st := ⟨_root_.Link.Arp.hrdEthernet, address.val.map _root_.Link.ofWire, []⟩
      recog := ⟨macOf address, individual, _root_.Link.Eth.isGroup, fun _ g => g, false⟩
      timeout := KEEP_MS.val
      flushes := ⟨by simp, by simp [LinkEffect.keep_ms_eq]⟩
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
  maxResolutionOwedUp := some noticePlaces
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
    (rm unreachable : U64) (upwardNotices : Usize) (routerPlaces noticePlaces : Nat)
    (hrouters : max 2 routerPlaces = 2) (deviceMtu : U32)
    (st' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (hsam : (do let r ← source.into_stream; nd.sample_from r nd.REACHABLE_TIME_MS) = ok (rm, st')) :
    linkCfg address individual rm.val unreachable.val upwardNotices.val noticePlaces deviceMtu.val =
      _root_.Link.Calls.linkLayerConfig address source false nd.sample_from KEEP_MS unreachable
        upwardNotices nd.REACHABLE_TIME_MS routerPlaces noticePlaces deviceMtu := by
  have hmac : _root_.Link.Calls.linkMacOrDefault address = macOf address :=
    _root_.Link.Calls.linkMacOrDefault_eq_of_individual address individual
  have hkeep : max 1 KEEP_MS.val = KEEP_MS.val := by simp [LinkEffect.keep_ms_eq]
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
