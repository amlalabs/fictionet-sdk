import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalHead
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinary

/-! # A UDP socket's queue is in the order of acceptance

`InQueueOrder accepted`: the accepted datagrams that wait in a socket's queue have the places 0, 1, 2 and so on, in the
order they were accepted. A new one goes last (`InQueueOrder.born`), and when the first one leaves, the others move up
(`InQueueOrder.head_left`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The place where the datagram waits in the queue of `slot`. -/
def PublicUdpOrdinalEntry.place (slot : Usize) (entry : PublicUdpOrdinalEntry) : Option Nat :=
  entry.queued.bind fun q => if q.slot = slot then some q.fifo else none

def InQueueOrder (accepted : List PublicUdpOrdinalEntry) : Prop :=
  ∀ slot, accepted.filterMap (·.place slot) = List.range (accepted.filterMap (·.place slot)).length

variable {accepted next a b : List PublicUdpOrdinalEntry} {entry : PublicUdpOrdinalEntry} {id : Nat} {slot : Usize}

theorem PublicUdpOrdinalEntry.place_source {e : PublicSourceEntry} (is : entry.sourceEntry = some e) :
    entry.place e.slot = some e.pos := by
  obtain ⟨_, _, _ | _ | _, _⟩ := entry <;> cases is
  exact ite_eq_left rfl

theorem PublicUdpOrdinalEntry.place_ordinary {packet : Udp.Host.PendingSend} (is : entry.ordinaryAt slot = some packet) :
    ∃ k, entry.place slot = some k := by
  obtain ⟨_, _, _ | _ | ⟨i, k, _⟩, _⟩ := entry <;> try cases is
  change (if i = slot then _ else none) = _ at is
  split at is
  · next here => exact ⟨k, ite_eq_left here⟩
  · cases is

/-- As many wait as the row has tracked entries and ordinary packets. -/
theorem places_length (accepted : List PublicUdpOrdinalEntry) (slot : Usize) :
    (accepted.filterMap (·.place slot)).length =
      ((accepted.filterMap (·.sourceEntry)).filter fun e => e.slot = slot).length +
        (pendingAtRow slot (accepted.filterMap (·.ordinaryEntry))).length := by
  induction accepted with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨_, _, _ | e | ⟨i, _, _⟩, _⟩ := entry
    · exact ih
    · by_cases here : e.slot = slot <;>
        simp_all [List.filterMap_cons, PublicUdpOrdinalEntry.place, PublicUdpOrdinalEntry.sourceEntry,
          PublicUdpOrdinalEntry.ordinaryEntry, PublicUdpOrdinalPosition.slot, PublicUdpOrdinalPosition.sourceEntry, PublicUdpOrdinalPosition.ordinaryEntry,
          Nat.add_right_comm]
    · by_cases here : i = slot <;>
        simp_all [List.filterMap_cons, PublicUdpOrdinalEntry.place, PublicUdpOrdinalEntry.sourceEntry,
          PublicUdpOrdinalEntry.ordinaryEntry, PublicUdpOrdinalPosition.slot, PublicUdpOrdinalPosition.sourceEntry, PublicUdpOrdinalPosition.ordinaryEntry,
          pendingAtRow, Nat.add_assoc]

private theorem split_at (at_ : accepted[id]? = some entry) : ∃ a b, accepted = a ++ entry :: b ∧ a.length = id := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  exact ⟨accepted.take id, accepted.drop (id + 1), by rw [← List.drop_eq_getElem_cons, List.take_append_drop],
    List.length_take_of_le inside.le⟩

/-- The left end of a source's row after its first entry left. -/
private theorem left_source (accepted : PublicUdpSend) (pos : Nat) (e : PublicSourceEntry)
    (owed : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) (slot t : Usize) :
    ((⟨accepted, pos, some (.source e), owed⟩ : PublicUdpOrdinalEntry).sourceHeadLeft slot).place t =
      if e.slot = t then if e.slot = slot then if e.pos = 0 then none else some (e.pos - 1) else some e.pos else none := by
  change (Option.map PublicUdpOrdinalPosition.source (if e.settled.slot = slot ∧ e.settled.pos = 0 then none
    else some (e.settled.onRow slot fun o => o.at_ (o.pos - 1)))).bind _ = _
  have moved (o : PublicSourceEntry) (k : Nat) : (o.at_ k).slot = o.slot ∧ (o.at_ k).pos = k := by cases o <;> exact ⟨rfl, rfl⟩
  rw [e.settled_slot, e.settled_pos]
  unfold PublicSourceEntry.onRow
  rw [e.settled_slot]
  by_cases here : e.slot = slot <;> by_cases first : e.pos = 0 <;>
    simp [here, first, PublicUdpOrdinalPosition.slot, PublicUdpOrdinalPosition.fifo, moved, e.settled_slot, e.settled_pos]

private theorem headLeft_other {t : Usize} (ne : t ≠ slot) (entry : PublicUdpOrdinalEntry) :
    (entry.sourceHeadLeft slot).place t = entry.place t := by
  obtain ⟨_, _, _ | e | ⟨i, _, _⟩, _⟩ := entry
  · rfl
  · rw [left_source]
    by_cases here : e.slot = t
    · rw [ite_eq_left here, ite_eq_right (here ▸ ne)]; exact (ite_eq_left here).symm
    · rw [ite_eq_right here]; exact (ite_eq_right here).symm
  · change (if i = t then _ else none) = if i = t then _ else none
    by_cases here : i = t
    · subst here; rw [ite_eq_left rfl, ite_eq_left rfl]; exact congrArg some (ite_eq_right ne)
    · rw [ite_eq_right here, ite_eq_right here]

private theorem headLeft_behind (behind : entry.place slot ≠ some 0) :
    (entry.sourceHeadLeft slot).place slot = (entry.place slot).map (· - 1) := by
  obtain ⟨_, _, _ | e | ⟨i, _, _⟩, _⟩ := entry
  · rfl
  · rw [left_source]
    change _ = Option.map _ (if e.slot = slot then some e.pos else none)
    change (if e.slot = slot then some e.pos else none) ≠ _ at behind
    by_cases here : e.slot = slot
    · rw [ite_eq_left here] at behind
      simp [here, show e.pos ≠ 0 from fun zero => behind (congrArg some zero)]
    · simp [here]
  · change (if i = slot then some (if i = slot then _ else _) else none) = Option.map _ (if i = slot then some _ else none)
    by_cases here : i = slot <;> simp [here, PublicUdpOrdinalPosition.fifo]

namespace InQueueOrder

variable (order : InQueueOrder accepted)

include order

/-- Every datagram keeps its place. -/
theorem of_same (length : next.length = accepted.length)
    (same_ : ∀ (id : Nat) old new, accepted[id]? = some old → next[id]? = some new → ∀ slot, new.place slot = old.place slot) :
    InQueueOrder next := by
  intro slot
  have maps : next.map (·.place slot) = accepted.map (·.place slot) :=
    List.ext_getElem (by simp [length]) fun id inside inside' => by
      simp only [List.getElem_map]
      exact same_ id _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _) slot
  have places := congrArg (List.filterMap _root_.id) maps
  simp only [List.filterMap_map, Function.id_comp] at places
  rw [places]
  exact order slot

/-- The first one that waits is at place 0. -/
theorem first {k : Nat} (split : accepted = a ++ entry :: b) (none_ : a.filterMap (·.place slot) = [])
    (at_ : entry.place slot = some k) : k = 0 := by
  have := order slot
  rw [split, List.filterMap_append, none_, List.nil_append, List.filterMap_cons_some at_, List.length_cons,
    List.range_succ_eq_map] at this
  exact (List.cons.inj this).1

/-- Before the one at place 0 none waits. -/
theorem before (split : accepted = a ++ entry :: b) (first : entry.place slot = some 0) :
    a.filterMap (·.place slot) = [] := by
  have places := order slot
  have once : (accepted.filterMap (·.place slot)).Nodup := places ▸ List.nodup_range
  rw [split, List.filterMap_append, List.filterMap_cons_some first] at places once
  cases front : a.filterMap (·.place slot) with
  | nil => rfl
  | cons x _ =>
    rw [front, List.cons_append, List.length_cons, List.range_succ_eq_map] at places
    rw [front, (List.cons.inj places).1] at once
    simp at once

/-- The one at place 0 is the oldest that waits. -/
theorem oldest (at_ : accepted[id]? = some entry) (first : entry.place slot = some 0) :
    ∃ a b, accepted = a ++ entry :: b ∧ a.filterMap (·.place slot) = [] :=
  have ⟨a, b, split, _⟩ := split_at at_
  ⟨a, b, split, order.before split first⟩

/-- An ordinary packet that is the first of its row, with no tracked entry in front, is at place 0. -/
theorem first_ordinary {history : PublicSourceHistory} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment accepted history tagged) (front : publicSourceAt history.entries slot 0 = false)
    {packet : Udp.Host.PendingSend} (at_ : accepted[id]? = some entry) (picked : entry.ordinaryAt slot = some packet)
    (prior : ∀ (j : Nat) earlier, j < id → accepted[j]? = some earlier → earlier.ordinaryAt slot = none) :
    entry.place slot = some 0 := by
  obtain ⟨a, b, split, rfl⟩ := split_at at_
  obtain ⟨k, place⟩ := PublicUdpOrdinalEntry.place_ordinary picked
  suffices none_ : a.filterMap (·.place slot) = [] by rw [place, order.first split none_ place]
  cases waits : a.filterMap (·.place slot) with
  | nil => rfl
  | cons x _ =>
    have zero := order slot
    rw [split, List.filterMap_append, waits, List.cons_append, List.length_cons, List.range_succ_eq_map] at zero
    obtain ⟨o, here, at0⟩ := List.mem_filterMap.mp (waits ▸ List.mem_cons_self : x ∈ a.filterMap (·.place slot))
    rw [(List.cons.inj zero).1] at at0
    obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem here
    have read : accepted[j]? = some a[j] := by
      rw [split, List.getElem?_append_left inside, List.getElem?_eq_getElem inside]
    have none_ := prior j _ inside read
    generalize a[j] = o at at0 read none_
    obtain ⟨_, _, _ | e | ⟨i, _, _⟩, _⟩ := o
    · cases at0
    · change (if e.slot = slot then some e.pos else none) = _ at at0
      split at at0
      · next row =>
        rw [publicSourceAt_iff.mpr ⟨e, aligned.sources ▸ List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? read, rfl⟩, row,
          Option.some.inj at0⟩] at front
        cases front
      · cases at0
    · change (if i = slot then some _ else none) = _ at none_
      change (if i = slot then some _ else none) = _ at at0
      split at none_
      · cases none_
      · next no => rw [ite_eq_right no] at at0; cases at0

/-- **A new one goes last.** -/
theorem born (s : PublicUdpSend) {pos : Nat} {queue : PublicUdpOrdinalPosition} (fifo : queue.fifo = pos)
    (last : pos = (accepted.filterMap (·.place queue.slot)).length) :
    InQueueOrder (accepted ++ [publicUdpOrdinalBirth s pos queue]) := by
  intro slot
  have place : (publicUdpOrdinalBirth s pos queue).place slot = if queue.slot = slot then some queue.fifo else none := rfl
  rw [List.filterMap_append, order slot]
  by_cases here : queue.slot = slot
  · subst here
    simp [place, fifo, ← last, List.range_succ]
  · simp [place, here]

/-- **The first one of `slot` leaves,** and those behind it move up. -/
theorem head_left {new : PublicUdpOrdinalEntry} (at_ : accepted[id]? = some entry) (first : entry.place slot = some 0)
    (gone : next[id]? = some new) (cleared : new.queued = none)
    (others : ∀ j, j ≠ id → next[j]? = accepted[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft slot)) :
    InQueueOrder next := by
  obtain ⟨a, b, split, rfl⟩ := split_at at_
  have parts : next = a.map (·.sourceHeadLeft slot) ++ new :: b.map (·.sourceHeadLeft slot) := by
    refine List.ext_getElem? fun j => ?_
    by_cases here : j = a.length
    · subst here; rw [gone, List.getElem?_append_right (by simp)]; simp
    · rw [others j here, split]
      rcases Nat.lt_or_gt_of_ne here with lt | gt
      · rw [List.getElem?_append_left lt, List.getElem?_append_left (by simpa using lt), List.getElem?_map]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt gt
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
        simp [show a.length + d + 1 - a.length = d + 1 by omega]
  have none_ (t : Usize) : new.place t = none := by unfold PublicUdpOrdinalEntry.place; rw [cleared]; rfl
  intro t
  have places := order t
  rw [parts, List.filterMap_append, List.filterMap_cons_none (none_ t), List.filterMap_map, List.filterMap_map]
  by_cases here : t = slot
  · subst here
    have before := order.before split first
    rw [split, List.filterMap_append, before, List.nil_append, List.filterMap_cons_some first, List.length_cons,
      List.range_succ_eq_map] at places
    have behind := (List.cons.inj places).2
    have left : a.filterMap ((·.place t) ∘ (·.sourceHeadLeft t)) = [] :=
      List.filterMap_eq_nil_iff.mpr fun e there => by
        have no := List.filterMap_eq_nil_iff.mp before e there
        rw [Function.comp_apply, headLeft_behind (by rw [no]; nofun), no]; rfl
    have right : b.filterMap ((·.place t) ∘ (·.sourceHeadLeft t)) = (b.filterMap (·.place t)).map (· - 1) := by
      rw [List.map_filterMap]
      refine List.filterMap_congr fun e there => headLeft_behind fun zero => ?_
      have := List.mem_filterMap.mpr ⟨e, there, zero⟩
      rw [behind] at this
      simp at this
    rw [left, right, List.nil_append, List.length_map]
    conv_lhs => rw [behind, List.map_map]
    exact List.map_id _
  · have other : entry.place t = none := by
      unfold PublicUdpOrdinalEntry.place at first ⊢
      cases at0 : entry.queued with
      | none => rfl
      | some q =>
        rw [at0, Option.bind_some] at first
        split at first
        · next row => exact ite_eq_right fun no => here (no.symm.trans row)
        · cases first
    have same_ : ((·.place t) ∘ (·.sourceHeadLeft slot) : PublicUdpOrdinalEntry → Option Nat) = (·.place t) :=
      funext fun e => headLeft_other here e
    rw [split, List.filterMap_append, List.filterMap_cons_none other] at places
    rw [same_]
    exact places

end InQueueOrder

end StackGlue.Poll
