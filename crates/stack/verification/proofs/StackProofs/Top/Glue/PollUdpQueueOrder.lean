import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalHead
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinary

/-! # A UDP socket's queue is in the order of acceptance

`InQueueOrder accepted`: the accepted datagrams that wait in a socket's queue have the places 0, 1, 2 and so on, in the
order they were accepted. A new one goes last (`InQueueOrder.born`), and when one leaves, those behind it move up
(`InQueueOrder.left`). -/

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

private theorem closeUp_here (entry : PublicUdpOrdinalEntry) (k : Nat) :
    (entry.closeUp slot k).place slot = (entry.place slot).map (indexLeft k) := by
  obtain ⟨_, _, _ | e | ⟨i, _, _⟩, _⟩ := entry
  · rfl
  · by_cases here : e.slot = slot <;>
      simp [PublicUdpOrdinalEntry.closeUp, PublicUdpOrdinalEntry.place, PublicUdpOrdinalPosition.closeUp,
        PublicUdpOrdinalPosition.slot, PublicUdpOrdinalPosition.fifo, PublicSourceEntry.onRow, here]
  · by_cases here : i = slot <;>
      simp [PublicUdpOrdinalEntry.closeUp, PublicUdpOrdinalEntry.place, PublicUdpOrdinalPosition.closeUp,
        PublicUdpOrdinalPosition.slot, PublicUdpOrdinalPosition.fifo, here]

private theorem closeUp_other {t : Usize} (ne : t ≠ slot) (entry : PublicUdpOrdinalEntry) (k : Nat) :
    (entry.closeUp slot k).place t = entry.place t := by
  obtain ⟨_, _, _ | e | ⟨i, _, _⟩, _⟩ := entry
  · rfl
  · by_cases here : e.slot = slot <;>
      simp [PublicUdpOrdinalEntry.closeUp, PublicUdpOrdinalEntry.place, PublicUdpOrdinalPosition.closeUp,
        PublicUdpOrdinalPosition.slot, PublicUdpOrdinalPosition.fifo, PublicSourceEntry.onRow, here, Ne.symm ne]
  · by_cases here : i = slot <;>
      simp [PublicUdpOrdinalEntry.closeUp, PublicUdpOrdinalEntry.place, PublicUdpOrdinalPosition.closeUp,
        PublicUdpOrdinalPosition.slot, PublicUdpOrdinalPosition.fifo, here, Ne.symm ne]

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

/-- Before the one at place `k` wait those at the places below it. -/
theorem before {k : Nat} (split : accepted = a ++ entry :: b) (at_ : entry.place slot = some k) :
    a.filterMap (·.place slot) = List.range k := by
  have places := order slot
  rw [split, List.filterMap_append, List.filterMap_cons_some at_] at places
  generalize a.filterMap (·.place slot) = front at places ⊢
  obtain rfl : k = front.length := by simpa using congrArg (·[front.length]?) places
  simpa using congrArg (List.take front.length) places

/-- The one at place 0 is the oldest that waits. -/
theorem oldest (at_ : accepted[id]? = some entry) (first : entry.place slot = some 0) :
    ∃ a b, accepted = a ++ entry :: b ∧ a.filterMap (·.place slot) = [] :=
  have ⟨a, b, split, _⟩ := publicUdpLedger_split_at at_
  ⟨a, b, split, order.before split first⟩

/-- No two wait at one place. -/
theorem same_place {x y : PublicUdpOrdinalEntry} {k : Nat} (hx : x ∈ accepted) (hy : y ∈ accepted)
    (atx : x.place slot = some k) (aty : y.place slot = some k) : x = y := by
  have never {a b : List PublicUdpOrdinalEntry} {x y : PublicUdpOrdinalEntry} (split : accepted = a ++ x :: b)
      (atx : x.place slot = some k) (inside : y ∈ a) (aty : y.place slot = some k) : False := by
    have := List.mem_filterMap.mpr ⟨y, inside, aty⟩
    rw [order.before split atx] at this
    simp at this
  obtain ⟨a, b, split⟩ := List.append_of_mem hx
  rcases List.mem_append.mp (split ▸ hy) with front | back
  · exact (never split atx front aty).elim
  · rcases List.mem_cons.mp back with rfl | back
    · rfl
    · obtain ⟨c, d, rfl⟩ := List.append_of_mem back
      exact (never (a := a ++ x :: c) (b := d) (split.trans (by simp)) aty (by simp) atx).elim

/-- The place of an ordinary packet: its index in the queue. -/
theorem ordinary_place {history : PublicSourceHistory} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment accepted history tagged) (split : accepted = a ++ entry :: b)
    {packet : Udp.Host.PendingSend} (picked : entry.ordinaryAt slot = some packet) {k : Nat}
    (ordinary : publicSourceAt history.entries slot k = false)
    (count : (pendingAtRow slot (a.filterMap (·.ordinaryEntry))).length = publicOrdinaryBefore history.entries slot k) :
    entry.place slot = some k := by
  obtain ⟨p, place⟩ := PublicUdpOrdinalEntry.place_ordinary picked
  -- What waits at a place is one of the history's entries or an ordinary packet, not both.
  have tells {x : PublicUdpOrdinalEntry} {j : Nat} (here : x ∈ accepted) (at_ : x.place slot = some j) :
      (!publicSourceAt history.entries slot j) = (x.ordinaryAt slot).isSome := by
    cases one : publicSourceAt history.entries slot j with
    | true =>
      obtain ⟨e, he, rfl, rfl⟩ := publicSourceAt_iff.mp one
      obtain ⟨y, hy, is_⟩ := List.mem_filterMap.mp (aligned.sources ▸ he)
      obtain rfl := order.same_place here hy at_ (PublicUdpOrdinalEntry.place_source is_)
      obtain ⟨_, _, _ | _ | _, _⟩ := x <;> cases is_; rfl
    | false =>
      obtain ⟨_, _, _ | e | ⟨i, _, _⟩, _⟩ := x
      · cases at_
      · change (if e.slot = slot then some e.pos else none) = _ at at_
        split at at_ <;> cases at_
        rename_i row
        rw [publicSourceAt_iff.mpr ⟨e, aligned.sources ▸ List.mem_filterMap.mpr ⟨_, here, rfl⟩, row, rfl⟩] at one
        cases one
      · change (if i = slot then some _ else none) = _ at at_
        split at at_ <;> cases at_
        rename_i row
        simp [PublicUdpOrdinalEntry.ordinaryAt, PublicUdpOrdinalEntry.ordinaryEntry,
          PublicUdpOrdinalPosition.ordinaryEntry, row]
  have at_p : publicSourceAt history.entries slot p = false := by
    simpa [picked] using tells (split ▸ List.mem_append_right _ List.mem_cons_self) place
  rw [place, publicOrdinaryBefore_inj at_p ordinary (Eq.trans ?_ count)]
  rw [publicOrdinaryBefore, ← order.before split place, List.filter_filterMap, pendingAtRow, List.filterMap_filterMap,
    List.length_filterMap_eq_countP, List.length_filterMap_eq_countP]
  refine List.countP_congr fun x hx => ?_
  change ((x.place slot).filter _).isSome = true ↔ (x.ordinaryAt slot).isSome = true
  cases at_ : x.place slot with
  | some j => rw [← tells (split ▸ List.mem_append_left _ hx) at_]; simp
  | none =>
    cases some_ : x.ordinaryAt slot with
    | none => simp
    | some _ => rw [(PublicUdpOrdinalEntry.place_ordinary some_).choose_spec] at at_; cases at_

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

/-- **One leaves its place in the queue of `slot`,** and those behind it move up. -/
theorem left {k : Nat} (at_ : accepted[id]? = some entry) (place : entry.place slot = some k) :
    InQueueOrder (publicUdpLedgerLeft accepted slot k id entry) := by
  obtain ⟨a, b, rfl, rfl⟩ := publicUdpLedger_split_at at_
  rw [publicUdpLedgerLeft_split]
  intro t
  rw [List.filterMap_append, List.filterMap_cons_none rfl, List.filterMap_map, List.filterMap_map,
    ← List.filterMap_append]
  have places := order t
  by_cases here : t = slot
  · subst here
    rw [show ((·.place t) ∘ (·.closeUp t k) : PublicUdpOrdinalEntry → _) = fun e => (e.place t).map (indexLeft k) from
      funext fun e => closeUp_here e k, ← List.map_filterMap, List.filterMap_append, order.before rfl place]
    rw [List.filterMap_append, List.filterMap_cons_some place, order.before rfl place] at places
    generalize b.filterMap (·.place t) = back at places ⊢
    -- Behind place `k` wait those at the places from `k + 1` on.
    have behind : back = (List.range back.length).map (k + 1 + ·) := by
      rw [List.length_append, List.length_cons, List.length_range, List.range_add, List.range_succ_eq_map, List.map_cons,
        List.map_map] at places
      exact (List.cons.inj (List.append_cancel_left places)).2.trans
        (List.map_congr_left fun j _ => by simp only [Function.comp_apply]; omega)
    rw [behind, List.length_map, List.length_append, List.length_map, List.length_range, List.length_range,
      List.range_add, List.map_append, List.map_map]
    congr 1
    · exact (List.map_congr_left fun j hj => ite_eq_right (Nat.not_lt.mpr (List.mem_range.mp hj).le)).trans (List.map_id _)
    · exact List.map_congr_left fun j _ => by simp only [Function.comp_apply, indexLeft]; split <;> omega
  · rw [show ((·.place t) ∘ (·.closeUp slot k) : PublicUdpOrdinalEntry → _) = (·.place t) from
      funext fun e => closeUp_other here e k]
    rwa [List.filterMap_append, List.filterMap_cons_none, ← List.filterMap_append] at places
    unfold PublicUdpOrdinalEntry.place at place ⊢
    cases queued : entry.queued with
    | none => rfl
    | some q =>
      rw [queued, Option.bind_some] at place
      split at place
      · next row => exact ite_eq_right fun no => here (no.symm.trans row)
      · cases place

end InQueueOrder

end StackGlue.Poll
