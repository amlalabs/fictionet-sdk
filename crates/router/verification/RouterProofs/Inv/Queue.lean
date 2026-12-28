import FictionetRouter.Groups.queue_Queue
import FictionetRouter.Groups.memory_Held

/-! # Structural invariants of `Queue`

A `Queue` partitions its slot indices into the waiting chain, the free chain,
the slot `at_hand`, and at most one slot currently lent to the router's own
`Net`. Disjointness keeps mutations to `at_hand` or freed slots from disturbing
any waiting packet and bounds the waiting count strictly below the slot count. -/

open Aeneas Aeneas.Std fictionet_router

set_option autoImplicit false

namespace RouterProofs.Queue

/-- A linked chain of slot indices starting at `head` and ending once `head`
reaches or passes `slots.length`. -/
inductive Chain {MTU : Usize} (slots : List (memory.Slot MTU)) :
    Usize → List Nat → Prop where
  | nil {head : Usize} (done : slots.length ≤ head.val) : Chain slots head []
  | cons {head : Usize} {rest : List Nat} (lt : head.val < slots.length)
      (tail : Chain slots (slots[head.val]).next rest) :
      Chain slots head (head.val :: rest)

/-- Every index appearing in a chain is in bounds. -/
theorem chain_lt {MTU : Usize} {slots : List (memory.Slot MTU)} {head : Usize} {xs : List Nat}
    (hc : Chain slots head xs) : ∀ i ∈ xs, i < slots.length := by
  induction hc with
  | nil _ =>
    intro i hi
    nomatch hi
  | cons lt _ ih =>
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hmem
    · exact lt
    · exact ih i hmem

/-- Updating a slot outside a chain leaves the chain unchanged. -/
theorem chain_set_of_not_mem {MTU : Usize} {slots : List (memory.Slot MTU)}
    {head : Usize} {xs : List Nat} {k : Nat} {v : memory.Slot MTU}
    (hc : Chain slots head xs) (hk : k ∉ xs) :
    Chain (slots.set k v) head xs := by
  induction hc with
  | nil done =>
    exact .nil (by simpa only [List.length_set] using done)
  | @cons h rest lt tail ih =>
    have hne : k ≠ h.val := fun eq => hk (by simp [eq])
    have hk' : k ∉ rest := fun hmem => hk (List.mem_cons_of_mem _ hmem)
    have hlt' : h.val < (slots.set k v).length := by simpa only [List.length_set] using lt
    refine .cons hlt' ?_
    have hget : (slots.set k v)[h.val]'hlt' = slots[h.val]'lt :=
      List.getElem_set_ne hne hlt'
    rw [hget]
    exact ih hk'

/-- Updating a slot's non-`next` fields leaves every chain unchanged. -/
theorem chain_set_same_next {MTU : Usize} {slots : List (memory.Slot MTU)}
    {head : Usize} {xs : List Nat} {k : Nat} (hk : k < slots.length) {v : memory.Slot MTU}
    (hnext : v.next = (slots[k]).next) (hc : Chain slots head xs) :
    Chain (slots.set k v) head xs := by
  induction hc with
  | nil done =>
    exact .nil (by simpa only [List.length_set] using done)
  | @cons h rest lt tail ih =>
    have hlt' : h.val < (slots.set k v).length := by simpa only [List.length_set] using lt
    refine .cons hlt' ?_
    by_cases heq : k = h.val
    · have hget : (slots.set k v)[h.val]'hlt' = v := by
        cases heq
        exact List.getElem_set_self hlt'
      rw [hget, hnext]
      simpa only [heq] using ih
    · have hget : (slots.set k v)[h.val]'hlt' = slots[h.val]'lt :=
        List.getElem_set_ne heq hlt'
      rw [hget]
      exact ih

/-- The tail pointer `last` matches the final element of `xs`, or is past the
end when `xs` is empty. -/
def LastOf (len : Nat) (last : Usize) (xs : List Nat) : Prop :=
  match xs with
  | [] => len ≤ last.val
  | _ :: _ => last.val < len ∧ xs.getLast? = some last.val

/-- Minimal bounds needed for totality of slot accesses. -/
structure Bounds {Slots : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU)) (q : queue.Queue Slots) : Prop where
  len_ge_two : 2 ≤ (slotsIn q.slots).length
  at_hand_lt : q.at_hand.val < (slotsIn q.slots).length

/-- Full structural invariant of a `Queue` together with its waiting chain, free
chain, and the optional slot currently lent to the router's own `Net`. -/
structure Valid {Slots : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU))
    (q : queue.Queue Slots) (readByNet : Option Usize)
    (waiting free : List Nat) : Prop where
  len_ge_two : 2 ≤ (slotsIn q.slots).length
  at_hand_lt : q.at_hand.val < (slotsIn q.slots).length
  wait_chain : Chain (slotsIn q.slots) q.first waiting
  wait_last : LastOf (slotsIn q.slots).length q.last waiting
  free_chain : Chain (slotsIn q.slots) q.free free
  wait_nodup : waiting.Nodup
  free_nodup : free.Nodup
  disjoint_wf : ∀ i ∈ waiting, i ∉ free
  at_hand_not_wait : q.at_hand.val ∉ waiting
  at_hand_not_free : q.at_hand.val ∉ free
  read_lt : ∀ r, readByNet = some r → r.val < (slotsIn q.slots).length
  read_not_wait : ∀ r, readByNet = some r → r.val ∉ waiting
  read_not_free : ∀ r, readByNet = some r → r.val ∉ free
  read_ne_at_hand : ∀ r, readByNet = some r → r.val ≠ q.at_hand.val

/-- `Valid` implies `Bounds`. -/
theorem Valid.toBounds {Slots : Type} {MTU : Usize}
    {slotsIn : Slots → List (memory.Slot MTU)} {q : queue.Queue Slots} {read : Option Usize}
    {waiting free : List Nat}
    (hv : Valid slotsIn q read waiting free) : Bounds slotsIn q :=
  ⟨hv.len_ge_two, hv.at_hand_lt⟩

/-- A nodup list of natural numbers below `n` has length at most `n`. -/
private theorem nodup_length_le_of_lt : ∀ (n : Nat) (xs : List Nat),
    xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, [], _, _ => Nat.zero_le 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.mem_cons_self ..)) (Nat.not_lt_zero x)
  | n + 1, xs, hnd, hlt => by
    have hnd' : (xs.erase n).Nodup := hnd.erase n
    have hnot : n ∉ xs.erase n := List.Nodup.not_mem_erase hnd
    have hlt' : ∀ x ∈ xs.erase n, x < n := by
      intro x hx
      have hmem : x ∈ xs := List.mem_of_mem_erase hx
      have hne : x ≠ n := fun eq => hnot (eq ▸ hx)
      have hle := hlt x hmem
      omega
    have ih := nodup_length_le_of_lt n (xs.erase n) hnd' hlt'
    by_cases hmem : n ∈ xs
    · have hlen := List.length_erase_of_mem hmem
      omega
    · have her := List.erase_of_not_mem hmem
      rw [her] at ih
      omega

/-- Because `at_hand` is never in the waiting list, strictly fewer packets wait
than there are slots. -/
theorem Valid.waiting_length_lt {Slots : Type} {MTU : Usize}
    {slotsIn : Slots → List (memory.Slot MTU)} {q : queue.Queue Slots} {read : Option Usize}
    {waiting free : List Nat}
    (hv : Valid slotsIn q read waiting free) : waiting.length < (slotsIn q.slots).length := by
  have hnd : (q.at_hand.val :: waiting).Nodup :=
    List.nodup_cons.mpr ⟨hv.at_hand_not_wait, hv.wait_nodup⟩
  have hlt : ∀ x ∈ q.at_hand.val :: waiting, x < (slotsIn q.slots).length := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hv.at_hand_lt
    · exact chain_lt hv.wait_chain x hmem
  have hle := nodup_length_le_of_lt (slotsIn q.slots).length (q.at_hand.val :: waiting) hnd hlt
  simp only [List.length_cons] at hle
  omega

end RouterProofs.Queue
