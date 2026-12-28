import UdpLayer.Lemmas.QueueRebase

/-! # A datagram that waits to be sent -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

/-- A datagram that waits to be sent: everything its entry says but where the
octets lie, and the octets. -/
structure Waiting where
  /-- The source. -/
  «local» : fictionet_core.addresses.Address
  /-- The destination. -/
  remote : fictionet_core.addresses.Address
  /-- The destination port. -/
  port : U16
  /-- How many octets the entry says. -/
  len : Usize
  /-- What it is sent with. -/
  entry : Entry
  /-- The neighbour lookup it waits for. -/
  wait_v6 : WaitV6
  /-- The octets. -/
  data : List U8

/-- The datagram an entry stands for in the octets `pay`. -/
def waitingOf (pay : List U8) (m : Meta) : Waiting :=
  { «local» := m.local, remote := m.remote, port := m.port, len := m.len, entry := m.entry, wait_v6 := m.wait_v6,
    data := octetsOf pay m }

/-- An entry whose octets lie elsewhere stands for the same datagram. -/
theorem waitingOf_placedAt {pay pay' : List U8} {o : Nat} {m : Meta}
    (keeps : octetsOf pay' (placedAt o m) = octetsOf pay m) :
    waitingOf pay' (placedAt o m) = waitingOf pay m := by
  show Waiting.mk _ _ _ _ _ _ _ = Waiting.mk _ _ _ _ _ _ _
  rw [keeps]
  rfl

/-! ## Reading the datagrams that waited -/

variable {pay pay' : List U8} {es old : List Meta}

/-- Entries whose octets are the same stand for the same datagrams. -/
theorem waiting_same (same_ : ∀ e ∈ es, octetsOf pay' e = octetsOf pay e) :
    es.map (waitingOf pay') = es.map (waitingOf pay) :=
  List.map_congr_left fun e he => by unfold waitingOf; rw [same_ e he]

theorem older_length (older : old.map (waitingOf pay') = es.map (waitingOf pay)) : old.length = es.length := by
  simpa using congrArg List.length older

/-- The datagram at a place in the queue is at that place still. -/
theorem older_get (older : old.map (waitingOf pay') = es.map (waitingOf pay)) {k : Nat} {m : Meta}
    (here : es[k]? = some m) : ∃ m', old[k]? = some m' ∧ waitingOf pay' m' = waitingOf pay m := by
  have same_ := congrArg (·[k]?) older
  simp only [List.getElem?_map, here, Option.map_some] at same_
  exact Option.map_eq_some_iff.mp same_

/-- Each entry stands for a datagram that waited. -/
theorem older_mem (older : old.map (waitingOf pay') = es.map (waitingOf pay)) {m' : Meta} (here : m' ∈ old) :
    ∃ m ∈ es, waitingOf pay' m' = waitingOf pay m := by
  have : waitingOf pay' m' ∈ es.map (waitingOf pay) := older ▸ List.mem_map_of_mem here
  obtain ⟨m, there, same_⟩ := List.mem_map.mp this
  exact ⟨m, there, same_.symm⟩

/-- What the datagrams stand for, they stand for still. -/
theorem older_forall₂ {α : Type*} {R R' : Meta → α → Prop} {xs : List α}
    (step : ∀ {m m' x}, waitingOf pay' m' = waitingOf pay m → R m x → R' m' x)
    (older : old.map (waitingOf pay') = es.map (waitingOf pay)) (related : List.Forall₂ R es xs) :
    List.Forall₂ R' old xs := by
  induction related generalizing old with
  | nil => rw [List.map_eq_nil_iff.mp older]; exact .nil
  | cons head _ rest =>
    obtain ⟨_, _, rfl, same_, older⟩ := List.map_eq_cons_iff.mp older
    exact .cons (step same_ head) (rest older)

/-- Datagrams picked by their places in the queue are the same ones. -/
theorem older_picked (older : old.map (waitingOf pay') = es.map (waitingOf pay)) (k : Nat) (pick : Nat → Bool) :
    (((old.zipIdx k).filter fun e => pick e.2).map Prod.fst).map (waitingOf pay') =
      (((es.zipIdx k).filter fun e => pick e.2).map Prod.fst).map (waitingOf pay) := by
  have all (l : List Meta) (f : Meta → Waiting) : (((l.zipIdx k).filter fun e => pick e.2).map Prod.fst).map f =
      (((l.map f).zipIdx k).filter fun e => pick e.2).map Prod.fst := by
    rw [List.zipIdx_map, List.filter_map, List.map_map, List.map_map]
    rfl
  rw [all, all, older]

end UdpLayerTop
