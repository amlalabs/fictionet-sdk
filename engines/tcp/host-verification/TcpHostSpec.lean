import TcpEngineSpec

/-! # The TCP host on the shared endpoint layer

The TCP host keeps its listeners as UDP keeps its bindings: rows of the
shared endpoint table, none overlapping another (same port, and a wildcard
or the same address), none filtering remotes. A segment's listener is found
as UDP finds a binding: the endpoint bound to the destination address, then
the wildcard on the port (`lookup`).

`lookup_eq_listenerFor`: on such listeners this is exactly
`TcpSpec.Host.listenerFor`, the first listener RFC 9293 section 3.9.1.1
lets take the segment. Two listeners that could both take it would overlap,
so at most one can, and the order of the search does not matter.
-/

namespace TcpHostSpec

open TcpSpec

/-- The shared layer's overlap (`core/src/endpoints.rs`, `Binding::overlaps`):
the same port, and a wildcard or the same address. -/
def overlap (a b : Binding) : Bool :=
  a.port == b.port && (a.address.isNone || b.address.isNone || a.address == b.address)

/-- The listeners the host keeps: no two overlap, and none filters remotes
(the host's passive OPEN names no remote). -/
def ListenersOk (ls : List Listener) : Prop :=
  ls.Pairwise (fun a b => overlap a.binding b.binding = false) ∧
    ∀ l ∈ ls, l.binding.remote = none

/-- The shared layer's demultiplexing (`Endpoints::lookup`): the endpoint
bound to `address` and `port`, then the wildcard on `port`. -/
def lookup (ls : List Listener) (address : Address) (port : UInt16) : Option Listener :=
  match ls.find? (fun l => l.binding.port == port && l.binding.address == some address) with
  | some l => some l
  | none => ls.find? (fun l => l.binding.port == port && l.binding.address == none)

/-- What `Host.listenerFor` asks of a listener with no remote filter. -/
def takes (address : Address) (port : UInt16) (l : Listener) : Bool :=
  l.binding.port == port && l.binding.address.all (fun a => a == address)

theorem takes_iff (address : Address) (port : UInt16) (l : Listener) :
    takes address port l = true ↔
      l.binding.port = port ∧ (l.binding.address = some address ∨ l.binding.address = none) := by
  unfold takes
  cases h : l.binding.address <;> simp [h, eq_comm]

/-- Two listeners that both take a segment overlap. -/
theorem overlap_of_takes {address : Address} {port : UInt16} {a b : Listener}
    (ha : takes address port a = true) (hb : takes address port b = true) :
    overlap a.binding b.binding = true := by
  rw [takes_iff] at ha hb
  unfold overlap
  obtain ⟨pa, aa⟩ := ha
  obtain ⟨pb, ab⟩ := hb
  rcases aa with aa | aa <;> rcases ab with ab | ab <;> simp [pa, pb, aa, ab]

/-- In a list where no two elements both satisfy `p`, the first one that
satisfies `p` is the only one. -/
theorem find?_unique {α : Type} (p : α → Bool) (l : List α)
    (one : l.Pairwise (fun a b => ¬ (p a = true ∧ p b = true))) (x : α) (hx : x ∈ l)
    (px : p x = true) : l.find? p = some x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.pairwise_cons] at one
    by_cases py : p y = true
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp [py]
      · exact absurd ⟨py, px⟩ (one.1 x hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd px py
      · simp [py, ih one.2 hx]

/-- RFC 9293 sections 3.9.1.1 and 3.10.7: on the listeners the host keeps,
the shared layer's search finds exactly the listener `Host.listenerFor`
finds. -/
theorem lookup_eq_listenerFor (h : Host) (i : Incoming) (ok : ListenersOk h.listeners) :
    lookup h.listeners i.destination i.pair.localSocket.port = h.listenerFor i := by
  have hfor : h.listenerFor i = h.listeners.find? (takes i.destination i.pair.localSocket.port) := by
    unfold Host.listenerFor
    congr 1
    funext l
    have hr := ok.2 l
    unfold takes
    by_cases m : l ∈ h.listeners
    · simp [hr m]
    · cases hl : l.binding.remote <;> simp
  rw [hfor]
  have one : h.listeners.Pairwise (fun a b =>
      ¬ (takes i.destination i.pair.localSocket.port a = true ∧
        takes i.destination i.pair.localSocket.port b = true)) :=
    ok.1.imp (fun hab ⟨ta, tb⟩ => by rw [overlap_of_takes ta tb] at hab; cases hab)
  unfold lookup
  cases e : h.listeners.find? (fun l => l.binding.port == i.pair.localSocket.port &&
      l.binding.address == some i.destination) with
  | some x =>
    obtain ⟨hpx, hmx⟩ := List.find?_some e, List.mem_of_find?_eq_some e
    have tx : takes i.destination i.pair.localSocket.port x = true := by
      rw [takes_iff]; simp at hpx; exact ⟨hpx.1, Or.inl hpx.2⟩
    exact (find?_unique _ _ one x hmx tx).symm
  | none =>
    cases w : h.listeners.find? (fun l => l.binding.port == i.pair.localSocket.port &&
        l.binding.address == none) with
    | some x =>
      have hpx := List.find?_some w
      have hmx := List.mem_of_find?_eq_some w
      have tx : takes i.destination i.pair.localSocket.port x = true := by
        rw [takes_iff]; simp at hpx; exact ⟨hpx.1, Or.inr hpx.2⟩
      exact (find?_unique _ _ one x hmx tx).symm
    | none =>
      symm
      rw [List.find?_eq_none]
      intro x hx tx
      rw [takes_iff] at tx
      rcases tx.2 with a | a
      · have := List.find?_eq_none.mp e x hx
        simp [tx.1, a] at this
      · have := List.find?_eq_none.mp w x hx
        simp [tx.1, a] at this

#print axioms lookup_eq_listenerFor

end TcpHostSpec
