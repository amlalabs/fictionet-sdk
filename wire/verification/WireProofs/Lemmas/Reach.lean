module

public import NetworkRuns
public import WireProofs.Lemmas.Basic

@[expose] public section

/-! # What every reachable model state keeps

Spec-only facts, importing no translation. The theorems about the translated
network assume their model state is one a run reaches (`Reach`), and use
what such a state keeps. The spec's `NetworkRuns` proves most of it (`Good`:
rows in the order taken, room respected); this file names those facts for a
reachable state and adds what the network's proofs need beyond them: `taken`
stays below `Limit`, every row's due time stays near the clock (`timely`),
and the states inside one step (after the clock moves, after each packet)
are reachable too, by a step that stops there.
-/

namespace NetReach

open NetworkSpec

/-- A state some run of the model reaches from the initial state. -/
def Reach (c : Config) (s : State) : Prop := ∃ history, Run c (initial c) history s

/-! ## Taking packets one at a time -/

/-- `take` with notes already made is `take` with none, and those notes in
front of its own: the same state and the same refused packets. -/
theorem take_drops (s : State) (source : Port) (packets : List Bytes) (drops : List DropNote) :
    take s source packets drops =
      ((take s source packets []).1, drops ++ (take s source packets []).2.1,
        (take s source packets []).2.2) := by
  induction packets generalizing s drops with
  | nil => simp [NetworkSpec.take_nil]
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [NetworkSpec.take_cons source b bs drops room, NetworkSpec.take_cons source b bs [] room,
        ih _ (drops ++ (NetworkSpec.arrive s source b).2.toList),
        ih _ ([] ++ (NetworkSpec.arrive s source b).2.toList)]
      simp
    · rw [NetworkSpec.take_full source (b :: bs) drops room,
        NetworkSpec.take_full source (b :: bs) [] room]
      simp

/-- `take` one packet at a time. With room in the counter the first packet
arrives and the rest are taken from the state it leaves, its note first.
With a full counter nothing changes and every packet is refused, in order. -/
theorem take_cons (s : State) (source : Port) (b : Bytes) (bs : List Bytes) :
    take s source (b :: bs) [] =
      if s.taken + 1 < Limit then
        ((take (NetworkSpec.arrive s source b).1 source bs []).1,
          (NetworkSpec.arrive s source b).2.toList ++
            (take (NetworkSpec.arrive s source b).1 source bs []).2.1,
          (take (NetworkSpec.arrive s source b).1 source bs []).2.2)
      else (s, [], b :: bs) := by
  by_cases room : s.taken + 1 < Limit
  · simp only [room, ↓reduceIte]
    rw [NetworkSpec.take_cons source b bs [] room, take_drops]
    rfl
  · simp only [room, ↓reduceIte]
    rw [NetworkSpec.take_full source (b :: bs) [] room]

/-! ## What `NetworkRuns` leaves out of a row -/

/-- Named link-delay witness for a held row. -/
structure LinkWitness (c : Config) (p : Packet) (h : Held) (near far : Link) : Prop where
  source_link : c.links[p.source]? = some near
  target_link : c.links[h.target]? = some far
  due_eq : h.due = p.accepted + near.delay + far.delay

/-- The source and target links that gave a held row its due time. -/
structure LinkPair (c : Config) (p : Packet) (h : Held) : Prop where
  has_links : ∃ near far, LinkWitness c p h near far

/-- The links a kept packet crosses exist, and their delays give its due
time. -/
theorem fate_linked {s : State} {p : Packet} {h : Held} (hf : fate s p = .keep h) :
    LinkPair s.config p h := by
  unfold fate at hf
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · split at hf
      · rename_i fromLink toLink hfrom hto
        split at hf
        · cases hf
        · cases hf
          exact { has_links := ⟨fromLink, toLink,
            { source_link := hfrom, target_link := hto, due_eq := rfl }⟩ }
      · cases hf

/-- A held row was taken no later than `s.now` over two configured links whose
delays determine its due time. -/
structure RowLinked (s : State) (h : Held) : Prop where
  accepted_le : h.packet.accepted ≤ s.now
  links : LinkPair s.config h.packet h

theorem RowLinked.of_same {s s' : State} {h : Held} (r : RowLinked s h)
    (hc : s'.config = s.config) (hn : s.now ≤ s'.now) : RowLinked s' h :=
  { accepted_le := Nat.le_trans r.accepted_le hn
    links := hc ▸ r.links }

/-! ## The invariant `NetworkRuns` does not have -/

/-- What every reachable state keeps beyond `NetworkSpec.Good`: the counter
has not reached its limit, and each row was taken no later than now, over two
links that exist and give its due time. -/
structure Keeps (s : State) : Prop where
  room : s.taken < Limit
  linked : ∀ h ∈ s.held, RowLinked s h

theorem keeps_initial (c : Config) : Keeps (initial c) :=
  { room := by simp [initial, Limit]
    linked := by simp [initial] }

theorem keeps_advance {s : State} (k : Keeps s) (now : Time) :
    Keeps (NetworkSpec.advance s now) :=
  { room := k.room
    linked := fun h m => (k.linked h m).of_same rfl (Nat.le_max_left _ _) }

theorem keeps_arrive {s : State} (k : Keeps s) (source : Port) (bytes : Bytes)
    (room : s.taken + 1 < Limit) : Keeps (NetworkSpec.arrive s source bytes).1 := by
  rcases arrive_cases s source bytes with ⟨reason, e⟩ | ⟨h, hf, e⟩
  · rw [e]
    exact { room := room, linked := fun x m => (k.linked x m).of_same rfl (Nat.le_refl _) }
  · rw [e]
    obtain ⟨hp, _⟩ := fate_keep hf
    have hlp := fate_linked hf
    refine { room := room, linked := ?_ }
    intro x m
    rcases List.mem_append.1 m with m | m
    · exact (k.linked x m).of_same rfl (Nat.le_refl _)
    · have e := List.mem_singleton.1 m
      subst e
      exact
        { accepted_le := by rw [hp]
          links := by rw [hp]; exact hlp }

theorem keeps_take {s : State} (k : Keeps s) (source : Port) (packets : List Bytes)
    (drops : List DropNote) : Keeps (take s source packets drops).1 := by
  induction packets generalizing s drops with
  | nil => exact k
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [NetworkSpec.take_cons source b bs drops room]
      exact ih (keeps_arrive k source b room) _
    · rw [NetworkSpec.take_full source (b :: bs) drops room]
      exact k

theorem keeps_next {s : State} (k : Keeps s) (port : Port) :
    Keeps (NetworkSpec.next s port).1 := by
  rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, _, q⟩
  · rw [q]
    exact k
  · rw [q]
    exact
      { room := k.room
        linked := fun x m => (k.linked x (List.mem_filter.1 m).1).of_same rfl (Nat.le_refl _) }

theorem keeps_evaluate {s : State} (k : Keeps s) (a : Action) : Keeps (evaluate s a).1 := by
  cases a with
  | step now source packets =>
    show Keeps (step s now source packets).1
    by_cases valid : source < s.config.links.length
    · rw [step_valid valid]
      exact keeps_take (keeps_advance k now) _ _ _
    · rw [step_invalid valid]
      exact keeps_advance k now
  | next port => exact keeps_next k port

theorem keeps_run {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) : Keeps last := by
  induction run with
  | empty => exact keeps_initial c
  | @append start history before a o after _ transition ih =>
    have : after = (evaluate before a).1 := by rw [transition]
    rw [this]
    exact keeps_evaluate ih a

theorem keeps {c : Config} {s : State} (r : Reach c s) : Keeps s := by
  obtain ⟨_, run⟩ := r
  exact keeps_run run

/-! ## The facts -/

theorem within {x a b d L : Nat} (e : d = x + a + b) (ha : a < L) (hb : b < L) :
    d < x + 2 * L := by omega

theorem good {c : Config} {s : State} (r : Reach c s) : Good c s := by
  obtain ⟨_, run⟩ := r
  exact run_good run

/-- No link holds more than its room, and every row is for a port. -/
theorem bounded {c : Config} {s : State} (r : Reach c s) : Bounded s :=
  (good r).bounded

/-- Held rows are in the order taken. -/
theorem sorted {c : Config} {s : State} (r : Reach c s) :
    s.held.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal) :=
  (good r).sorted

/-- Held rows have distinct ordinals. -/
theorem distinct {c : Config} {s : State} (r : Reach c s) :
    (s.held.map (fun h => h.packet.ordinal)).Nodup :=
  sorted_nodup (good r).sorted

/-- Removing a row by its ordinal from rows with distinct ordinals shortens
the list by one. -/
theorem filter_one (l : List Held) (h : Held) (m : h ∈ l)
    (d : (l.map (fun h => h.packet.ordinal)).Nodup) :
    (l.filter (fun x => x.packet.ordinal != h.packet.ordinal)).length + 1 = l.length := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at d
    simp only [List.filter_cons, List.length_cons]
    by_cases e : x.packet.ordinal = h.packet.ordinal
    · have keep : l.filter (fun x => x.packet.ordinal != h.packet.ordinal) = l := by
        rw [List.filter_eq_self]
        intro y my
        have : y.packet.ordinal ≠ x.packet.ordinal := by
          intro q
          exact d.1 (List.mem_map.2 ⟨y, my, q⟩)
        simp [← e, this]
      simp [e, keep]
    · have m' : h ∈ l := by
        rcases List.mem_cons.1 m with q | q
        · subst q; exact absurd rfl e
        · exact q
      simp [e, ih m' d.2]

/-- Every row came from a port, was taken no later than now, and is due by
its links within two delays of when it was taken. -/
theorem timely {c : Config} {s : State} (valid : c.Valid) (r : Reach c s) :
    ∀ h ∈ s.held, h.packet.source < c.links.length ∧ h.packet.accepted ≤ s.now ∧
      h.due < h.packet.accepted + 2 * Limit := by
  intro h m
  have cfg := (good r).config
  subst cfg
  have row := (keeps r).linked h m
  obtain ⟨a, b, w⟩ := row.links.has_links
  have da := (valid.1 a (List.mem_of_getElem? w.source_link)).1
  have db := (valid.1 b (List.mem_of_getElem? w.target_link)).1
  exact ⟨(List.getElem?_eq_some_iff.1 w.source_link).1, row.accepted_le, within w.due_eq da db⟩

theorem taken_lt {c : Config} {s : State} (r : Reach c s) : s.taken < Limit :=
  (keeps r).room

/-- Moving a reachable state's clock to its own time changes nothing. -/
theorem advance_same (s : State) : NetworkSpec.advance s s.now = s := by
  simp [NetworkSpec.advance]

/-- The state after the clock moves is one a step with no packets reaches. -/
theorem advance {c : Config} {s : State} (r : Reach c s) (now : Time) :
    Reach c (NetworkSpec.advance s now) := by
  obtain ⟨history, run⟩ := r
  have e : (step s now 0 []).1 = NetworkSpec.advance s now := by
    unfold step
    dsimp only
    split <;> rfl
  rw [← e]
  exact ⟨_, Run.append (a := .step now 0 []) (o := .stepped (step s now 0 []).2) run rfl⟩

/-- The state after one more packet is one a step reaches. -/
theorem arrive {c : Config} {s : State} (r : Reach c s) (source : Port) (bytes : Bytes)
    (attached : source < c.links.length) (room : s.taken + 1 < Limit) :
    Reach c (NetworkSpec.arrive s source bytes).1 := by
  have same := advance_same s
  have cfg := (good r).config
  obtain ⟨history, run⟩ := r
  have e : (step s s.now source [bytes]).1 = (NetworkSpec.arrive s source bytes).1 := by
    rw [step_valid (by rw [cfg]; exact attached), same,
      NetworkSpec.take_cons source bytes [] [] room]
    rfl
  rw [← e]
  exact ⟨_, Run.append (a := .step s.now source [bytes])
    (o := .stepped (step s s.now source [bytes]).2) run rfl⟩

theorem next {c : Config} {s : State} (r : Reach c s) (port : Port) :
    Reach c (NetworkSpec.next s port).1 := by
  obtain ⟨history, run⟩ := r
  exact ⟨_, Run.append (a := .next port) (o := .pulled (NetworkSpec.next s port).2) run rfl⟩

end NetReach

namespace NetModel

/-- The model's rows for port `t`, in order. -/
def dueOf (s : NetworkSpec.State) (t : Nat) : List NetworkSpec.Held :=
  s.held.filter (fun h => h.target == t)

end NetModel

namespace NetTake

open NetworkSpec NetModel NetBasic

theorem fate_malformed (s : State) (p : NetworkSpec.Packet) (hd : destination p.bytes = none) :
    fate s p = .drop .malformed := by
  simp [fate, hd]

theorem fate_unrouted (s : State) (p : NetworkSpec.Packet) (a : Address)
    (hd : destination p.bytes = some a) (hr : route s.config.routes a = none) :
    fate s p = .drop .unrouted := by
  simp [fate, hd, hr]

theorem fate_no_near (s : State) (p : NetworkSpec.Packet) (a : Address) (t : Port)
    (hd : destination p.bytes = some a) (hr : route s.config.routes a = some t)
    (hl : s.config.links[p.source]? = none) : fate s p = .drop .unrouted := by
  simp [fate, hd, hr, hl]

theorem fate_no_far (s : State) (p : NetworkSpec.Packet) (a : Address) (t : Port)
    (hd : destination p.bytes = some a) (hr : route s.config.routes a = some t)
    (hl : s.config.links[t]? = none) : fate s p = .drop .unrouted := by
  unfold fate
  simp only [hd, hr, hl]
  cases s.config.links[p.source]? <;> rfl

theorem fate_full (s : State) (p : NetworkSpec.Packet) (a : Address) (t : Port) (near far : Link)
    (hd : destination p.bytes = some a) (hr : route s.config.routes a = some t)
    (hn : s.config.links[p.source]? = some near) (hf : s.config.links[t]? = some far)
    (hfull : far.holds ≤ occupancy s t) : fate s p = .drop .full := by
  simp [fate, hd, hr, hn, hf, hfull]

theorem fate_room (s : State) (p : NetworkSpec.Packet) (a : Address) (t : Port) (near far : Link)
    (hd : destination p.bytes = some a) (hr : route s.config.routes a = some t)
    (hn : s.config.links[p.source]? = some near) (hf : s.config.links[t]? = some far)
    (hroom : occupancy s t < far.holds) :
    fate s p = .keep ⟨p, t, p.accepted + near.delay + far.delay⟩ := by
  have : ¬ far.holds ≤ occupancy s t := by omega
  simp [fate, hd, hr, hn, hf, this]

/-! ## Rows of the model, by port -/

theorem occupancy_snoc {s s' : State} {h : Held} (hh : s'.held = s.held ++ [h]) (t : Nat) :
    occupancy s' t = occupancy s t + if h.target = t then 1 else 0 := by
  unfold occupancy
  rw [hh, List.filter_append, List.length_append]
  by_cases ht : h.target = t <;> simp [ht]

theorem dueOf_snoc {s s' : State} {h : Held} (hh : s'.held = s.held ++ [h]) (t : Nat) :
    dueOf s' t = dueOf s t ++ if h.target = t then [h] else [] := by
  unfold dueOf
  rw [hh, List.filter_append]
  by_cases ht : h.target = t <;> simp [ht]

/-! ## The spec's `arrive`, by fate -/

/-- The packet the model takes next from `source`. -/
def arriving (s : State) (source : Port) (bytes : Bytes) : NetworkSpec.Packet :=
  ⟨s.taken, source, s.now, bytes⟩

theorem arrive_drop (s : State) (source : Port) (bytes : Bytes) (reason : DropReason)
    (h : fate s (arriving s source bytes) = .drop reason) :
    arrive s source bytes =
      ({ s with taken := s.taken + 1, drops := s.drops.add reason },
        some ⟨arriving s source bytes, reason⟩) := by
  have h' : fate s ⟨s.taken, source, s.now, bytes⟩ = .drop reason := h
  simp only [arrive, h']
  rfl

theorem arrive_keep (s : State) (source : Port) (bytes : Bytes) (row : Held)
    (h : fate s (arriving s source bytes) = .keep row) :
    arrive s source bytes = ({ s with taken := s.taken + 1, held := s.held ++ [row] }, none) := by
  have h' : fate s ⟨s.taken, source, s.now, bytes⟩ = .keep row := h
  simp only [arrive, h']

end NetTake

namespace NetRefines

open NetModel

/-! ## The spec's pull at a port with no link -/

/-- At a port with no link, a pull gives nothing and changes nothing. -/
theorem next_unattached (s : NetworkSpec.State) (port : Nat)
    (h : ¬ port < s.config.links.length) : NetworkSpec.next s port = (s, none) := by
  unfold NetworkSpec.next
  simp only [h, ↓reduceIte]

end NetRefines
