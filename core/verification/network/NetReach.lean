module

public import NetworkRuns
public import NetTimeFacts
public import NetBasic

@[expose] public section

/-! # What every reachable model state keeps

Spec-only facts, importing no translation. The theorems about the translated
network assume their model state is one a run reaches (`Reach`), and use
what such a state keeps. The spec's `NetworkRuns` proves most of it (`Good`:
rows in the order taken, room respected, held rows whose windows still hold
them); this file names those facts for a reachable state and adds what the
network's proofs need beyond them: `taken` stays below `Limit`, every row's
times stay near the clock (`timely`), and the states inside one step (after
the clock moves, after each packet) are reachable too, by a step that stops
there.
-/

namespace NetReach

open NetworkSpec NetTimeFacts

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

/-- A released row keeps its base due time. -/
theorem keepOf_base {c : Config} {t : Time} {h k : Held} (e : keepOf c t h = some k) :
    k.baseDue = h.baseDue := by
  rcases release_cases c t h with ⟨_, _, r⟩ | ⟨_, _, r⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ <;>
    simp only [keepOf, r, Option.some.injEq, reduceCtorEq] at e <;> rw [← e]

/-- A row that is due, or held by its windows at `t`, is kept as it is and
no note is written for it. -/
theorem kept_same {c : Config} {t : Time} {h : Held}
    (hold : h.due = none → condition c t h.packet.source h.target = .hold) :
    keepOf c t h = some h ∧ noteOf c t h = none := by
  rcases release_cases c t h with ⟨_, _, r⟩ | ⟨w, cd, _⟩ | ⟨_, _, r⟩ | ⟨w, _, cd, _⟩
  · simp [keepOf, noteOf, r]
  · rw [hold w] at cd
    cases cd
  · simp [keepOf, noteOf, r]
  · rw [hold w] at cd
    cases cd

/-- The links a kept packet crosses exist, and their delays give its base
due time. -/
theorem fate_linked {s : State} {p : Packet} {h : Held} (hf : fate s p = .keep h) :
    ∃ a b, s.config.links[p.source]? = some a ∧ s.config.links[h.target]? = some b ∧
      h.baseDue = p.accepted + a.delay + b.delay := by
  unfold fate at hf
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · split at hf
      · rename_i fromLink toLink hfrom hto
        split at hf
        · cases hf
        · split at hf
          · cases hf
          · cases hf
            exact ⟨fromLink, toLink, hfrom, hto, rfl⟩
      · cases hf

/-! ## The invariant `NetworkRuns` does not have -/

/-- What every reachable state keeps beyond `NetworkSpec.Good`: the counter
has not reached its limit, and each row was taken no later than now, over two
links that exist and give its base due time. -/
structure Keeps (s : State) : Prop where
  room : s.taken < Limit
  linked : ∀ h ∈ s.held, h.packet.accepted ≤ s.now ∧ ∃ a b,
    s.config.links[h.packet.source]? = some a ∧ s.config.links[h.target]? = some b ∧
    h.baseDue = h.packet.accepted + a.delay + b.delay

theorem keeps_initial (c : Config) : Keeps (initial c) :=
  ⟨by simp [initial, Limit], by simp [initial]⟩

theorem keeps_advance {s : State} (k : Keeps s) (now : Time) :
    Keeps (NetworkSpec.advance s now).1 := by
  rw [NetworkSpec.advance_eq]
  refine ⟨k.room, ?_⟩
  intro x m
  obtain ⟨h, mh, e⟩ := List.mem_filterMap.1 m
  obtain ⟨p, t, _, _⟩ := keepOf_some e
  obtain ⟨le, a, b, la, lb, base⟩ := k.linked h mh
  rw [p, t, keepOf_base e]
  exact ⟨Nat.le_trans le (Nat.le_max_left _ _), a, b, la, lb, base⟩

theorem keeps_arrive {s : State} (k : Keeps s) (source : Port) (bytes : Bytes)
    (room : s.taken + 1 < Limit) : Keeps (NetworkSpec.arrive s source bytes).1 := by
  rcases arrive_cases s source bytes with ⟨reason, e⟩ | ⟨h, hf, e⟩
  · rw [e]
    exact ⟨room, k.linked⟩
  · rw [e]
    obtain ⟨hp, _⟩ := fate_keep hf
    obtain ⟨a, b, la, lb, base⟩ := fate_linked hf
    refine ⟨room, ?_⟩
    intro x m
    rcases List.mem_append.1 m with m | m
    · exact k.linked x m
    · have e := List.mem_singleton.1 m
      subst e
      rw [hp]
      exact ⟨Nat.le_refl _, a, b, la, lb, base⟩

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
    exact ⟨k.room, fun x m => k.linked x (List.mem_filter.1 m).1⟩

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

/-- A boundary not between two times is on the same side of both. -/
theorem same_side {x t0 t : Nat} (le : t0 ≤ t) (h : x ≤ t0 ∨ t < x) :
    (x ≤ t ↔ x ≤ t0) ∧ (t < x ↔ t0 < x) := by omega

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

/-- A row with no due time is one its windows hold now. -/
theorem settled {c : Config} {s : State} (r : Reach c s) :
    ∀ h ∈ s.held, h.due = none → condition c s.now h.packet.source h.target = .hold :=
  (good r).waiting

/-- Every row came from a port, was taken no later than now, and is due by
its links within two delays of when it was taken. -/
theorem timely {c : Config} {s : State} (valid : c.Valid) (r : Reach c s) :
    ∀ h ∈ s.held, h.packet.source < c.links.length ∧ h.packet.accepted ≤ s.now ∧
      h.baseDue < h.packet.accepted + 2 * Limit := by
  intro h m
  have cfg := (good r).config
  subst cfg
  obtain ⟨le, a, b, la, lb, base⟩ := (keeps r).linked h m
  have da := (valid.1 a (List.mem_of_getElem? la)).1
  have db := (valid.1 b (List.mem_of_getElem? lb)).1
  exact ⟨(List.getElem?_eq_some_iff.1 la).1, le, within base da db⟩

theorem taken_lt {c : Config} {s : State} (r : Reach c s) : s.taken < Limit :=
  (keeps r).room

/-- Moving a reachable state's clock to its own time changes nothing and
drops nothing. -/
theorem advance_same {c : Config} {s : State} (r : Reach c s) :
    NetworkSpec.advance s s.now = (s, []) := by
  have g := good r
  have all : ∀ l : List Held,
      (∀ h ∈ l, h.due = none → condition s.config s.now h.packet.source h.target = .hold) →
      l.filterMap (keepOf s.config s.now) = l ∧ l.filterMap (noteOf s.config s.now) = [] := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons x l ih =>
      intro hold
      obtain ⟨e1, e2⟩ := kept_same (hold x (by simp))
      obtain ⟨i1, i2⟩ := ih (fun h m => hold h (List.mem_cons_of_mem _ m))
      simp only [List.filterMap_cons, e1, e2, i1, i2, and_self]
  obtain ⟨e1, e2⟩ := all s.held (by rw [g.config]; exact g.waiting)
  rw [NetworkSpec.advance_eq, Nat.max_self, e1, e2]
  simp

/-- The state after the clock moves is one a step with no packets reaches. -/
theorem advance {c : Config} {s : State} (r : Reach c s) (now : Time) :
    Reach c (NetworkSpec.advance s now).1 := by
  obtain ⟨history, run⟩ := r
  have e : (step s now 0 []).1 = (NetworkSpec.advance s now).1 := by
    unfold step
    dsimp only
    split <;> rfl
  rw [← e]
  exact ⟨_, Run.append (a := .step now 0 []) (o := .stepped (step s now 0 []).2) run rfl⟩

/-- The state after one more packet is one a step reaches. -/
theorem arrive {c : Config} {s : State} (r : Reach c s) (source : Port) (bytes : Bytes)
    (attached : source < c.links.length) (room : s.taken + 1 < Limit) :
    Reach c (NetworkSpec.arrive s source bytes).1 := by
  have same := advance_same r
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

/-- Between two times with no window start or stop of a pair after the first
and up to the second, the pair's windows do the same and their next start or
stop is the same. -/
theorem steady (ws : List Window) (t0 t : Nat) (le : t0 ≤ t)
    (clear : ∀ b, nextBoundary ws t0 = some b → t < b) :
    (∀ w ∈ ws, live w t = live w t0) ∧ nextBoundary ws t = nextBoundary ws t0 := by
  have key : ∀ r, IsNext (bounds ws) t0 r → (∀ b, r = some b → t < b) →
      (∀ x ∈ bounds ws, x ≤ t0 ∨ t < x) ∧ IsNext (bounds ws) t r := by
    intro r
    cases r with
    | none =>
      intro all _
      exact ⟨fun x mx => .inl (all x mx), fun x mx => Nat.le_trans (all x mx) le⟩
    | some m =>
      intro ⟨mm, _, least⟩ far
      have tm := far m rfl
      refine ⟨fun x mx => ?_, mm, tm, fun x mx lt => least x mx (by omega)⟩
      by_cases q : x ≤ t0
      · exact .inl q
      · have := least x mx (by omega)
        exact .inr (by omega)
  have found := isNext_fold t0 (bounds ws)
  rw [← nextBoundary_flat] at found
  obtain ⟨apart, isNext⟩ := key _ found clear
  refine ⟨fun w mw => ?_, nextBoundary_iff ws t _ isNext⟩
  have start := (same_side le (apart w.start (List.mem_flatMap.2 ⟨w, mw, by simp⟩))).1
  unfold live
  cases hs : w.stop with
  | none => simp [start]
  | some stop =>
    have stops := (same_side le (apart stop (List.mem_flatMap.2 ⟨w, mw, by simp [hs]⟩))).2
    simp [start, stops]

#print axioms take_drops
#print axioms take_cons
#print axioms good
#print axioms bounded
#print axioms sorted
#print axioms distinct
#print axioms filter_one
#print axioms settled
#print axioms timely
#print axioms taken_lt
#print axioms advance_same
#print axioms advance
#print axioms arrive
#print axioms next
#print axioms steady

end NetReach

namespace NetModel

/-- The model's rows for port `t` that have a due time. -/
def dueOf (s : NetworkSpec.State) (t : Nat) : List NetworkSpec.Held :=
  s.held.filter (fun h => h.target == t && h.due.isSome)

/-- The model's rows a window holds from port `f` to port `t`, in order. -/
def heldOf (s : NetworkSpec.State) (f t : Nat) : List NetworkSpec.Held :=
  s.held.filter (fun h => h.due.isNone && h.packet.source == f && h.target == t)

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

theorem fate_condition (s : State) (p : NetworkSpec.Packet) (a : Address) (t : Port) (near far : Link)
    (hd : destination p.bytes = some a) (hr : route s.config.routes a = some t)
    (hn : s.config.links[p.source]? = some near) (hf : s.config.links[t]? = some far)
    (hc : condition s.config s.now p.source t = .drop) : fate s p = .drop .condition := by
  simp [fate, hd, hr, hn, hf, hc]

theorem fate_full (s : State) (p : NetworkSpec.Packet) (a : Address) (t : Port) (near far : Link)
    (hd : destination p.bytes = some a) (hr : route s.config.routes a = some t)
    (hn : s.config.links[p.source]? = some near) (hf : s.config.links[t]? = some far)
    (hc : condition s.config s.now p.source t ≠ .drop) (hfull : far.holds ≤ occupancy s t) :
    fate s p = .drop .full := by
  unfold fate
  simp only [hd, hr, hn, hf]
  cases he : condition s.config s.now p.source t with
  | drop => exact absurd he hc
  | «open» e => simp [hfull]
  | hold => simp [hfull]

theorem fate_open (s : State) (p : NetworkSpec.Packet) (a : Address) (t : Port) (near far : Link)
    (e : Nat)
    (hd : destination p.bytes = some a) (hr : route s.config.routes a = some t)
    (hn : s.config.links[p.source]? = some near) (hf : s.config.links[t]? = some far)
    (hc : condition s.config s.now p.source t = .open e) (hroom : occupancy s t < far.holds) :
    fate s p = .keep ⟨p, t, p.accepted + near.delay + far.delay,
      some (p.accepted + near.delay + far.delay + e)⟩ := by
  have : ¬ far.holds ≤ occupancy s t := by omega
  simp [fate, hd, hr, hn, hf, hc, this]

theorem fate_hold (s : State) (p : NetworkSpec.Packet) (a : Address) (t : Port) (near far : Link)
    (hd : destination p.bytes = some a) (hr : route s.config.routes a = some t)
    (hn : s.config.links[p.source]? = some near) (hf : s.config.links[t]? = some far)
    (hc : condition s.config s.now p.source t = .hold) (hroom : occupancy s t < far.holds) :
    fate s p = .keep ⟨p, t, p.accepted + near.delay + far.delay, none⟩ := by
  have : ¬ far.holds ≤ occupancy s t := by omega
  simp [fate, hd, hr, hn, hf, hc, this]

/-! ## Rows of the model, by port and by pair -/

theorem occupancy_snoc {s s' : State} {h : Held} (hh : s'.held = s.held ++ [h]) (t : Nat) :
    occupancy s' t = occupancy s t + if h.target = t then 1 else 0 := by
  unfold occupancy
  rw [hh, List.filter_append, List.length_append]
  by_cases ht : h.target = t <;> simp [ht]

theorem dueOf_snoc {s s' : State} {h : Held} (hh : s'.held = s.held ++ [h]) (t : Nat) :
    dueOf s' t = dueOf s t ++ if h.target = t ∧ h.due.isSome then [h] else [] := by
  unfold dueOf
  rw [hh, List.filter_append]
  by_cases ht : h.target = t <;> by_cases hd : h.due.isSome <;> simp [ht, hd]

theorem heldOf_snoc {s s' : State} {h : Held} (hh : s'.held = s.held ++ [h]) (f t : Nat) :
    heldOf s' f t = heldOf s f t ++
      if h.due = none ∧ h.packet.source = f ∧ h.target = t then [h] else [] := by
  unfold heldOf
  rw [hh, List.filter_append]
  by_cases hd : h.due = none <;> by_cases hf : h.packet.source = f <;>
    by_cases ht : h.target = t <;> simp [hd, hf, ht]

theorem filter_length_le {α : Type} (p q : α → Bool) (imp : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · rw [iteT hp, iteT (imp a hp)]
      simp only [List.length_cons]
      omega
    · rw [iteF hp]
      split
      · simp only [List.length_cons]; omega
      · exact ih

/-- The rows with a due time at a port are among the rows the port holds. -/
theorem dueOf_le (s : State) (t : Nat) : (dueOf s t).length ≤ occupancy s t := by
  unfold dueOf occupancy
  apply filter_length_le
  intro a ha
  simp only [Bool.and_eq_true] at ha
  exact ha.1

/-- The rows a window holds for a port are among the rows the port holds. -/
theorem heldOf_le (s : State) (f t : Nat) : (heldOf s f t).length ≤ occupancy s t := by
  unfold heldOf occupancy
  apply filter_length_le
  intro a ha
  simp only [Bool.and_eq_true] at ha
  exact ha.2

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

/-! ## The spec's step, by whether the port has a link -/

/-- At a port with a link, a step moves the clock, then takes the batch. -/
theorem step_attached (s : NetworkSpec.State) (now : Nat) (source : Nat)
    (packets : List NetworkSpec.Bytes) (h : source < s.config.links.length) :
    NetworkSpec.step s now source packets =
      ((NetworkSpec.take (NetworkSpec.advance s now).1 source packets []).1,
        ⟨true,
          (NetworkSpec.advance s now).2 ++
            (NetworkSpec.take (NetworkSpec.advance s now).1 source packets []).2.1,
          (NetworkSpec.take (NetworkSpec.advance s now).1 source packets []).2.2,
          NetworkSpec.wake (NetworkSpec.take (NetworkSpec.advance s now).1 source packets []).1⟩) := by
  unfold NetworkSpec.step
  simp only [h, ↓reduceIte]
  rw [NetReach.take_drops]

/-- At a port with no link, a step moves the clock and refuses every packet.
The port does not appear in the result. -/
theorem step_unattached (s : NetworkSpec.State) (now : Nat) (source : Nat)
    (packets : List NetworkSpec.Bytes) (h : ¬ source < s.config.links.length) :
    NetworkSpec.step s now source packets =
      ((NetworkSpec.advance s now).1,
        ⟨false, (NetworkSpec.advance s now).2, packets,
          NetworkSpec.wake (NetworkSpec.advance s now).1⟩) := by
  unfold NetworkSpec.step
  simp only [h, ↓reduceIte]

/-- At a port with no link, a pull gives nothing and changes nothing. -/
theorem next_unattached (s : NetworkSpec.State) (port : Nat)
    (h : ¬ port < s.config.links.length) : NetworkSpec.next s port = (s, none) := by
  unfold NetworkSpec.next
  simp only [h, ↓reduceIte]

end NetRefines
