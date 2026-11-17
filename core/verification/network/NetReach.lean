import NetworkSpec
import NetContainment
import NetTimeFacts

/-! # What every reachable model state keeps

Spec-only facts, importing no translation. The theorems about the translated
network assume their model state is one a run reaches (`Reach`), and use
what such a state keeps: rows in the order taken, room respected, held rows
whose windows still hold them, and times that stay near the clock. The
states inside one step (after the clock moves, after each packet) are
reachable too, by a step that stops there.
-/

namespace NetReach

open NetworkSpec NetTimeFacts

/-- A state some run of the model reaches from the initial state. -/
def Reach (c : Config) (s : State) : Prop := ∃ history, Run c (initial c) history s

/-! ## Taking packets one at a time -/

/-- One packet of `take`. -/
def taking (source : Port) (acc : State × List DropNote × List Bytes) (bytes : Bytes) :
    State × List DropNote × List Bytes :=
  if acc.1.taken + 1 < Limit then
    let taken := NetworkSpec.arrive acc.1 source bytes
    (taken.1, acc.2.1 ++ taken.2.toList, acc.2.2)
  else (acc.1, acc.2.1, acc.2.2 ++ [bytes])

theorem take_eq (s : State) (source : Port) (packets : List Bytes) (drops : List DropNote) :
    take s source packets drops = packets.foldl (taking source) (s, drops, []) := rfl

/-- With a full counter every remaining packet is refused. -/
theorem taking_full (source : Port) :
    ∀ (ps : List Bytes) (s : State) (ds : List DropNote) (rf : List Bytes),
      ¬ s.taken + 1 < Limit → ps.foldl (taking source) (s, ds, rf) = (s, ds, rf ++ ps) := by
  intro ps
  induction ps with
  | nil => intro s ds rf _; simp
  | cons p ps ih =>
    intro s ds rf full
    have e : taking source (s, ds, rf) p = (s, ds, rf ++ [p]) := by simp [taking, full]
    rw [List.foldl_cons, e, ih _ _ _ full]
    simp

/-- Notes already made stay in front of the notes `take` adds. -/
theorem taking_drops (source : Port) (drops : List DropNote) :
    ∀ (ps : List Bytes) (s : State) (ds : List DropNote) (rf : List Bytes),
      ps.foldl (taking source) (s, drops ++ ds, rf) =
        ((ps.foldl (taking source) (s, ds, rf)).1,
          drops ++ (ps.foldl (taking source) (s, ds, rf)).2.1,
          (ps.foldl (taking source) (s, ds, rf)).2.2) := by
  intro ps
  induction ps with
  | nil => intro s ds rf; rfl
  | cons p ps ih =>
    intro s ds rf
    by_cases room : s.taken + 1 < Limit
    · have e1 : taking source (s, drops ++ ds, rf) p =
          ((NetworkSpec.arrive s source p).1,
            drops ++ (ds ++ (NetworkSpec.arrive s source p).2.toList), rf) := by
        simp [taking, room]
      have e2 : taking source (s, ds, rf) p =
          ((NetworkSpec.arrive s source p).1,
            ds ++ (NetworkSpec.arrive s source p).2.toList, rf) := by
        simp [taking, room]
      rw [List.foldl_cons, List.foldl_cons, e1, e2, ih]
    · have e1 : taking source (s, drops ++ ds, rf) p = (s, drops ++ ds, rf ++ [p]) := by
        simp [taking, room]
      have e2 : taking source (s, ds, rf) p = (s, ds, rf ++ [p]) := by simp [taking, room]
      rw [List.foldl_cons, List.foldl_cons, e1, e2, ih]

/-- `take` with notes already made is `take` with none, and those notes in
front of its own: the same state and the same refused packets. -/
theorem take_drops (s : State) (source : Port) (packets : List Bytes) (drops : List DropNote) :
    take s source packets drops =
      ((take s source packets []).1, drops ++ (take s source packets []).2.1,
        (take s source packets []).2.2) := by
  have e := taking_drops source drops packets s [] []
  rw [List.append_nil] at e
  exact e

theorem take_nil (s : State) (source : Port) (drops : List DropNote) :
    take s source [] drops = (s, drops, []) := rfl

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
    have e : taking source (s, [], []) b =
        ((NetworkSpec.arrive s source b).1, (NetworkSpec.arrive s source b).2.toList ++ [], []) := by
      simp [taking, room]
    rw [take_eq, List.foldl_cons, e, taking_drops]
    rfl
  · simp only [room, ↓reduceIte]
    rw [take_eq, taking_full source _ _ _ _ room]
    rfl

/-! ## Moving the clock -/

/-- One held row of `advance`. -/
def turn (c : Config) (now : Time) (acc : State × List DropNote) (h : Held) :
    State × List DropNote :=
  match release c now h with
  | .keep h => ({ acc.1 with held := acc.1.held ++ [h] }, acc.2)
  | .drop reason => ({ acc.1 with drops := acc.1.drops.add reason }, acc.2 ++ [⟨h.packet, reason⟩])

theorem advance_eq (s : State) (now : Time) :
    NetworkSpec.advance s now =
      s.held.foldl (turn s.config (max s.now now)) ({ s with now := max s.now now, held := [] }, []) :=
  rfl

/-- The row `release` keeps, if it keeps one. -/
def kept (c : Config) (now : Time) (h : Held) : Option Held :=
  match release c now h with
  | .keep h' => some h'
  | .drop _ => none

theorem turn_held (c : Config) (now : Time) :
    ∀ (held : List Held) (init : State × List DropNote),
      (held.foldl (turn c now) init).1.held = init.1.held ++ held.filterMap (kept c now) := by
  intro held
  induction held with
  | nil => intro init; simp
  | cons h held ih =>
    intro init
    rw [List.foldl_cons, ih]
    cases hr : release c now h <;> simp [turn, kept, hr]

/-- When every row is kept as it is, nothing changes. -/
theorem turn_same (c : Config) (now : Time) :
    ∀ (held : List Held) (init : State × List DropNote),
      (∀ h ∈ held, release c now h = .keep h) →
      held.foldl (turn c now) init = ({ init.1 with held := init.1.held ++ held }, init.2) := by
  intro held
  induction held with
  | nil => intro init _; simp
  | cons h held ih =>
    intro init all
    have e : turn c now init h = ({ init.1 with held := init.1.held ++ [h] }, init.2) := by
      simp [turn, all h (by simp)]
    rw [List.foldl_cons, e, ih _ (fun x m => all x (List.mem_cons_of_mem _ m))]
    simp

/-- A released row is the same occurrence on the same links, and has no due
time only when its windows hold it at the new time. -/
theorem release_keep {c : Config} {now : Time} {h h' : Held} (r : release c now h = .keep h') :
    h'.packet = h.packet ∧ h'.target = h.target ∧ h'.baseDue = h.baseDue ∧
      (h'.due = none → condition c now h.packet.source h.target = .hold) := by
  unfold release at r
  split at r
  · rename_i due hd
    cases r
    exact ⟨rfl, rfl, rfl, fun e => by rw [hd] at e; cases e⟩
  · split at r
    · cases r
    · rename_i hc
      cases r
      exact ⟨rfl, rfl, rfl, fun _ => hc⟩
    · cases r
      exact ⟨rfl, rfl, rfl, fun e => by cases e⟩

/-- A row that is due, or held by its windows now, is kept as it is. -/
theorem release_settled {c : Config} {now : Time} {h : Held}
    (hold : h.due = none → condition c now h.packet.source h.target = .hold) :
    release c now h = .keep h := by
  unfold release
  split
  · rfl
  · rename_i hd
    rw [hold hd]

/-! ## What a kept packet is -/

theorem fate_kept {s : State} {p : Packet} {h : Held} (hf : fate s p = .keep h) :
    h.packet = p ∧ ∃ a b, s.config.links[p.source]? = some a ∧ s.config.links[h.target]? = some b ∧
      h.baseDue = p.accepted + a.delay + b.delay ∧ occupancy s h.target < b.holds ∧
      (h.due = none → condition s.config s.now p.source h.target = .hold) := by
  unfold fate at hf
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · rename_i target _
      split at hf
      · rename_i fromLink toLink hfrom hto
        split at hf
        · cases hf
        · rename_i notDrop
          split at hf
          · cases hf
          · rename_i full
            cases hf
            refine ⟨rfl, fromLink, toLink, hfrom, hto, rfl, Nat.lt_of_not_le full, ?_⟩
            cases hc : condition s.config s.now p.source target with
            | «open» extra => simp
            | drop => exact absurd hc (by simpa using notDrop)
            | hold => simp
      · cases hf

/-! ## The invariant -/

/-- What every reachable state keeps. Each row's links exist and give its
base due time; `bounded` and `timely` follow from that. -/
structure Keeps (c : Config) (s : State) : Prop where
  config : s.config = c
  room : s.taken < Limit
  below : ∀ h ∈ s.held, h.packet.ordinal < s.taken
  sorted : s.held.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal)
  settled : ∀ h ∈ s.held, h.due = none → condition c s.now h.packet.source h.target = .hold
  fits : ∀ p link, c.links[p]? = some link → occupancy s p ≤ link.holds
  linked : ∀ h ∈ s.held, h.packet.accepted ≤ s.now ∧ ∃ a b,
    c.links[h.packet.source]? = some a ∧ c.links[h.target]? = some b ∧
    h.baseDue = h.packet.accepted + a.delay + b.delay

theorem sorted_sub {l m : List Held}
    (sub : (m.map NetContainment.key).Sublist (l.map NetContainment.key))
    (p : l.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal)) :
    m.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal) := by
  have a : (l.map NetContainment.key).Pairwise (fun a b => a.1.ordinal < b.1.ordinal) :=
    List.pairwise_map.2 p
  exact (List.pairwise_map (f := NetContainment.key)
    (R := fun a b => a.1.ordinal < b.1.ordinal)).1 (a.sublist sub)

theorem count_sub {l m : List Held}
    (sub : (m.map NetContainment.key).Sublist (l.map NetContainment.key)) (p : Port) :
    (m.filter (fun h => h.target == p)).length ≤ (l.filter (fun h => h.target == p)).length := by
  have e : ∀ l : List Held, (l.filter (fun h => h.target == p)).length =
      ((l.map NetContainment.key).filter (fun k => k.2 == p)).length := by
    intro l
    rw [List.filter_map, List.length_map]
    rfl
  rw [e, e]
  exact (sub.filter _).length_le

theorem keeps_initial (c : Config) : Keeps c (initial c) :=
  ⟨rfl, by simp [initial, Limit], by simp [initial], by simp [initial], by simp [initial],
    by simp [occupancy, initial], by simp [initial]⟩

theorem keeps_advance {c : Config} {s : State} (k : Keeps c s) (now : Time) :
    Keeps c (NetworkSpec.advance s now).1 := by
  have cfg := k.config
  subst cfg
  obtain ⟨c1, n1, t1, _, s1, _⟩ := NetContainment.advance_spec s now
  have rows : ∀ h' ∈ (NetworkSpec.advance s now).1.held,
      ∃ h ∈ s.held, release s.config (max s.now now) h = .keep h' := by
    intro h' m
    rw [advance_eq, turn_held] at m
    simp only [List.nil_append, List.mem_filterMap] at m
    obtain ⟨h, mh, e⟩ := m
    refine ⟨h, mh, ?_⟩
    unfold kept at e
    split at e
    · cases e; assumption
    · cases e
  refine ⟨c1, by rw [t1]; exact k.room, ?_, sorted_sub s1 k.sorted, ?_,
    fun p link e => Nat.le_trans (count_sub s1 p) (k.fits p link e), ?_⟩
  · intro h' m
    obtain ⟨h, mh, r⟩ := rows h' m
    obtain ⟨p, _, _, _⟩ := release_keep r
    rw [p, t1]
    exact k.below h mh
  · intro h' m none
    obtain ⟨h, mh, r⟩ := rows h' m
    obtain ⟨p, t, _, q⟩ := release_keep r
    rw [n1, p, t]
    exact q none
  · intro h' m
    obtain ⟨h, mh, r⟩ := rows h' m
    obtain ⟨p, t, b, _⟩ := release_keep r
    obtain ⟨le, a, b', la, lb, e⟩ := k.linked h mh
    rw [n1, p, t, b]
    exact ⟨Nat.le_trans le (Nat.le_max_left _ _), a, b', la, lb, e⟩

theorem keeps_arrive {c : Config} {s : State} (k : Keeps c s) (source : Port) (bytes : Bytes)
    (room : s.taken + 1 < Limit) : Keeps c (NetworkSpec.arrive s source bytes).1 := by
  have cfg := k.config
  subst cfg
  unfold NetworkSpec.arrive
  dsimp only
  split
  · exact ⟨rfl, room, fun h m => Nat.lt_succ_of_lt (k.below h m), k.sorted, k.settled, k.fits,
      k.linked⟩
  · rename_i h hf
    obtain ⟨hp, a, b, la, lb, base, occ, hold⟩ := fate_kept hf
    refine ⟨rfl, room, ?_, ?_, ?_, ?_, ?_⟩
    · intro x m
      rcases List.mem_append.1 m with m | m
      · exact Nat.lt_succ_of_lt (k.below x m)
      · rw [List.mem_singleton.1 m, hp]
        exact Nat.lt_succ_self _
    · refine List.pairwise_append.2 ⟨k.sorted, List.pairwise_singleton _ _, fun x mx y my => ?_⟩
      rw [List.mem_singleton.1 my, hp]
      exact k.below x mx
    · intro x m none
      rcases List.mem_append.1 m with m | m
      · exact k.settled x m none
      · have e := List.mem_singleton.1 m
        subst e
        have := hold none
        rw [hp]
        exact this
    · intro q link e
      have old := k.fits q link e
      unfold occupancy at old occ ⊢
      simp only [List.filter_append, List.length_append]
      by_cases t : h.target = q
      · subst t
        rw [lb] at e
        cases e
        have : ([h].filter (fun x => x.target == h.target)).length = 1 := by simp
        omega
      · have : ([h].filter (fun x => x.target == q)).length = 0 := by simp [t]
        omega
    · intro x m
      rcases List.mem_append.1 m with m | m
      · exact k.linked x m
      · have e := List.mem_singleton.1 m
        subst e
        rw [hp]
        exact ⟨Nat.le_refl _, a, b, la, lb, base⟩

theorem keeps_take {c : Config} (source : Port) :
    ∀ (packets : List Bytes) (s : State) (drops : List DropNote),
      Keeps c s → Keeps c (take s source packets drops).1 := by
  intro packets
  induction packets with
  | nil => intro s drops k; exact k
  | cons b bs ih =>
    intro s drops k
    rw [take_drops, take_cons]
    by_cases room : s.taken + 1 < Limit
    · simp only [room, ↓reduceIte]
      exact ih _ [] (keeps_arrive k source b room)
    · simp only [room, ↓reduceIte]
      exact k

theorem keeps_step {c : Config} {s : State} (k : Keeps c s) (now : Time) (source : Port)
    (packets : List Bytes) : Keeps c (step s now source packets).1 := by
  unfold step
  dsimp only
  split
  · exact keeps_take source _ _ _ (keeps_advance k now)
  · exact keeps_advance k now

theorem keeps_next {c : Config} {s : State} (k : Keeps c s) (port : Port) :
    Keeps c (NetworkSpec.next s port).1 := by
  unfold NetworkSpec.next
  split
  · split
    · exact k
    · rename_i h _
      have sub : ((s.held.filter (fun x => x.packet.ordinal != h.packet.ordinal)).map
          NetContainment.key).Sublist (s.held.map NetContainment.key) :=
        List.Sublist.map _ List.filter_sublist
      exact ⟨k.config, k.room, fun x m => k.below x (List.mem_filter.1 m).1, k.sorted.filter _,
        fun x m => k.settled x (List.mem_filter.1 m).1,
        fun p link e => Nat.le_trans (count_sub sub p) (k.fits p link e),
        fun x m => k.linked x (List.mem_filter.1 m).1⟩
  · exact k

theorem keeps_run {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) : Keeps c last := by
  induction run with
  | empty => exact keeps_initial c
  | @append start history before a o after _ transition ih =>
    unfold Transition evaluate at transition
    cases a with
    | step now source packets =>
      simp only [Prod.mk.injEq] at transition
      rw [← transition.1]
      exact keeps_step ih now source packets
    | next port =>
      simp only [Prod.mk.injEq] at transition
      rw [← transition.1]
      exact keeps_next ih port

theorem keeps {c : Config} {s : State} (r : Reach c s) : Keeps c s := by
  obtain ⟨_, run⟩ := r
  exact keeps_run run

/-- Moving a reachable state's clock to its own time changes nothing and
drops nothing. -/
theorem advance_same {c : Config} {s : State} (r : Reach c s) :
    NetworkSpec.advance s s.now = (s, []) := by
  have k := keeps r
  rw [advance_eq, Nat.max_self, turn_same]
  · simp
  · intro h m
    exact release_settled (by rw [k.config]; exact k.settled h m)

/-! ## The facts -/

theorem within {x a b d L : Nat} (e : d = x + a + b) (ha : a < L) (hb : b < L) :
    d < x + 2 * L := by omega

/-- A boundary not between two times is on the same side of both. -/
theorem same_side {x t0 t : Nat} (le : t0 ≤ t) (h : x ≤ t0 ∨ t < x) :
    (x ≤ t ↔ x ≤ t0) ∧ (t < x ↔ t0 < x) := by omega

theorem good {c : Config} {s : State} (r : Reach c s) : NetContainment.Good c s := by
  obtain ⟨_, run⟩ := r
  exact (NetContainment.reach run).1

set_option linter.unusedVariables false in
/-- No link holds more than its room, and every row is for a port. The proof
does not need `valid`. -/
theorem bounded {c : Config} {s : State} (valid : c.Valid) (r : Reach c s) : Bounded s := by
  have k := keeps r
  refine ⟨fun h m => ?_, fun p link e => ?_⟩
  · obtain ⟨_, _, b, _, lb, _⟩ := k.linked h m
    rw [k.config]
    exact (List.getElem?_eq_some_iff.1 lb).1
  · rw [k.config] at e
    exact k.fits p link e

/-- Held rows are in the order taken. -/
theorem sorted {c : Config} {s : State} (r : Reach c s) :
    s.held.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal) :=
  (keeps r).sorted

/-- A row with no due time is one its windows hold now. -/
theorem settled {c : Config} {s : State} (r : Reach c s) :
    ∀ h ∈ s.held, h.due = none → condition c s.now h.packet.source h.target = .hold :=
  (keeps r).settled

/-- Every row came from a port, was taken no later than now, and is due by
its links within two delays of when it was taken. -/
theorem timely {c : Config} {s : State} (valid : c.Valid) (r : Reach c s) :
    ∀ h ∈ s.held, h.packet.source < c.links.length ∧ h.packet.accepted ≤ s.now ∧
      h.baseDue < h.packet.accepted + 2 * Limit := by
  intro h m
  obtain ⟨le, a, b, la, lb, base⟩ := (keeps r).linked h m
  have da := (valid.1 a (List.mem_of_getElem? la)).1
  have db := (valid.1 b (List.mem_of_getElem? lb)).1
  exact ⟨(List.getElem?_eq_some_iff.1 la).1, le, within base da db⟩

theorem taken_lt {c : Config} {s : State} (r : Reach c s) : s.taken < Limit :=
  (keeps r).room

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
  have cfg := (keeps r).config
  obtain ⟨history, run⟩ := r
  have e : (step s s.now source [bytes]).1 = (NetworkSpec.arrive s source bytes).1 := by
    unfold step
    rw [same, cfg]
    simp only [attached, ↓reduceIte]
    rw [take_cons]
    simp only [room, ↓reduceIte]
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
#print axioms settled
#print axioms timely
#print axioms taken_lt
#print axioms advance
#print axioms arrive
#print axioms next
#print axioms steady

end NetReach
