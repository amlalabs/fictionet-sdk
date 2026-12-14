module

public import NetworkRuns.Part1

@[expose] public section

namespace NetworkSpec

theorem arrive_good {c : Config} {s : State} (g : Good c s) (source : Port) (bytes : Bytes) :
    Good c (arrive s source bytes).1 := by
  rcases arrive_cases s source bytes with ⟨reason, e⟩ | ⟨h, hf, e⟩
  · rw [e]
    refine ⟨g.config, ?_, g.sorted, ?_, g.routed, g.bounded⟩
    · have := g.counted
      unfold Accounted at this ⊢
      simp only [total_add]
      omega
    · intro h m
      have := g.below h m
      simp only
      omega
  · obtain ⟨hp, hr, ⟨link, hl, room⟩, _⟩ := fate_keep hf
    rw [e]
    refine ⟨g.config, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
    · have := g.counted
      unfold Accounted at this ⊢
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · refine List.pairwise_append.2 ⟨g.sorted, by simp, ?_⟩
      intro a ma b mb
      simp only [List.mem_singleton] at mb
      have := g.below a ma
      rw [mb, hp]
      exact this
    · intro x m
      rcases List.mem_append.1 m with m | m
      · have := g.below x m
        simp only
        omega
      · simp only [List.mem_singleton] at m
        rw [m, hp]
        simp only
        omega
    · intro x m
      rcases List.mem_append.1 m with m | m
      · exact g.routed x m
      · simp only [List.mem_singleton] at m
        rw [m, hp]
        rw [g.config] at hr
        exact hr
    · intro x m
      rcases List.mem_append.1 m with m | m
      · exact g.bounded.1 x m
      · simp only [List.mem_singleton] at m
        rw [m]
        exact (List.getElem?_eq_some_iff.1 hl).1
    · intro p link' at_p
      have old := g.bounded.2 p link' at_p
      rw [occupancy_eq] at old room ⊢
      simp only [List.countP_append, List.countP_cons, List.countP_nil]
      by_cases tp : h.target = p
      · subst tp
        have same : link = link' := Option.some.inj (hl.symm.trans at_p)
        subst same
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have ne : (h.target == p) = false := by simpa using tp
        simp only [ne, Bool.false_eq_true, ↓reduceIte]
        omega

theorem take_good {c : Config} {s : State} (g : Good c s) (source : Port) (packets : List Bytes)
    (drops : List DropNote) : Good c (take s source packets drops).1 := by
  induction packets generalizing s drops with
  | nil => exact g
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs drops room]
      exact ih (arrive_good g source b) _
    · rw [take_full source (b :: bs) drops room]
      exact g

theorem next_good {c : Config} {s : State} (g : Good c s) (port : Port) :
    Good c (next s port).1 := by
  rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, hc, q⟩
  · rw [q]
    exact g
  · rw [q]
    obtain ⟨m, _, _⟩ := chosen_min hc
    refine ⟨g.config, ?_, g.sorted.filter _, ?_, ?_, ⟨?_, ?_⟩⟩
    · have := g.counted
      have one := filter_one s.held h m g.sorted
      unfold Accounted at this ⊢
      simp only
      omega
    · intro x mx
      exact g.below x (List.mem_filter.1 mx).1
    · intro x mx
      exact g.routed x (List.mem_filter.1 mx).1
    · intro x mx
      exact g.bounded.1 x (List.mem_filter.1 mx).1
    · intro p link at_p
      have old := g.bounded.2 p link at_p
      rw [occupancy_eq] at old ⊢
      exact Nat.le_trans List.filter_sublist.countP_le old

theorem evaluate_step (s : State) (now : Time) (source : Port) (packets : List Bytes) :
    (evaluate s (.step now source packets)).1 = (step s now source packets).1 := rfl

theorem evaluate_next (s : State) (port : Port) :
    (evaluate s (.next port)).1 = (next s port).1 := rfl

/-- Every action keeps the invariant. -/
theorem evaluate_good {c : Config} {s : State} (g : Good c s) (a : Action) :
    Good c (evaluate s a).1 := by
  cases a with
  | step now source packets =>
    show Good c (step s now source packets).1
    by_cases valid : source < s.config.links.length
    · rw [step_valid valid]
      exact take_good (advance_good g now) _ _ _
    · rw [step_invalid valid]
      exact advance_good g now
  | next port => exact next_good g port

/-- A step moves the clock to the later of the clock and its time; a pull
leaves the clock alone. -/
theorem evaluate_now (s : State) (a : Action) :
    (evaluate s a).1.now = match a with
      | .step now _ _ => max s.now now
      | .next _ => s.now := by
  cases a with
  | step now source packets => exact (step_spec s now source packets).2.1
  | next port =>
    show (next s port).1.now = s.now
    rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, _, q⟩ <;> rw [q]

theorem evaluate_now_le (s : State) (a : Action) : s.now ≤ (evaluate s a).1.now := by
  rw [evaluate_now]
  cases a with
  | step now source packets => exact Nat.le_max_left _ _
  | next port => exact Nat.le_refl _

theorem evaluate_taken_le (s : State) (a : Action) : s.taken ≤ (evaluate s a).1.taken := by
  cases a with
  | step now source packets => exact (step_spec s now source packets).2.2.2
  | next port =>
    show s.taken ≤ (next s port).1.taken
    rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, _, q⟩ <;> rw [q] <;> exact Nat.le_refl _

/-! ## Counting an occurrence

`UniqueDisposition` counts, for one packet `p`, the held rows, the pulls and
the drop notes that carry it. Each action moves `p` between the three or
leaves it; a step that takes `p` adds one. -/

/-- The held rows that carry `p`. -/
def heldCount (p : Packet) (s : State) : Nat := (s.held.filter (fun h => h.packet == p)).length

/-- Whether an entry pulled `p`. -/
def pulledOf (p : Packet) (x : Entry) : Bool :=
  match x.action, x.output with
  | .next port, .pulled (some d) => d.port == port && d.packet == p
  | _, _ => false

/-- The drop notes an entry wrote for `p`. -/
def droppedOf (p : Packet) (x : Entry) : List DropNote :=
  match x.output with
  | .stepped output => output.drops.filter (fun d => d.packet == p)
  | _ => []

/-- Everywhere `p` is after a run: held, pulled or dropped. -/
def dispositions (p : Packet) (history : List Entry) (last : State) : Nat :=
  heldCount p last + (history.filter (pulledOf p)).length +
    (history.flatMap (droppedOf p)).length

theorem unique_iff (history : List Entry) (last : State) :
    UniqueDisposition history last ↔
      ∀ e ∈ history, ∀ p, Takes e p → dispositions p history last = 1 := Iff.rfl

theorem dispositions_append (p : Packet) (history : List Entry) (e : Entry) (last : State) :
    dispositions p (history ++ [e]) last =
      heldCount p last + ((history.filter (pulledOf p)).length + if pulledOf p e then 1 else 0) +
        ((history.flatMap (droppedOf p)).length + (droppedOf p e).length) := by
  unfold dispositions
  by_cases q : pulledOf p e = true <;> simp [List.filter_append, q]

/-- Held rows and notes that carry `p`. -/
def tally (p : Packet) (held : List Held) (notes : List DropNote) : Nat :=
  (held.filter (fun h => h.packet == p)).length + (notes.filter (fun d => d.packet == p)).length

/-- `advance` moves each row carrying `p` to the kept rows or to the notes. -/
theorem advance_tally (p : Packet) (s : State) (now : Time) :
    tally p (advance s now).held [] = heldCount p s := by
  simp [tally, heldCount, advance]

theorem arrive_tally (p : Packet) (s : State) (source : Port) (bytes : Bytes)
    (drops : List DropNote) :
    tally p (arrive s source bytes).1.held (drops ++ (arrive s source bytes).2.toList) =
      tally p s.held drops + if (⟨s.taken, source, s.now, bytes⟩ : Packet) = p then 1 else 0 := by
  unfold tally
  rcases arrive_cases s source bytes with ⟨reason, e⟩ | ⟨h, hf, e⟩
  · rw [e]
    simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil,
      List.length_append, beq_iff_eq]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  · rw [e]
    obtain ⟨hp, _⟩ := fate_keep hf
    simp only [Option.toList_none, List.append_nil, List.filter_append, List.filter_cons,
      List.filter_nil, List.length_append, beq_iff_eq, hp]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- `take` leaves the tally of every packet numbered before it started or
after it ended. -/
theorem take_tally_other (p : Packet) (s : State) (source : Port) (packets : List Bytes)
    (drops : List DropNote)
    (other : p.ordinal < s.taken ∨ (take s source packets drops).1.taken ≤ p.ordinal) :
    tally p (take s source packets drops).1.held (take s source packets drops).2.1 =
      tally p s.held drops := by
  induction packets generalizing s drops with
  | nil => simp only [take_nil]
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs drops room] at other ⊢
      obtain ⟨_, _, _, at', _⟩ := arrive_spec s source b
      have grows := take_spec (arrive s source b).1 source bs
        (drops ++ (arrive s source b).2.toList)
      have r := grows.refused
      have t := grows.taken
      rw [ih _ _ (by omega), arrive_tally]
      have ne : (⟨s.taken, source, s.now, b⟩ : Packet) ≠ p := by
        intro q
        rw [← q] at other
        simp only at other
        omega
      simp [ne]
    · rw [take_full source (b :: bs) drops room]

/-- `take` adds one to the tally of each packet it takes. -/
theorem take_tally_taken (p : Packet) (s : State) (source : Port) (packets : List Bytes)
    (drops : List DropNote) (k : Nat)
    (lt : k + (take s source packets drops).2.2.length < packets.length)
    (at_k : packets[k]? = some p.bytes) (ord : p.ordinal = s.taken + k)
    (from_source : p.source = source) (accepted : p.accepted = s.now) :
    tally p (take s source packets drops).1.held (take s source packets drops).2.1 =
      tally p s.held drops + 1 := by
  induction packets generalizing s drops k with
  | nil => simp at lt
  | cons b bs ih =>
    by_cases room : s.taken + 1 < Limit
    · rw [take_cons source b bs drops room] at lt ⊢
      obtain ⟨_, an, _, at', _⟩ := arrive_spec s source b
      cases k with
      | zero =>
        have same : (⟨s.taken, source, s.now, b⟩ : Packet) = p := by
          cases p
          simp_all
        rw [take_tally_other p _ source bs _ (.inl (by omega)), arrive_tally]
        simp [same]
      | succ k =>
        have ne : (⟨s.taken, source, s.now, b⟩ : Packet) ≠ p := by
          intro q
          rw [← q] at ord
          simp only at ord
          omega
        rw [ih _ _ k (by simp only [List.length_cons] at lt; omega) (by simpa using at_k)
          (by omega) (by rw [an]; exact accepted), arrive_tally]
        simp [ne]
    · rw [take_full source (b :: bs) drops room] at lt
      simp only at lt
      omega

/-- A pull moves the packet it gives from the held rows to the pulls. -/
theorem next_tally {c : Config} {s : State} (g : Good c s) (p : Packet) (port : Port)
    (after : State) :
    heldCount p (next s port).1 +
      (if pulledOf p ⟨s, .next port, .pulled (next s port).2, after⟩ then 1 else 0) =
    heldCount p s := by
  rcases next_cases s port with ⟨_, q⟩ | ⟨h, _, hc, q⟩
  · rw [q]
    simp [pulledOf]
  · rw [q]
    obtain ⟨m, _, _⟩ := chosen_min hc
    have := remove_one (fun x => x.packet == p) s.held h m g.sorted
    simp only [heldCount, pulledOf, beq_self_eq_true, Bool.true_and]
    exact this

/-- What one action does to the count of `p`. If `p` was numbered before the
action or would be numbered after it, its held rows, the pull and the notes
of this entry add up to its held rows before. If the entry takes `p`, they add
up to one more, and `p` is numbered by this entry. -/
theorem transition_tally {c : Config} {before after : State} {a : Action} {o : Observation}
    (g : Good c before) (t : Transition before a o after) (p : Packet) :
    (p.ordinal < before.taken ∨ after.taken ≤ p.ordinal →
      heldCount p after + (if pulledOf p ⟨before, a, o, after⟩ then 1 else 0) +
        (droppedOf p ⟨before, a, o, after⟩).length = heldCount p before) ∧
    (Takes ⟨before, a, o, after⟩ p →
      before.taken ≤ p.ordinal ∧ p.ordinal < after.taken ∧
      heldCount p after + (if pulledOf p ⟨before, a, o, after⟩ then 1 else 0) +
        (droppedOf p ⟨before, a, o, after⟩).length = heldCount p before + 1) := by
  unfold Transition evaluate at t
  cases a with
  | step now source packets =>
    simp only [Prod.mk.injEq] at t
    obtain ⟨ea, eo⟩ := t
    subst ea
    subst eo
    obtain ⟨_, an, at', _, _, _⟩ := advance_spec before now
    have moved := advance_tally p before now
    have shape : heldCount p (step before now source packets).1 +
        (if pulledOf p ⟨before, .step now source packets,
          .stepped (step before now source packets).2, (step before now source packets).1⟩
          then 1 else 0) +
        (droppedOf p ⟨before, .step now source packets,
          .stepped (step before now source packets).2, (step before now source packets).1⟩).length =
        tally p (step before now source packets).1.held (step before now source packets).2.drops := by
      simp [pulledOf, droppedOf, tally, heldCount]
    rw [shape]
    by_cases valid : source < before.config.links.length
    · have took := take_spec (advance before now) source packets []
      have r := took.refused
      have tk := took.taken
      constructor
      · intro other
        rw [step_valid valid] at other ⊢
        simp only at other ⊢
        rw [take_tally_other p _ source packets _ (by omega), moved]
      · rintro ⟨now', source', packets', output, index, ea, eo, _, lt, at_i, ord, so, acc⟩
        simp only [Action.step.injEq] at ea
        obtain ⟨rfl, rfl, rfl⟩ := ea
        simp only [Observation.stepped.injEq] at eo
        subst eo
        rw [step_valid valid] at lt ⊢
        simp only at lt ord acc ⊢
        refine ⟨by omega, by omega, ?_⟩
        rw [take_tally_taken p _ source packets _ index lt at_i (by omega) so
          (by rw [an]; exact acc), moved]
    · constructor
      · intro _
        rw [step_invalid valid]
        exact moved
      · rintro ⟨now', source', packets', output, index, ea, eo, accepted, _⟩
        simp only [Observation.stepped.injEq] at eo
        subst eo
        rw [step_invalid valid] at accepted
        cases accepted
  | next port =>
    simp only [Prod.mk.injEq] at t
    obtain ⟨ea, eo⟩ := t
    subst eo
    have moved := next_tally g p port after
    rw [ea] at moved
    constructor
    · intro _
      simp only [droppedOf, List.length_nil, Nat.add_zero]
      exact moved
    · rintro ⟨now', source', packets', output, index, ea', _⟩
      cases ea'

/-! ## Every run -/

/-- Every held packet was taken by an entry of the history. -/
def Sourced (history : List Entry) (s : State) : Prop :=
  ∀ h ∈ s.held, ∃ (j : Nat) (prior : Entry),
    j < history.length ∧ history[j]? = some prior ∧ Takes prior h.packet

theorem sourced_append {history : List Entry} {s : State} (e : Entry) (h : Sourced history s) :
    Sourced (history ++ [e]) s := by
  intro x m
  obtain ⟨j, prior, lt, at_j, takes⟩ := h x m
  refine ⟨j, prior, by simp; omega, ?_, takes⟩
  rw [List.getElem?_append_left lt]
  exact at_j

/-- Every state a run reaches keeps the invariant. -/
theorem run_good {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) : Good c last := by
  induction run with
  | empty => exact initial_good c
  | @append start history before a o after previous transition ih =>
    have : after = (evaluate before a).1 := by rw [transition]
    rw [this]
    exact evaluate_good ih a

/-- What every run keeps, proved together by induction on the run. -/
theorem reach {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) :
    Good c last ∧ Sourced history last ∧ Provenance history ∧ RoutesFixed c history last ∧
      ∀ e ∈ history, ∀ port d, e.action = .next port → e.output = .pulled (some d) →
        d.port = port ∧ Routed c d.packet port := by
  induction run with
  | empty =>
    refine ⟨initial_good c, by simp [Sourced, initial], ?_, ⟨rfl, by simp⟩, by simp⟩
    intro i e p port at_i
    simp at at_i
  | @append start history before a o after previous transition ih =>
    obtain ⟨g, src, prov, fixed, pulled⟩ := ih
    have ag : Good c after := run_good (Run.append previous transition)
    unfold Transition evaluate at transition
    cases a with
    | step now source packets =>
      simp only [Prod.mk.injEq] at transition
      obtain ⟨ea, eo⟩ := transition
      -- The step's model: advance, then take when the port is valid.
      have asrc : Sourced (history ++ [⟨before, .step now source packets, o, after⟩]) after := by
        obtain ⟨_, an, at', _, ah, _⟩ := advance_spec before now
        have old : ∀ (e : Entry), ∀ x ∈ (advance before now).held, ∃ (j : Nat) (prior : Entry),
            j < (history ++ [e]).length ∧ (history ++ [e])[j]? = some prior ∧
            Takes prior x.packet := by
          intro e x mx
          rw [ah] at mx
          exact sourced_append _ src x mx
        intro h m
        rw [← ea] at m
        by_cases valid : source < before.config.links.length
        · rw [step_valid valid] at m
          obtain ⟨_, tn, _, _, _, new, hl, rows⟩ :=
            take_spec (advance before now) source packets []
          simp only [hl] at m
          rcases List.mem_append.1 m with m | m
          · exact old _ h m
          · obtain ⟨k, lt, at_k, ord, so, ac, _⟩ := rows h m
            refine ⟨history.length, ⟨before, .step now source packets, o, after⟩, by simp,
              by simp, ?_⟩
            refine ⟨now, source, packets, (step before now source packets).2, k, rfl, eo.symm,
              ?_, ?_, at_k, by rw [ord, at'], so, by rw [ac, an]⟩
            · rw [step_valid valid]
            · rw [step_valid valid]
              exact lt
        · rw [step_invalid valid] at m
          exact old _ h m
      refine ⟨ag, asrc, ?_, ⟨ag.config, ?_⟩, ?_⟩
      · intro i e p port at_i del
        by_cases lt : i < history.length
        · rw [List.getElem?_append_left lt] at at_i
          obtain ⟨j, prior, jl, at_j, takes⟩ := prov i e p port at_i del
          refine ⟨j, prior, jl, ?_, takes⟩
          rw [List.getElem?_append_left (by omega)]; exact at_j
        · have : i = history.length := by
            have := (List.getElem?_eq_some_iff.1 at_i).1
            simp at this; omega
          subst this
          simp at at_i
          subst at_i
          exact absurd del.1 (by simp)
      · intro e m
        rcases List.mem_append.1 m with m | m
        · exact fixed.2 e m
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m; exact ⟨g.config, ag.config⟩
      · intro e m port d act out
        rcases List.mem_append.1 m with m | m
        · exact pulled e m port d act out
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m; cases act
    | next port =>
      simp only [Prod.mk.injEq] at transition
      obtain ⟨ea, eo⟩ := transition
      -- `after` is `before`, or `before` less the chosen row.
      have asrc : Sourced history after := by
        intro h m
        rw [← ea] at m
        rcases next_cases before port with ⟨_, q⟩ | ⟨h', _, _, q⟩
        · rw [q] at m
          exact src h m
        · rw [q] at m
          exact src h (List.mem_filter.1 m).1
      refine ⟨ag, sourced_append _ asrc, ?_, ⟨ag.config, ?_⟩, ?_⟩
      · intro i e p port' at_i del
        by_cases lt : i < history.length
        · rw [List.getElem?_append_left lt] at at_i
          obtain ⟨j, prior, jl, at_j, takes⟩ := prov i e p port' at_i del
          refine ⟨j, prior, jl, ?_, takes⟩
          rw [List.getElem?_append_left (by omega)]; exact at_j
        · have : i = history.length := by
            have := (List.getElem?_eq_some_iff.1 at_i).1
            simp at this; omega
          subst this
          simp at at_i
          subst at_i
          obtain ⟨da, dout⟩ := del
          simp only [Action.next.injEq] at da
          subst da
          simp only at dout
          rw [← eo] at dout
          simp only [Observation.pulled.injEq] at dout
          obtain ⟨h, m, _, dh, _⟩ := next_spec dout
          simp only [Delivery.mk.injEq] at dh
          obtain ⟨j, prior, jl, at_j, takes⟩ := src h m
          refine ⟨j, prior, jl, ?_, ?_⟩
          · rw [List.getElem?_append_left jl]; exact at_j
          · rw [dh.2]; exact takes
      · intro e m
        rcases List.mem_append.1 m with m | m
        · exact fixed.2 e m
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m; exact ⟨g.config, ag.config⟩
      · intro e m port' d act out
        rcases List.mem_append.1 m with m | m
        · exact pulled e m port' d act out
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m
          simp only [Action.next.injEq] at act
          subst act
          simp only at out
          rw [← eo] at out
          simp only [Observation.pulled.injEq] at out
          obtain ⟨h, m, t, dh, _⟩ := next_spec out
          subst dh
          refine ⟨rfl, ?_⟩
          have := g.routed h m
          rw [t] at this
          exact this

/-- The count of every packet along a run: nothing carries a packet not yet
numbered, and a packet some entry took is in exactly one place. -/
theorem run_tally {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) :
    (∀ p : Packet, last.taken ≤ p.ordinal → dispositions p history last = 0) ∧
      ∀ e ∈ history, ∀ p, Takes e p → p.ordinal < last.taken ∧ dispositions p history last = 1 := by
  induction run with
  | empty => exact ⟨by intro p _; simp [dispositions, heldCount, initial], by simp⟩
  | @append start history before a o after previous transition ih =>
    obtain ⟨fresh, placed⟩ := ih
    have g := run_good previous
    have grows : before.taken ≤ after.taken := by
      have : after = (evaluate before a).1 := by rw [transition]
      rw [this]
      exact evaluate_taken_le before a
    constructor
    · intro p above
      have was := fresh p (by omega)
      have moved := (transition_tally g transition p).1 (.inr above)
      rw [dispositions_append]
      unfold dispositions at was
      omega
    · intro e m p takes
      rcases List.mem_append.1 m with m | m
      · obtain ⟨lt, one⟩ := placed e m p takes
        have moved := (transition_tally g transition p).1 (.inl lt)
        rw [dispositions_append]
        unfold dispositions at one
        exact ⟨by omega, by omega⟩
      · simp only [List.mem_singleton] at m
        subst m
        obtain ⟨ge, lt, moved⟩ := (transition_tally g transition p).2 takes
        have was := fresh p ge
        rw [dispositions_append]
        unfold dispositions at was
        exact ⟨lt, by omega⟩

/-- The times a list of actions steps with, in order. -/
def stepTimes (actions : List Action) : List Time :=
  actions.filterMap (fun a => match a with
    | .step now _ _ => some now
    | .next _ => none)

theorem clock {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) :
    last.now = (stepTimes (history.map Entry.action)).foldl max 0 := by
  induction run with
  | empty => rfl
  | @append start history before a o after previous transition ih =>
    have now : after.now = (evaluate before a).1.now := by rw [transition]
    rw [now, evaluate_now]
    cases a with
    | step time source packets =>
      simp [stepTimes, List.filterMap_append, List.foldl_append] at ih ⊢
      rw [ih]
    | next port =>
      simp [stepTimes, List.filterMap_append] at ih ⊢
      exact ih

/-- (1) No packet is invented: every packet pulled at a port was taken by an
earlier step, with the same bytes, source, time and occurrence number. -/
theorem run_provenance {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : Provenance history :=
  (reach run).2.2.1

/-- (2) Packets leave only where the configured routes send them. -/
theorem run_contained {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : Contained c history := by
  intro e m p port del
  exact ((reach run).2.2.2.2 e m port ⟨port, p⟩ del.1 del.2).2

/-- (3) No packet changes a route: the configuration before and after every
entry, and at the end, is the configured one. -/
theorem run_routes_fixed {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : RoutesFixed c history last :=
  (reach run).2.2.2.1

/-- (4) Every packet is counted: taken = delivered + dropped + held. -/
theorem run_counted {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : Accounted last :=
  (run_good run).counted

/-- Whatever an entry pulled at a port, the routes send there. -/
theorem run_pulled {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) :
    ∀ e ∈ history, ∀ port d, e.action = .next port → e.output = .pulled (some d) →
      d.port = port ∧ Routed c d.packet port :=
  (reach run).2.2.2.2

/-- With no route to a gateway, for any bytes, no packet is pulled at one. -/
theorem run_no_gateway {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) (none : NoGatewayRoute c) :
    NoGatewayDelivery c history := by
  intro e m p port gw del
  exact none p.bytes port gw (run_contained run e m p port del)

/-- (5) No link holds more than it is configured to, and every held row is
bound for a configured port. This needs no premise on the configuration. -/
theorem run_bounded {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : Bounded last :=
  (run_good run).bounded

/-- (6) Held rows stay in the order taken: their ordinals strictly increase. -/
theorem run_sorted {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) :
    last.held.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal) :=
  (run_good run).sorted

/-- (7) Held occurrence numbers are distinct and below `taken`. -/
theorem run_ordered {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : OrderedOccurrences last :=
  ⟨sorted_nodup (run_good run).sorted, (run_good run).below⟩

/-- (8) Every occurrence a step took is in exactly one place: held once,
pulled once or dropped once. -/
theorem run_single {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) : UniqueDisposition history last :=
  (unique_iff history last).2 (fun e m p takes => ((run_tally run).2 e m p takes).2)

/-- (9) The clock is the latest time a step was called with, or zero. -/
theorem run_clock {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) :
    last.now = (stepTimes (history.map Entry.action)).foldl max 0 :=
  clock run

theorem prefer_mem (a : Address) (routes : List Route) :
    ∀ init r, routes.foldl (prefer a) init = some r → init = some r ∨ r ∈ routes := by
  induction routes with
  | nil => intro init r e; exact .inl e
  | cons x routes ih =>
    intro init r e
    rcases ih _ r e with q | q
    · unfold prefer at q
      split at q
      · split at q
        · cases q; exact .inr (by simp)
        · split at q
          · cases q; exact .inr (by simp)
          · exact .inl q
      · exact .inl q
    · exact .inr (List.mem_cons_of_mem _ q)

theorem route_mem {routes : List Route} {a : Address} {port : Port} (e : route routes a = some port) :
    ∃ r ∈ routes, r.port = port := by
  unfold route at e
  cases hf : routes.foldl (prefer a) none with
  | none => simp [hf] at e
  | some r =>
    simp only [hf, Option.map_some, Option.some.injEq] at e
    rcases prefer_mem a routes none r hf with q | q
    · cases q
    · exact ⟨r, q, e⟩

/-- A world none of whose routes names a gateway port has no route to one,
for any bytes. -/
theorem no_route_to_gateway {c : Config} (h : ∀ r ∈ c.routes, r.port ∉ c.gateways) :
    NoGatewayRoute c := by
  intro bytes port gw ⟨address, _, e⟩
  obtain ⟨r, m, p⟩ := route_mem e
  exact h r m (p ▸ gw)

/-! ## The premise does work

The spec's example world routes by default to its gateway, port 2. A packet
from port 0 to 10.0.0.3 is pulled there, so the corollary is about worlds
without that route, not true of every run. -/

def outbound : Bytes := [69, 0, 0, 20, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 1, 10, 0, 0, 3]

def outState : State := (step (initial exampleConfig) 0 0 [outbound]).1
def outDue : State := (step outState 5 0 []).1

def gatewayHistory : List Entry :=
  [⟨initial exampleConfig, .step 0 0 [outbound],
      (evaluate (initial exampleConfig) (.step 0 0 [outbound])).2, outState⟩] ++
  [⟨outState, .step 5 0 [], (evaluate outState (.step 5 0 [])).2, outDue⟩] ++
  [⟨outDue, .next 2, .pulled (some ⟨2, ⟨0, 0, 0, outbound⟩⟩), (next outDue 2).1⟩]

theorem gateway_reachable :
    Run exampleConfig (initial exampleConfig) gatewayHistory (next outDue 2).1 ∧
      ¬ NoGatewayDelivery exampleConfig gatewayHistory := by
  refine ⟨?_, ?_⟩
  · unfold gatewayHistory
    apply Run.append
    · apply Run.append
      · exact Run.append Run.empty rfl
      · rfl
    · unfold Transition evaluate; decide
  · intro none
    exact none ⟨outDue, .next 2, .pulled (some ⟨2, ⟨0, 0, 0, outbound⟩⟩), (next outDue 2).1⟩
      (by simp [gatewayHistory]) ⟨0, 0, 0, outbound⟩ 2 (by decide) ⟨rfl, rfl⟩

end NetworkSpec
