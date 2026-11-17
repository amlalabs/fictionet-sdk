import NetworkSpec

/-! # Containment

Spec-only facts, importing no translation. Inside Lean a pure function cannot
reach the internet, so "nothing leaves" holds of every function and says
nothing. These theorems say where packets come out and why, for every run of
the network spec from its initial state, whatever bytes each port sends:

- `run_provenance`: no packet is invented. Every packet pulled at a port was
  taken, with the same bytes, source and occurrence number, by an earlier step.
- `run_contained`: a packet leaves only at the port the configured routes give
  for its outer destination (`Routed`).
- `run_routes_fixed`: no packet changes a route. The configuration before and
  after every entry, and at the end, is the configured one.
- `run_counted`: every packet is counted, taken = delivered + dropped + held.
- `run_no_gateway`, `run_no_gateway_ports`, `no_route_to_gateway`: in a world
  with no gateway port, or no route to one, no packet is ever pulled at a
  gateway. The bytes are arbitrary: malformed headers, IPv6 extension headers,
  source routes, fragments and ICMP redirects are all byte strings a port may
  send, and none of them moves a packet off its configured route.

`gateway_reachable` shows the corollary's premise does work: in the spec's
example world, which routes by default to its gateway, a run does pull a packet
at the gateway.

The second half lifts these to any implementation, from the refinement:
`trace_lift_of_refinement` builds the model run behind every execution from
`initialization`, `step_refines` and `next_refines`, and the `*_of_trace_lift`
theorems give `RequiredRefinement`'s `containment`, `no_gateway`,
`no_gateway_ports`, `routes_fixed`, `counted` and `provenance` from it. The
translated network gets them once its own `step_refines` and `next_refines`
are proved. The edge code that moves bytes between a gateway port and real
sockets is not translated; it is the trusted part (see `../README.md`).
-/

namespace NetContainment

open NetworkSpec

/-! ## Small facts -/

theorem foldl_inv {α β : Type} (f : β → α → β) (P : List α → β → Prop)
    (step : ∀ pre acc x, P pre acc → P (pre ++ [x]) (f acc x)) :
    ∀ (xs pre : List α) (acc : β), P pre acc → P (pre ++ xs) (xs.foldl f acc) := by
  intro xs
  induction xs with
  | nil => intro pre acc h; simpa using h
  | cons x xs ih =>
    intro pre acc h
    have := ih (pre ++ [x]) (f acc x) (step pre acc x h)
    simpa using this

theorem total_add (c : Counts) (r : DropReason) : (c.add r).total = c.total + 1 := by
  cases r <;> simp [Counts.add, Counts.total] <;> omega

/-- The occurrence a held row carries and where it goes. -/
def key (h : Held) : Packet × Port := (h.packet, h.target)

def ordinal (h : Held) : Nat := h.packet.ordinal

theorem map_ordinal (l : List Held) : l.map ordinal = (l.map key).map (fun k => k.1.ordinal) := by
  simp [List.map_map, ordinal, key, Function.comp_def]

theorem key_mem {l : List Held} {h : Held} (m : key h ∈ l.map key) :
    ∃ h' ∈ l, h'.packet = h.packet ∧ h'.target = h.target := by
  obtain ⟨h', m', e⟩ := List.mem_map.1 m
  simp only [key, Prod.mk.injEq] at e
  exact ⟨h', m', e.1, e.2⟩

/-- Removing every row with a held row's ordinal removes that row alone when
ordinals are distinct. -/
theorem filter_one (l : List Held) (h : Held) (m : h ∈ l) (d : (l.map ordinal).Nodup) :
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
          exact d.1 (List.mem_map.2 ⟨y, my, by simp [ordinal, q]⟩)
        simp [← e, this]
      simp [e, keep]
    · have m' : h ∈ l := by
        rcases List.mem_cons.1 m with q | q
        · subst q; exact absurd rfl e
        · exact q
      simp [e, ih m' d.2]

/-! ## The invariant of a reachable state -/

/-- What every state a run reaches keeps. -/
structure Good (c : Config) (s : State) : Prop where
  config : s.config = c
  counted : Accounted s
  distinct : (s.held.map ordinal).Nodup
  below : ∀ h ∈ s.held, h.packet.ordinal < s.taken
  routed : ∀ h ∈ s.held, Routed c h.packet h.target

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

/-- A good state whose held rows only shrink, as keys, stays good. -/
theorem good_sub {c : Config} {s t : State} (g : Good c s)
    (sub : (t.held.map key).Sublist (s.held.map key))
    (config : t.config = c) (taken : s.taken ≤ t.taken) (counted : Accounted t) : Good c t := by
  refine ⟨config, counted, ?_, ?_, ?_⟩
  · rw [map_ordinal]
    have := g.distinct
    rw [map_ordinal] at this
    exact this.sublist (sub.map _)
  · intro h m
    obtain ⟨h', m', p, _⟩ := key_mem (sub.subset (List.mem_map_of_mem m))
    have := g.below h' m'
    rw [p] at this
    omega
  · intro h m
    obtain ⟨h', m', p, q⟩ := key_mem (sub.subset (List.mem_map_of_mem m))
    have := g.routed h' m'
    rw [p, q] at this
    exact this

theorem sourced_sub {history : List Entry} {s t : State} (h : Sourced history s)
    (sub : (t.held.map key).Sublist (s.held.map key)) : Sourced history t := by
  intro x m
  obtain ⟨x', m', p, _⟩ := key_mem (sub.subset (List.mem_map_of_mem m))
  rw [← p]
  exact h x' m'

/-! ## Advancing time -/

theorem release_key {c : Config} {now : Time} {h h' : Held} (r : release c now h = .keep h') :
    key h' = key h := by
  unfold release at r
  split at r
  · cases r; rfl
  · split at r
    · cases r
    · cases r; rfl
    · cases r; rfl

theorem advance_fold (c : Config) (now : Time) (init : State × List DropNote) (held : List Held) :
    let r := held.foldl (fun (acc : State × List DropNote) h =>
      match release c now h with
      | .keep h => ({ acc.1 with held := acc.1.held ++ [h] }, acc.2)
      | .drop reason =>
          ({ acc.1 with drops := acc.1.drops.add reason }, acc.2 ++ [⟨h.packet, reason⟩])) init
    r.1.config = init.1.config ∧ r.1.now = init.1.now ∧ r.1.taken = init.1.taken ∧
      r.1.delivered = init.1.delivered ∧
      (r.1.held.map key).Sublist (init.1.held.map key ++ held.map key) ∧
      r.1.held.length + r.1.drops.total = init.1.held.length + init.1.drops.total + held.length := by
  intro r
  have := foldl_inv (fun (acc : State × List DropNote) h =>
      match release c now h with
      | .keep h => ({ acc.1 with held := acc.1.held ++ [h] }, acc.2)
      | .drop reason =>
          ({ acc.1 with drops := acc.1.drops.add reason }, acc.2 ++ [⟨h.packet, reason⟩]))
    (fun pre (acc : State × List DropNote) =>
      acc.1.config = init.1.config ∧ acc.1.now = init.1.now ∧ acc.1.taken = init.1.taken ∧
      acc.1.delivered = init.1.delivered ∧
      (acc.1.held.map key).Sublist (init.1.held.map key ++ pre.map key) ∧
      acc.1.held.length + acc.1.drops.total = init.1.held.length + init.1.drops.total + pre.length)
    (by
      intro pre acc x ⟨c1, n1, t1, d1, s1, a1⟩
      dsimp only
      split
      · rename_i h' hr
        refine ⟨c1, n1, t1, d1, ?_, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil, release_key hr, ← List.append_assoc]
          exact s1.append (List.Sublist.refl _)
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
      · rename_i reason _
        refine ⟨c1, n1, t1, d1, ?_, ?_⟩
        · simp only [List.map_append, ← List.append_assoc]
          exact s1.trans (List.sublist_append_left _ _)
        · simp only [List.length_append, List.length_cons, List.length_nil, total_add]
          omega)
    held [] init ⟨rfl, rfl, rfl, rfl, by simp, by simp⟩
  simpa using this

theorem advance_spec (s : State) (now : Time) :
    (advance s now).1.config = s.config ∧ (advance s now).1.now = max s.now now ∧
      (advance s now).1.taken = s.taken ∧ (advance s now).1.delivered = s.delivered ∧
      ((advance s now).1.held.map key).Sublist (s.held.map key) ∧
      (advance s now).1.held.length + (advance s now).1.drops.total =
        s.held.length + s.drops.total := by
  have := advance_fold s.config (max s.now now) ({ s with now := max s.now now, held := [] }, []) s.held
  simp only [List.map_nil, List.nil_append, List.length_nil, Nat.zero_add] at this
  obtain ⟨c1, n1, t1, d1, s1, a1⟩ := this
  refine ⟨c1, n1, t1, d1, s1, ?_⟩
  have a2 : (advance s now).1.held.length + (advance s now).1.drops.total =
      s.drops.total + s.held.length := a1
  omega

theorem advance_good {c : Config} {s : State} (g : Good c s) (now : Time) : Good c (advance s now).1 := by
  obtain ⟨c1, _, t1, d1, s1, a1⟩ := advance_spec s now
  refine good_sub g s1 (c1.trans g.config) (by omega) ?_
  have := g.counted
  unfold Accounted at this ⊢
  omega

/-! ## Taking packets -/

theorem fate_keep {s : State} {p : Packet} {h : Held} (hf : fate s p = .keep h) :
    h.packet = p ∧ Routed s.config p h.target := by
  unfold fate at hf
  split at hf
  · cases hf
  · rename_i address hd
    split at hf
    · cases hf
    · rename_i target hr
      split at hf
      · split at hf
        · cases hf
        · split at hf
          · cases hf
          · cases hf; exact ⟨rfl, address, hd, hr⟩
      · cases hf

/-- What a partial `take` keeps: `pre` are the packets seen so far, `rf` the
ones refused. Each held row is an earlier one or a packet `pre` gave at the
index its ordinal names. -/
def TakeInv (c : Config) (s0 : State) (source : Port) (pre : List Bytes)
    (acc : State × List DropNote × List Bytes) : Prop :=
  Good c acc.1 ∧ acc.1.now = s0.now ∧ acc.1.delivered = s0.delivered ∧
    acc.2.2.length ≤ pre.length ∧ acc.1.taken = s0.taken + (pre.length - acc.2.2.length) ∧
    (acc.2.2 ≠ [] → Limit ≤ acc.1.taken + 1) ∧
    ∀ h ∈ acc.1.held, h ∈ s0.held ∨ ∃ k, k < pre.length - acc.2.2.length ∧
      pre[k]? = some h.packet.bytes ∧ h.packet.ordinal = s0.taken + k ∧
      h.packet.source = source ∧ h.packet.accepted = s0.now

theorem take_step (c : Config) (s0 : State) (source : Port) (pre : List Bytes)
    (acc : State × List DropNote × List Bytes) (x : Bytes) (inv : TakeInv c s0 source pre acc) :
    TakeInv c s0 source (pre ++ [x])
      ((fun (acc : State × List DropNote × List Bytes) bytes =>
        if acc.1.taken + 1 < Limit then
          let taken := arrive acc.1 source bytes
          (taken.1, acc.2.1 ++ taken.2.toList, acc.2.2)
        else (acc.1, acc.2.1, acc.2.2 ++ [bytes])) acc x) := by
  obtain ⟨st, ds, rf⟩ := acc
  obtain ⟨g, now, del, rl, tk, full, rows⟩ := inv
  dsimp only at g now del rl tk full rows
  unfold TakeInv
  dsimp only
  by_cases room : st.taken + 1 < Limit
  · simp only [room, ↓reduceIte]
    have rf0 : rf = [] := by
      cases rf with
      | nil => rfl
      | cons y ys => exact absurd (full (by simp)) (by omega)
    subst rf0
    simp only [List.length_nil, Nat.sub_zero] at tk rows
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.sub_zero]
    unfold arrive
    dsimp only
    split
    · rename_i reason _
      refine ⟨⟨g.config, ?_, g.distinct, ?_, g.routed⟩, now, del, by simp, by simp [tk]; omega,
        by simp, ?_⟩
      · have := g.counted
        unfold Accounted at this ⊢
        simp only [total_add]
        omega
      · intro h m; have := g.below h m; simp only; omega
      · intro h m
        rcases rows h m with old | ⟨k, lt, at_k, o, so, ac⟩
        · exact .inl old
        · refine .inr ⟨k, by omega, ?_, o, so, ac⟩
          rw [List.getElem?_append_left lt]; exact at_k
    · rename_i h' hf
      obtain ⟨hp, hr⟩ := fate_keep hf
      refine ⟨⟨g.config, ?_, ?_, ?_, ?_⟩, now, del, by simp, by simp [tk]; omega, by simp, ?_⟩
      · have := g.counted
        unfold Accounted at this ⊢
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨g.distinct, by simp, ?_⟩
        intro a ma b mb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mb
        obtain ⟨y, my, ey⟩ := List.mem_map.1 ma
        have := g.below y my
        subst mb
        simp only [ordinal] at ey
        rw [← ey]
        simp only [ordinal, hp]
        omega
      · intro h m
        rcases List.mem_append.1 m with m | m
        · have := g.below h m; simp only; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m; rw [hp]; simp only; omega
      · intro h m
        rcases List.mem_append.1 m with m | m
        · exact g.routed h m
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m; rw [hp]; rw [g.config] at hr; exact hr
      · intro h m
        rcases List.mem_append.1 m with m | m
        · rcases rows h m with old | ⟨k, lt, at_k, o, so, ac⟩
          · exact .inl old
          · refine .inr ⟨k, by omega, ?_, o, so, ac⟩
            rw [List.getElem?_append_left lt]; exact at_k
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m
          refine .inr ⟨pre.length, by omega, by simp [hp], ?_, by simp [hp], by simp [hp, now]⟩
          rw [hp]; simp only; omega
  · simp only [room, ↓reduceIte]
    simp only [List.length_append, List.length_cons, List.length_nil]
    refine ⟨g, now, del, by omega, by omega, fun _ => by omega, ?_⟩
    intro h m
    rcases rows h m with old | ⟨k, lt, at_k, o, so, ac⟩
    · exact .inl old
    · refine .inr ⟨k, by omega, ?_, o, so, ac⟩
      rw [List.getElem?_append_left (by omega)]; exact at_k

theorem take_spec {c : Config} {s0 : State} (g : Good c s0) (source : Port) (packets : List Bytes)
    (drops : List DropNote) :
    TakeInv c s0 source packets (take s0 source packets drops) := by
  have := foldl_inv _ (TakeInv c s0 source) (take_step c s0 source) packets [] (s0, drops, [])
    ⟨g, rfl, rfl, by simp, by simp, by simp, fun h m => .inl m⟩
  simpa [take] using this

/-! ## Pulling a packet -/

theorem chosen_fold :
    ∀ (l : List Held) (init : Option Held) (h : Held),
      l.foldl (fun best h =>
        match best with
        | none => some h
        | some old => if earlier h old then some h else best) init = some h →
      init = some h ∨ h ∈ l := by
  intro l
  induction l with
  | nil => intro init h e; exact .inl e
  | cons x l ih =>
    intro init h e
    rcases ih _ h e with q | q
    · cases init with
      | none => simp at q; exact .inr (by simp [q])
      | some old =>
        dsimp only at q
        split at q
        · cases q; exact .inr (by simp)
        · exact .inl q
    · exact .inr (List.mem_cons_of_mem _ q)

theorem chosen_spec {s : State} {port : Port} {h : Held} (e : chosen s port = some h) :
    h ∈ s.held ∧ h.target = port := by
  unfold chosen at e
  rcases chosen_fold _ none h e with q | q
  · cases q
  · obtain ⟨m, r⟩ := List.mem_filter.1 q
    unfold ready at r
    simp only [Bool.and_eq_true, beq_iff_eq] at r
    exact ⟨m, r.1⟩

theorem next_spec {s : State} {port : Port} {d : Delivery} (e : (next s port).2 = some d) :
    ∃ h ∈ s.held, h.target = port ∧ d = ⟨port, h.packet⟩ ∧
      (next s port).1 = { s with
        held := s.held.filter (fun x => x.packet.ordinal != h.packet.ordinal)
        delivered := s.delivered + 1 } := by
  unfold next at e ⊢
  split at e
  · rename_i lt
    split at e
    · cases e
    · rename_i h hc
      cases e
      obtain ⟨m, t⟩ := chosen_spec hc
      refine ⟨h, m, t, rfl, ?_⟩
      simp [lt]
  · cases e

theorem next_none {s : State} {port : Port} (e : (next s port).2 = none) : (next s port).1 = s := by
  unfold next at e ⊢
  split
  · split
    · rfl
    · rename_i h hc
      simp [*] at e
  · rfl

/-! ## Every run -/

/-- What every run keeps, proved together by induction on the run. -/
theorem reach {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) :
    Good c last ∧ Sourced history last ∧ Provenance history ∧ RoutesFixed c history last ∧
      ∀ e ∈ history, ∀ port d, e.action = .next port → e.output = .pulled (some d) →
        d.port = port ∧ Routed c d.packet port := by
  induction run with
  | empty =>
    refine ⟨⟨rfl, by simp [Accounted, initial, Counts.total], by simp [initial], by simp [initial],
      by simp [initial]⟩, by simp [Sourced, initial], ?_, ⟨rfl, by simp⟩, by simp⟩
    intro i e p port at_i
    simp at at_i
  | @append start history before a o after previous transition ih =>
    obtain ⟨g, src, prov, fixed, pulled⟩ := ih
    unfold Transition evaluate at transition
    cases a with
    | step now source packets =>
      simp only [Prod.mk.injEq] at transition
      obtain ⟨ea, eo⟩ := transition
      -- The step's model: advance, then take when the port is valid.
      have mg := advance_good g now
      obtain ⟨_, mn, mt, md, ms, _⟩ := advance_spec before now
      have after_good_sourced : Good c after ∧
          Sourced (history ++ [⟨before, .step now source packets, o, after⟩]) after := by
        by_cases valid : source < before.config.links.length
        · simp only [step, valid, ite_true] at ea eo
          obtain ⟨tg, tn, td, rl, tk, _, rows⟩ :=
            take_spec mg source packets (advance before now).2
          subst ea
          subst eo
          refine ⟨tg, ?_⟩
          intro h m
          rcases rows h m with old | ⟨k, lt, at_k, ord, so, ac⟩
          · exact sourced_append _ (sourced_sub src ms) h old
          · refine ⟨history.length, ⟨before, .step now source packets,
              .stepped ⟨true, (take (advance before now).1 source packets (advance before now).2).2.1,
                (take (advance before now).1 source packets (advance before now).2).2.2,
                wake (take (advance before now).1 source packets (advance before now).2).1⟩,
              (take (advance before now).1 source packets (advance before now).2).1⟩,
              by simp, by simp, ?_⟩
            refine ⟨now, source, packets, _, k, rfl, rfl, rfl, ?_, at_k, ?_, so, ?_⟩
            · simp only; omega
            · rw [ord, mt]
            · rw [ac, mn]
        · simp only [step, valid, ite_false] at ea
          subst ea
          exact ⟨mg, sourced_append _ (sourced_sub src ms)⟩
      obtain ⟨ag, asrc⟩ := after_good_sourced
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
      -- `after` is `before`, or `before` less the chosen row with one more delivery.
      have step_good : Good c after ∧ Sourced history after := by
        cases hn : (next before port).2 with
        | none =>
          rw [← ea, next_none hn]
          exact ⟨g, src⟩
        | some d =>
          obtain ⟨h, m, _, _, e1⟩ := next_spec hn
          rw [← ea, e1]
          have sub : ((before.held.filter (fun x => x.packet.ordinal != h.packet.ordinal)).map key).Sublist
              (before.held.map key) := List.Sublist.map _ List.filter_sublist
          refine ⟨good_sub g sub g.config (by simp) ?_, sourced_sub src sub⟩
          have := g.counted
          have one := filter_one before.held h m g.distinct
          unfold Accounted at this ⊢
          simp only
          omega
      obtain ⟨ag, asrc⟩ := step_good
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
  (reach run).1.counted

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

/-- With no gateway port, no packet is pulled at one. -/
theorem run_no_gateway_ports {c : Config} {history : List Entry} {last : State}
    (_run : Run c (initial c) history last) (empty : c.gateways = []) :
    NoGatewayDelivery c history := by
  intro e _ p port gw _
  rw [empty] at gw
  cases gw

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

/-! ## From the refinement to any implementation -/

/-- The model run behind every execution, built from the refinement's
`initialization`, `step_refines` and `next_refines`. -/
theorem trace_lift_of_refinement (i : Implementation)
    (initialization : ∀ c, c.Valid → ∃ s, i.create c = some s ∧ Represents i s (initial c))
    (step_refines : ∀ c s history model now source packets after output,
      c.Valid → Execution i c s history → Matches i c s history model →
      i.step s now source packets = some (after, output) →
      Represents i after (step model now source (packets.map i.bytes)).1 ∧
      i.stepResult output = (step model now source (packets.map i.bytes)).2.erase)
    (next_refines : ∀ c s history model port after output,
      c.Valid → Execution i c s history → Matches i c s history model →
      i.next s port = some (after, output) →
      Represents i after (next model port).1 ∧
      i.nextResult output = ((next model port).2.map (fun d => d.packet.bytes))) :
    ∀ c s history, c.Valid → Execution i c s history → ∃ model, Matches i c s history model := by
  intro c s history valid exec
  induction exec with
  | @initial s created =>
    obtain ⟨s', created', rep⟩ := initialization c valid
    rw [created] at created'
    cases created'
    exact ⟨initial c, [], Run.empty, rfl, rep⟩
  | @call s history call after output exec' invoked ih =>
    obtain ⟨model, mh, run, erased, rep⟩ := ih
    have m : Matches i c s history model := ⟨mh, run, erased, rep⟩
    cases call with
    | step now source packets =>
      simp only [invoke, Option.map_eq_some_iff] at invoked
      obtain ⟨r, stepped, er⟩ := invoked
      obtain ⟨rep', out⟩ := step_refines c s history model now source packets r.1 r.2 valid exec' m
        (by rw [stepped])
      simp only [Prod.mk.injEq] at er
      obtain ⟨e1, e2⟩ := er
      refine ⟨(step model now source (packets.map i.bytes)).1,
        mh ++ [⟨model, .step now source (packets.map i.bytes),
          .stepped (step model now source (packets.map i.bytes)).2,
          (step model now source (packets.map i.bytes)).1⟩],
        Run.append run rfl, ?_, e1 ▸ rep'⟩
      rw [List.map_append, erased, ← e2, out]
      rfl
    | next port =>
      simp only [invoke, Option.map_eq_some_iff] at invoked
      obtain ⟨r, pulled, er⟩ := invoked
      obtain ⟨rep', out⟩ := next_refines c s history model port r.1 r.2 valid exec' m
        (by rw [pulled])
      simp only [Prod.mk.injEq] at er
      obtain ⟨e1, e2⟩ := er
      refine ⟨(next model port).1,
        mh ++ [⟨model, .next port, .pulled (next model port).2, (next model port).1⟩],
        Run.append run rfl, ?_, e1 ▸ rep'⟩
      rw [List.map_append, erased, ← e2, out]
      rfl

/-- The model run behind an execution, as the trace lift gives it. -/
abbrev TraceLift (i : Implementation) : Prop :=
  ∀ c s history, c.Valid → Execution i c s history → ∃ model, Matches i c s history model

theorem visible_contained {c : Config} {mh : List Entry} {model : State}
    (run : Run c (initial c) mh model) : VisibleContained c (mh.map Entry.erase) := by
  intro e m bytes port act out
  obtain ⟨e', m', rfl⟩ := List.mem_map.1 m
  simp only [Entry.erase] at act out
  cases ho : e'.output with
  | stepped o => rw [ho] at out; cases out
  | pulled o =>
    rw [ho] at out
    cases o with
    | none => cases out
    | some d =>
      simp only [Observation.erase, VisibleObservation.pulled.injEq, Option.map_some,
        Option.some.injEq] at out
      obtain ⟨_, r⟩ := run_pulled run e' m' port d act ho
      rw [← out]
      exact r

/-- `RequiredRefinement.containment` from the trace lift. -/
theorem containment_of_trace_lift {i : Implementation} (lift : TraceLift i) :
    ∀ c s history, c.Valid → Execution i c s history → VisibleContained c history := by
  intro c s history valid exec
  obtain ⟨_, mh, run, erased, _⟩ := lift c s history valid exec
  rw [← erased]
  exact visible_contained run

/-- `RequiredRefinement.no_gateway` from the trace lift: with no route to a
gateway, for any bytes the ports send, nothing is pulled at one. -/
theorem no_gateway_of_trace_lift {i : Implementation} (lift : TraceLift i) :
    ∀ c s history, c.Valid → Execution i c s history →
      NoGatewayRoute c → VisibleNoGatewayDelivery c history := by
  intro c s history valid exec none e m bytes port gw act out
  exact none bytes port gw (containment_of_trace_lift lift c s history valid exec e m bytes port act out)

/-- `RequiredRefinement.no_gateway_ports` from the trace lift. -/
theorem no_gateway_ports_of_trace_lift {i : Implementation} (_lift : TraceLift i) :
    ∀ c s history, c.Valid → Execution i c s history →
      c.gateways = [] → VisibleNoGatewayDelivery c history := by
  intro c s history _ _ empty e _ bytes port gw
  rw [empty] at gw
  cases gw

/-- `RequiredRefinement.routes_fixed` from the trace lift. -/
theorem routes_fixed_of_trace_lift {i : Implementation} (lift : TraceLift i) :
    ∀ c s history, c.Valid → Execution i c s history →
      (i.view s).config.Same c ∧ Explains i c s history (RoutesFixed c) := by
  intro c s history valid exec
  obtain ⟨model, mh, run, erased, rep⟩ := lift c s history valid exec
  have fixed := run_routes_fixed run
  refine ⟨?_, mh, model, run, erased, rep, fixed⟩
  rw [← fixed.1]
  exact rep.1

/-- `RequiredRefinement.counted` from the trace lift. -/
theorem counted_of_trace_lift {i : Implementation} (lift : TraceLift i) :
    ∀ c s history, c.Valid → Execution i c s history →
      (i.view s).taken = (i.view s).delivered + (i.view s).drops.total + (i.view s).held.length := by
  intro c s history valid exec
  obtain ⟨model, mh, run, _, rep⟩ := lift c s history valid exec
  obtain ⟨_, _, held, taken, delivered, drops⟩ := rep
  have := run_counted run
  unfold Accounted at this
  rw [taken, delivered, drops, held.length_eq, List.length_map]
  exact this

/-- `RequiredRefinement.provenance` from the trace lift. -/
theorem provenance_of_trace_lift {i : Implementation} (lift : TraceLift i) :
    ∀ c s history, c.Valid → Execution i c s history →
      Explains i c s history (fun trace _ => Provenance trace) := by
  intro c s history valid exec
  obtain ⟨model, mh, run, erased, rep⟩ := lift c s history valid exec
  exact ⟨mh, model, run, erased, rep, run_provenance run⟩

#print axioms run_provenance
#print axioms run_contained
#print axioms run_routes_fixed
#print axioms run_counted
#print axioms run_no_gateway
#print axioms run_no_gateway_ports
#print axioms no_route_to_gateway
#print axioms gateway_reachable
#print axioms trace_lift_of_refinement
#print axioms containment_of_trace_lift
#print axioms no_gateway_of_trace_lift
#print axioms no_gateway_ports_of_trace_lift
#print axioms routes_fixed_of_trace_lift
#print axioms counted_of_trace_lift
#print axioms provenance_of_trace_lift

end NetContainment
