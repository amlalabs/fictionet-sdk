module
public import AddressesRoutes
@[expose] public section

/-!
# A model that meets every implementation obligation

A plain Lean model of the shared address and route piece. It imports no
translation. `model capacity` instantiates `Operations` with a list-backed
route table of the given capacity, an aggregate guard over that same table,
and the address helpers computed from the spec's own definitions. The final
theorem `model_satisfies` proves `ImplementationObligations capacity
(model capacity)` for every capacity and every input the obligations
quantify over, so the obligations do not conflict.

The runs at the end show the model is not vacuous: it stores routes, picks
the longest match (RFC 4632 5.1), refuses a full table, discards an aggregate
hole (RFC 4632 5.2), sends and refuses IPv4 broadcasts by the RFC 1122 3.3.6
send form, and delivers IPv6 traffic (RFC 4291 2.8).
-/

namespace AddressesRoutes.Satisfiable

/-- RFC 4632 5.1: the most specific matching row. Of equally specific rows
the earlier one wins, which is one of the permitted tie choices. -/
def best {α : Type} : List (Route α) → Address → Option (Route α)
  | [], _ => none
  | r :: rs, d =>
      match best rs d with
      | none => if contains r.destinationPrefix d then some r else none
      | some o =>
          if contains r.destinationPrefix d &&
              decide (o.destinationPrefix.length.val ≤ r.destinationPrefix.length.val)
          then some r else some o

theorem best_longest {α : Type} (rows : List (Route α)) (d : Address) :
    LongestMatch rows d (best rows d) := by
  induction rows with
  | nil => simp [best, LongestMatch]
  | cons r rs ih =>
      cases h : best rs d with
      | none =>
          simp only [h] at ih
          by_cases hc : contains r.destinationPrefix d = true
          · simp only [best, h, hc, ite_true]
            refine ⟨List.mem_cons_self, hc, ?_⟩
            intro other hother hcontains
            rcases List.mem_cons.mp hother with rfl | hrest
            · exact Nat.le_refl _
            · rw [ih other hrest] at hcontains
              cases hcontains
          · simp only [best, h, hc]
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · simpa using hc
            · exact ih x hrest
      | some o =>
          simp only [h] at ih
          obtain ⟨omem, ocontains, omax⟩ := ih
          by_cases hc : contains r.destinationPrefix d = true ∧
              o.destinationPrefix.length.val ≤ r.destinationPrefix.length.val
          · have hb : (contains r.destinationPrefix d &&
                decide (o.destinationPrefix.length.val ≤
                  r.destinationPrefix.length.val)) = true := by
              simp [hc.1, hc.2]
            simp only [best, h, hb, ite_true]
            refine ⟨List.mem_cons_self, hc.1, ?_⟩
            intro other hother hcontains
            rcases List.mem_cons.mp hother with rfl | hrest
            · exact Nat.le_refl _
            · exact Nat.le_trans (omax other hrest hcontains) hc.2
          · have hb : (contains r.destinationPrefix d &&
                decide (o.destinationPrefix.length.val ≤
                  r.destinationPrefix.length.val)) = false := by
              cases hr : contains r.destinationPrefix d
              · rfl
              · have : ¬ o.destinationPrefix.length.val ≤
                    r.destinationPrefix.length.val := fun hle => hc ⟨hr, hle⟩
                simp [this]
            simp only [best, h, hb]
            refine ⟨List.mem_cons_of_mem r omem, ocontains, ?_⟩
            intro other hother hcontains
            rcases List.mem_cons.mp hother with rfl | hrest
            · exact Nat.le_of_lt (Nat.lt_of_not_le fun hle => hc ⟨hcontains, hle⟩)
            · exact omax other hrest hcontains

/-- The model's state: the declared aggregates and the table rows. -/
abbrev State (α : Type) := List Prefix × List (Route α)

/-- A fixed-capacity route table over a list. -/
def table {α : Type} (capacity : Nat) : RouteOperations (State α) α where
  create := .ok ([], [])
  rows s := s.2
  lookup s d := .ok (best s.2 d)
  insert s row :=
    if s.2.length < capacity then .ok (true, (s.1, s.2 ++ [row])) else .ok (false, s)
  erase s index := .ok (s.1, eraseRow s.2 index)

/-- RFC 4632 5.1 rule 2: the guard drops a forwarding result that would leave
a declared aggregate through a less specific route. -/
def aggregates {α : Type} [DecidableEq α] (capacity : Nat) :
    AggregateOperations (table (α := α) capacity) where
  configure generated rows :=
    .ok (if rows.length ≤ capacity then some (generated, rows) else none)
  generated s := s.1
  replace s rows :=
    if rows.length ≤ capacity then .ok (true, (s.1, rows)) else .ok (false, s)
  lookup s d :=
    let selected := best s.2 d
    .ok (if ∀ p ∈ s.1, AggregateSafe p d selected then selected else none)

/-- The model of every operation. -/
def model {α : Type} [DecidableEq α] (capacity : Nat) : Operations (State α) α where
  toRouteOperations := table capacity
  aggregateRoutes := aggregates capacity
  decode ipv6 bytes := .ok (decodeAddress ipv6 bytes)
  make address length := .ok (makePrefix address length)
  containment p address := .ok (contains p address)
  addressClass address := .ok (classify address)
  send4 host initializing outside linkBroadcast source destination :=
    .ok (decide (MaySend4 host initializing outside linkBroadcast source destination))
  receive4 host external source destination :=
    .ok (decide (Destined4 host external destination ∧
      broadcastSource4 host source = false ∧ classify (.v4 source) ≠ .multicast ∧
      (external = true → classify (.v4 source) ≠ .loopback)))
  direct4 source destination := .ok (MustSendDirect4 source destination)
  forward4 source destination := .ok (decide (MayForward4 source destination))
  assign6 physical address := .ok (decide (Assignable6 physical address))
  routing6 address := .ok (decide (RoutingAddress6 address))
  multicastAssignment6 address := .ok (decide (MulticastAssignment6 address))
  solicited6 address := .ok (solicitedNode6 address)
  send6 node outside source destination :=
    .ok (decide (MaySend6 node outside source destination))
  valid6 node := .ok (decide (Node6Valid node))
  required6 node iface address := .ok (decide (Required6 node iface address))
  receive6 node iface external _ destination :=
    .ok (decide (Destined6 node iface external destination))
  forward6 regions ingress egress source destination :=
    .ok (decide (MayForward6 regions ingress egress source destination))

theorem eraseRow_length_le {α : Type} (rows : List (Route α)) (index : Nat) :
    (eraseRow rows index).length ≤ rows.length := by
  simp only [eraseRow, List.length_append, List.length_take, List.length_drop]
  omega

theorem table_obligations {α : Type} (capacity : Nat) :
    RouteObligations capacity (table (α := α) capacity) where
  initialized := ⟨([], []), rfl, rfl⟩
  bounded := by
    intro s reachable
    induction reachable with
    | create s h =>
        cases h
        exact Nat.zero_le _
    | insert s row success next _ h ih =>
        simp only [table] at h ih ⊢
        by_cases hc : s.2.length < capacity
        · simp only [hc, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · simp only [hc, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ih
    | erase s index next _ h ih =>
        simp only [table, Except.ok.injEq] at h ih ⊢
        subst h
        exact Nat.le_trans (eraseRow_length_le _ _) ih
  lookup := fun s _ d => ⟨best s.2 d, rfl, best_longest _ _⟩
  insert := by
    intro s _ row
    by_cases hc : s.2.length < capacity
    · exact ⟨true, (s.1, s.2 ++ [row]), by simp [table, hc], by simp [InsertResult, table, hc]⟩
    · exact ⟨false, s, by simp [table, hc], by simp [InsertResult, table, hc]⟩
  erase := fun s _ index => ⟨(s.1, eraseRow s.2 index), rfl, rfl⟩

theorem aggregate_obligations {α : Type} [DecidableEq α] (capacity : Nat) :
    AggregateObligations capacity (aggregates (α := α) capacity) where
  configure := by
    intro generated rows
    by_cases hc : rows.length ≤ capacity
    · exact ⟨some (generated, rows), by simp [aggregates, hc], hc, rfl, rfl⟩
    · exact ⟨none, by simp [aggregates, hc], hc⟩
  bounded := by
    intro s reachable
    induction reachable with
    | configure generated rows s h =>
        simp only [aggregates, Except.ok.injEq] at h
        by_cases hc : rows.length ≤ capacity
        · simp only [hc, ite_true, Option.some.injEq] at h
          subst h
          exact hc
        · simp [hc] at h
    | replace s rows success next _ h ih =>
        simp only [aggregates] at h
        by_cases hc : rows.length ≤ capacity
        · simp only [hc, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact hc
        · simp only [hc, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ih
  lookup := by
    intro s _ d
    refine ⟨best s.2 d,
      if ∀ p ∈ s.1, AggregateSafe p d (best s.2 d) then best s.2 d else none,
      rfl, best_longest _ _, rfl, ?_⟩
    unfold AggregateSelection
    by_cases hs : ∀ p ∈ s.1, AggregateSafe p d (best s.2 d)
    · exact Or.inl ⟨hs, ite_eq_left_of_eq_true _ _ (eq_true hs)⟩
    · exact Or.inr ⟨hs, ite_eq_right_of_eq_false _ _ (eq_false hs)⟩
  replace := by
    intro s _ rows
    by_cases hc : rows.length ≤ capacity
    · exact ⟨true, (s.1, rows), by simp [aggregates, hc], rfl, Or.inl ⟨rfl, hc, rfl⟩⟩
    · exact ⟨false, s, by simp [aggregates, hc], rfl, Or.inr ⟨rfl, hc, rfl⟩⟩

/-- Every obligation of the shared address and route spec holds at once,
for every capacity, including zero. -/
theorem model_satisfies {α : Type} [DecidableEq α] (capacity : Nat) :
    ImplementationObligations capacity (model (α := α) capacity) where
  toRouteObligations := table_obligations capacity
  aggregates := aggregate_obligations capacity
  decode := fun _ _ => rfl
  prefixConstruction := fun _ _ => rfl
  containment := fun _ _ => rfl
  classification := fun _ => rfl
  send4 := fun _ _ _ _ _ _ => rfl
  receive4 := fun _ _ _ _ => ⟨_, rfl, rfl⟩
  direct4 := fun _ _ => rfl
  forward4 := fun _ _ => rfl
  assign6 := fun _ _ => rfl
  routing6 := fun _ => rfl
  multicast_assignment6 := fun _ => rfl
  solicited6 := fun _ => rfl
  send6 := fun _ _ _ _ => rfl
  valid6 := fun _ => rfl
  required6 := fun _ _ _ => by simp only [model]
  receive6 := by
    intro node iface external source destination
    refine ⟨decide (Destined6 node iface external destination),
      by simp only [model], ?_⟩
    unfold Receive6
    by_cases hd : Destined6 node iface external destination
    · rw [decide_eq_true hd]
      exact hd
    · rw [decide_eq_false hd]
      exact Or.inl hd
  forward6 := fun _ _ _ _ _ => by simp only [model]

/-! ## Runs: the model does the work, not just the bookkeeping -/

open Examples in
/-- RFC 4632 5.2: after inserting the parent /16 and the aggregate /19 into a
table of capacity two, 192.168.65.1 selects the /19 and 192.168.1.1 the /16;
a third insertion is refused and leaves the rows unchanged. -/
theorem run_routes :
    let m := model (α := Nat) 2
    m.insert ([], []) parent = .ok (true, ([], [parent])) ∧
    m.insert ([], [parent]) aggregate = .ok (true, ([], [parent, aggregate])) ∧
    m.lookup ([], [parent, aggregate]) (.v4 0xc0a84101#32) = .ok (some aggregate) ∧
    m.lookup ([], [parent, aggregate]) (.v4 0xc0a80101#32) = .ok (some parent) ∧
    m.insert ([], [parent, aggregate]) specific =
      .ok (false, ([], [parent, aggregate])) := by
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩ <;> simp only [model, table, Except.ok.injEq] <;> decide

open Examples in
/-- RFC 4632 5.1 rule 2: with 192.168.64.0/19 declared and only the parent
row installed, the guard discards 192.168.65.1 and forwards 192.168.1.1. -/
theorem run_aggregate_guard :
    let m := model (α := Nat) 2
    m.aggregateRoutes.configure [aggregate.destinationPrefix] [parent] =
      .ok (some ([aggregate.destinationPrefix], [parent])) ∧
    m.aggregateRoutes.lookup ([aggregate.destinationPrefix], [parent])
      (.v4 0xc0a84101#32) = .ok none ∧
    m.aggregateRoutes.lookup ([aggregate.destinationPrefix], [parent])
      (.v4 0xc0a80101#32) = .ok (some parent) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [model, aggregates, Except.ok.injEq] <;> decide

open Examples in
/-- RFC 1122 3.2.1.3(a), 3.3.6: the recommended host accepts {0,0}, sends the
-1 form and refuses {0,0}; the host whose send option chose the 0 form sends it. -/
theorem run_broadcast_forms :
    let m := model (α := Nat) 2
    m.receive4 recommendedHost4 true 0xc0000202#32 0#32 = .ok true ∧
    m.send4 recommendedHost4 false true true 0xc0000201#32 0#32 = .ok false ∧
    m.send4 recommendedHost4 false true true 0xc0000201#32 0xffffffff#32 = .ok true ∧
    m.send4 legacyHost4 false true true 0xc0000201#32 0#32 = .ok true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [model, Except.ok.injEq] <;> decide

open Examples in
/-- RFC 4291 2.8 and RFC 4007: a valid two-link node delivers its own
link-local address on its link and refuses it on the other link. -/
theorem run_ipv6_delivery :
    let m := model (α := Nat) 2
    m.valid6 twoLinks = .ok true ∧
    m.receive6 twoLinks linkA true 0xfe800000000000000000000000000099#128
      0xfe800000000000000000000000000001#128 = .ok true ∧
    m.receive6 twoLinks linkB true 0xfe800000000000000000000000000099#128
      0xfe800000000000000000000000000001#128 = .ok false := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [model, Except.ok.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
  · exact two_links_valid
  · exact accepts_own_link
  · exact rejects_other_link_delivery

end AddressesRoutes.Satisfiable

#print axioms AddressesRoutes.Satisfiable.best_longest
#print axioms AddressesRoutes.Satisfiable.table_obligations
#print axioms AddressesRoutes.Satisfiable.aggregate_obligations
#print axioms AddressesRoutes.Satisfiable.model_satisfies
#print axioms AddressesRoutes.Satisfiable.run_routes
#print axioms AddressesRoutes.Satisfiable.run_aggregate_guard
#print axioms AddressesRoutes.Satisfiable.run_broadcast_forms
#print axioms AddressesRoutes.Satisfiable.run_ipv6_delivery
