module
public import RoutesTable
import all RoutesTable
@[expose] public section

/-! # The aggregate router

One theorem per translated function of the router in `engines/ip/src/routes.rs`
(`aggregate_safe`, `aggregates_safe`, `fill`, `Router::configure`,
`Router::replace`, `Router::lookup`), each for every input and every lawful
source, and `router_obligations`: the translated router meets the spec's
`AggregateObligations` (RFC 4632 5.1 rule 2, 5.2) over the route
operations of the table it holds, which meet `RouteObligations`.

The router's generated aggregates are any source of prefixes; the spec's
are a Lean list, read through `listSource codePrefix`. Its rows come from a
`listSource codeRoute`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core
open RoutesBasic RoutesAddress RoutesTable

namespace RoutesRouter

variable {T : Type} {N : Usize}

/-! ## Aggregate safety -/


/-- The router's safety test for one generated aggregate, as the spec's
`AggregateSafe` (RFC 4632 5.1 rule 2). -/
theorem aggregate_safe_spec (copy : core.marker.Copy T) (p : fictionet_core.addresses.Prefix) (hp : Valid p)
    (a : fictionet_core.addresses.Address) (selected : Option (fictionet_engine_ip.routes.Route T))
    (hs : ∀ r, selected = some r → RouteValid r) :
    ∃ b, fictionet_engine_ip.routes.aggregate_safe copy p a selected = ok b ∧
      (b = true ↔ AddressesRoutes.AggregateSafe (specPrefix p) (specAddr a)
        (selected.map specRoute)) := by
  unfold fictionet_engine_ip.routes.aggregate_safe
  rw [contains_spec p hp]
  simp only [bind_ok]
  cases hc : AddressesRoutes.contains (specPrefix p) (specAddr a)
  · refine ⟨true, by simp, ?_⟩
    simp only [true_iff]
    intro h; rw [hc] at h; cases h
  · cases selected with
    | none => exact ⟨true, by simp, by simp only [true_iff]; intro _; trivial⟩
    | some r =>
      have hr := hs r rfl
      have hl : (specRoute r).destinationPrefix.length.val = r.prefix.length.val :=
        specPrefix_length _ hr
      have hpl : (specPrefix p).length.val = p.length.val := specPrefix_length _ hp
      cases hact : r.action with
      | Forward t =>
        have ha : (specRoute r).action = .forward t := by simp [specRoute, hact, specAction]
        refine ⟨decide (p.length < r.prefix.length), by simp [hact, fictionet_core.addresses.Prefix.impl.length], ?_⟩
        constructor
        · intro hb _
          simp only [Option.map_some]
          right
          rw [hl, hpl]
          have : p.length < r.prefix.length := by simpa using hb
          scalar_tac
        · intro hsafe
          have h2 := hsafe hc
          simp only [Option.map_some, ha, reduceCtorEq, false_or, hl, hpl] at h2
          have : p.length < r.prefix.length := by scalar_tac
          simpa using this
      | Discard =>
        have ha : (specRoute r).action = .discard := by simp [specRoute, hact, specAction]
        refine ⟨true, by simp [hact], ?_⟩
        simp only [true_iff]
        intro _
        simp only [Option.map_some, ha, true_or]

/-- The router's safety test over every generated aggregate. -/
theorem aggregates_safe_spec {G : Type} (copy : core.marker.Copy T) (inst : Source G fictionet_core.addresses.Prefix)
    (view : G → List fictionet_core.addresses.Prefix) (hlaw : Lawful inst view) (copyG : core.marker.Copy G)
    (g : G) (hg : ∀ p ∈ view g, Valid p) (a : fictionet_core.addresses.Address) (selected : Option (fictionet_engine_ip.routes.Route T))
    (hs : ∀ r, selected = some r → RouteValid r) :
    ∃ b, fictionet_engine_ip.routes.aggregates_safe copy inst copyG g a selected = ok b ∧
      (b = true ↔ ∀ p ∈ view g, AddressesRoutes.AggregateSafe (specPrefix p) (specAddr a)
        (selected.map specRoute)) := by
  unfold fictionet_engine_ip.routes.aggregates_safe
  suffices h : ∀ n (r : G), (view r).length = n → (∀ p ∈ view r, Valid p) →
      ∃ b, fictionet_engine_ip.routes.aggregates_safe_loop copy inst r a selected = ok b ∧
        (b = true ↔ ∀ p ∈ view r, AddressesRoutes.AggregateSafe (specPrefix p) (specAddr a)
          (selected.map specRoute)) from h _ g rfl hg
  intro n
  induction n with
  | zero =>
    intro r hr _
    have hnil : view r = [] := List.length_eq_zero_iff.mp hr
    rcases lawful_next hlaw r with ⟨_, r', hn⟩ | ⟨x, xs, r', hv, _, _⟩
    · unfold fictionet_engine_ip.routes.aggregates_safe_loop
      refine ⟨true, by simp [hn], ?_⟩
      rw [hnil]; simp
    · rw [hnil] at hv; cases hv
  | succ n ih =>
    intro r hr hvalid
    rcases lawful_next hlaw r with ⟨hnil, _⟩ | ⟨x, xs, r', hv, hn, hrest⟩
    · rw [hnil] at hr; cases hr
    · have hx : Valid x := hvalid x (by rw [hv]; exact List.mem_cons_self)
      obtain ⟨b, hsafe, hb⟩ := aggregate_safe_spec copy x hx a selected hs
      cases b with
      | true =>
        have hok := hb.mp rfl
        have hxs : (view r').length = n := by rw [hrest]; rw [hv] at hr; simpa using hr
        obtain ⟨b', hloop, hb'⟩ := ih r' hxs
          (by intro p hp; apply hvalid; rw [hv, ← hrest]; exact List.mem_cons_of_mem _ hp)
        unfold fictionet_engine_ip.routes.aggregates_safe_loop
        refine ⟨b', ?_, ?_⟩
        · simp [hn, hsafe, hloop]
        · rw [hb', hv, hrest]
          exact ⟨fun h p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hok
            · exact h p hp, fun h p hp => h p (List.mem_cons_of_mem _ hp)⟩
      | false =>
        have hnot : ¬ AddressesRoutes.AggregateSafe (specPrefix x) (specAddr a)
            (selected.map specRoute) := fun h => by cases hb.mpr h
        unfold fictionet_engine_ip.routes.aggregates_safe_loop
        refine ⟨false, by simp [hn, hsafe], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h
        exact hnot (h x (by rw [hv]; exact List.mem_cons_self))

/-! ## Filling a table -/

/-- What `fill` returns for the routes `all`: a table holding them when they
fit in `N` rows, else nothing. -/
def Filled (N : Usize) (all : List (fictionet_engine_ip.routes.Route T)) : Option (fictionet_engine_ip.routes.RouteTable T N) → Prop
  | none => ¬ all.length ≤ N.val
  | some t => all.length ≤ N.val ∧ Holds t all

theorem fill_loop_spec {R : Type} (copy : core.marker.Copy T) (inst : Source R (fictionet_engine_ip.routes.Route T))
    (view : R → List (fictionet_engine_ip.routes.Route T)) (hlaw : Lawful inst view) :
    ∀ (n : Nat) (rows : R) (t : fictionet_engine_ip.routes.RouteTable T N) (pre : List (fictionet_engine_ip.routes.Route T)),
      (view rows).length = n → Holds t pre → (∀ r ∈ view rows, RouteValid r) →
      ∃ res rows', fictionet_engine_ip.routes.fill_loop copy inst rows t = ok (res, rows') ∧
        Filled N (pre ++ view rows) res := by
  intro n
  induction n with
  | zero =>
    intro rows t pre hn ht _
    have hnil : view rows = [] := List.length_eq_zero_iff.mp hn
    rcases lawful_next hlaw rows with ⟨_, rows', hnext⟩ | ⟨x, xs, r', hv, _, _⟩
    · refine ⟨some t, rows', ?_, ?_⟩
      · unfold fictionet_engine_ip.routes.fill_loop
        simp [hnext]
      · rw [hnil, List.append_nil]
        refine ⟨?_, ht⟩
        rw [← count_holds t pre ht]; exact ht.1
    · rw [hnil] at hv; cases hv
  | succ n ih =>
    intro rows t pre hn ht hvalid
    rcases lawful_next hlaw rows with ⟨hnil, _⟩ | ⟨x, xs, rows', hv, hnext, hrest⟩
    · rw [hnil] at hn; cases hn
    · have hx : RouteValid x := hvalid x (by rw [hv]; exact List.mem_cons_self)
      obtain ⟨b, t', hins, hr⟩ := insert_spec copy t pre ht x hx
      split at hr
      · rename_i hlt
        obtain ⟨rfl, ht'⟩ := hr
        have hxs : (view rows').length = n := by rw [hrest]; rw [hv] at hn; simpa using hn
        obtain ⟨res, rows'', hloop, hfill⟩ := ih rows' t' (pre ++ [x]) hxs ht'
          (by intro r hr; apply hvalid; rw [hv, ← hrest]; exact List.mem_cons_of_mem _ hr)
        refine ⟨res, rows'', ?_, ?_⟩
        · unfold fictionet_engine_ip.routes.fill_loop
          simp [hnext, hins, hloop]
        · rw [hv, ← hrest]
          simpa using hfill
      · rename_i hlt
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨none, rows', ?_, ?_⟩
        · unfold fictionet_engine_ip.routes.fill_loop
          simp [hnext, hins]
        · show ¬ (pre ++ view rows).length ≤ N.val
          rw [hv]; simp; omega

theorem fill_spec {R : Type} (copy : core.marker.Copy T) (inst : Source R (fictionet_engine_ip.routes.Route T))
    (view : R → List (fictionet_engine_ip.routes.Route T)) (hlaw : Lawful inst view) (rows : R)
    (hvalid : ∀ r ∈ view rows, RouteValid r) :
    ∃ res rows', fictionet_engine_ip.routes.fill N copy inst rows = ok (res, rows') ∧ Filled N (view rows) res := by
  obtain ⟨t, ht, hh⟩ := new_holds (N := N) copy
  obtain ⟨res, rows', hloop, hfill⟩ := fill_loop_spec copy inst view hlaw _ rows t [] rfl hh hvalid
  exact ⟨res, rows', by simp [fictionet_engine_ip.routes.fill, ht, hloop], by simpa using hfill⟩

/-! ## The router -/

theorem configure_source_spec {G R : Type} (copy : core.marker.Copy T)
    (genInst : Source G fictionet_core.addresses.Prefix) (copyG : core.marker.Copy G)
    (inst : Source R (fictionet_engine_ip.routes.Route T)) (view : R → List (fictionet_engine_ip.routes.Route T))
    (hlaw : Lawful inst view) (gen : G) (rows : R)
    (hvalid : ∀ r ∈ view rows, RouteValid r) :
    ∃ res rows', fictionet_engine_ip.routes.Router.configure N copy genInst copyG inst gen rows = ok (res, rows') ∧
      match res with
      | none => ¬ (view rows).length ≤ N.val
      | some s => (view rows).length ≤ N.val ∧ s.generated = gen ∧ Holds s.table (view rows) := by
  obtain ⟨res, rows', hfill, hf⟩ := fill_spec (N := N) copy inst view hlaw rows hvalid
  cases res with
  | none => exact ⟨none, rows', by simp [fictionet_engine_ip.routes.Router.configure, hfill], hf⟩
  | some t =>
    exact ⟨some { table := t, generated := gen }, rows',
      by simp [fictionet_engine_ip.routes.Router.configure, hfill,
        fictionet_engine_ip.routes.Router.configure.closure.Insts.CoreOpsFunctionFnOnceTupleRouteTableRouter.call_once],
      hf.1, rfl, hf.2⟩

theorem replace_source_spec {G R : Type} (copy : core.marker.Copy T)
    (genInst : Source G fictionet_core.addresses.Prefix) (copyG : core.marker.Copy G)
    (inst : Source R (fictionet_engine_ip.routes.Route T)) (view : R → List (fictionet_engine_ip.routes.Route T))
    (hlaw : Lawful inst view) (s : fictionet_engine_ip.routes.Router T G N) (rows : R)
    (hvalid : ∀ r ∈ view rows, RouteValid r) :
    ∃ b s' rows', fictionet_engine_ip.routes.Router.replace copy genInst copyG inst s rows = ok (b, s', rows') ∧
      s'.generated = s.generated ∧
      ((b = true ∧ (view rows).length ≤ N.val ∧ Holds s'.table (view rows)) ∨
        (b = false ∧ ¬ (view rows).length ≤ N.val ∧ s' = s)) := by
  obtain ⟨res, rows', hfill, hf⟩ := fill_spec (N := N) copy inst view hlaw rows hvalid
  cases res with
  | none =>
    exact ⟨false, s, rows', by simp [fictionet_engine_ip.routes.Router.replace, hfill], rfl,
      Or.inr ⟨rfl, hf, rfl⟩⟩
  | some t =>
    exact ⟨true, { s with table := t }, rows', by simp [fictionet_engine_ip.routes.Router.replace, hfill], rfl,
      Or.inl ⟨rfl, hf⟩⟩

theorem lookup_source_spec {G : Type} (copy : core.marker.Copy T)
    (inst : Source G fictionet_core.addresses.Prefix) (view : G → List fictionet_core.addresses.Prefix)
    (hlaw : Lawful inst view) (copyG : core.marker.Copy G) (s : fictionet_engine_ip.routes.Router T G N)
    (l : List (fictionet_engine_ip.routes.Route T)) (hl : Holds s.table l)
    (hg : ∀ p ∈ view s.generated, Valid p) (a : fictionet_core.addresses.Address) :
    ∃ b, fictionet_engine_ip.routes.Router.lookup copy inst copyG s a = ok (if b then pick l a else none) ∧
      (b = true ↔ ∀ p ∈ view s.generated, AddressesRoutes.AggregateSafe (specPrefix p)
        (specAddr a) ((pick l a).map specRoute)) := by
  have hsel : ∀ r, pick l a = some r → RouteValid r := by
    intro r hr
    have hf := found_pick a l
    rw [hr] at hf
    exact hl.2.2 r hf.1
  obtain ⟨b, hb, hiff⟩ := aggregates_safe_spec copy inst view hlaw copyG s.generated hg a
    (pick l a) hsel
  refine ⟨b, ?_, hiff⟩
  unfold fictionet_engine_ip.routes.Router.lookup
  rw [RoutesTable.lookup_spec copy s.table l hl, bind_ok, hb, bind_ok]
  cases b <;> rfl

/-- The spec's router state: a router whose generated aggregates are a Lean
list of spec prefixes. -/
abbrev RState (T : Type) (N : Usize) := fictionet_engine_ip.routes.Router T (List AddressesRoutes.Prefix) N

/-- The generated aggregates, read as translated prefixes. -/
def genSource : Source (List AddressesRoutes.Prefix) fictionet_core.addresses.Prefix := listSource codePrefix

/-- Spec routes, read as translated fictionet_engine_ip.routes. -/
def rowSource (T : Type) : Source (List (AddressesRoutes.Route T)) (fictionet_engine_ip.routes.Route T) :=
  listSource codeRoute

/-- A router holds its table in its `table` field. -/
def routerLens (T : Type) (N : Usize) : Lens (RState T N) T N where
  get s := s.table
  put s t := { s with table := t }
  init t := { table := t, generated := [] }
  get_put _ _ := rfl
  get_init _ := rfl

/-- The router as the spec's `AggregateOperations` over the route operations
of the table it holds. -/
noncomputable def aggOps (T : Type) (N : Usize) :
    AddressesRoutes.AggregateOperations (opsOn (routerLens T N)) where
  configure gen rows := toExcept (do
    let (r, _) ← fictionet_engine_ip.routes.Router.configure N (copy T) genSource (copy _) (rowSource T) gen rows
    ok r)
  generated s := s.generated
  replace s rows := toExcept (do
    let (b, s', _) ← fictionet_engine_ip.routes.Router.replace (copy T) genSource (copy _) (rowSource T) s rows
    ok (b, s'))
  lookup s a := toExcept (do
    let r ← fictionet_engine_ip.routes.Router.lookup (copy T) genSource (copy _) s (codeAddr a)
    ok (r.map specRoute))

theorem rows_valid (rows : List (AddressesRoutes.Route T)) :
    ∀ r ∈ rows.map codeRoute, RouteValid r := by
  intro r hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
  exact codeRoute_valid x

theorem gen_valid (gen : List AddressesRoutes.Prefix) : ∀ p ∈ gen.map codePrefix, Valid p := by
  intro p hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  exact codePrefix_valid x

theorem rows_round (rows : List (AddressesRoutes.Route T)) :
    (rows.map codeRoute).map specRoute = rows := by
  simp [List.map_map, Function.comp_def]

theorem configure_spec (gen : List AddressesRoutes.Prefix) (rows : List (AddressesRoutes.Route T)) :
    ∃ res, (aggOps T N).configure gen rows = .ok res ∧
      match res with
      | none => ¬ rows.length ≤ N.val
      | some s => rows.length ≤ N.val ∧ s.generated = gen ∧ Holds s.table (rows.map codeRoute) := by
  obtain ⟨res, rows', he, hr⟩ := configure_source_spec (N := N) (copy T) genSource (copy _)
    (rowSource T) (List.map codeRoute) (listSource_lawful _) gen rows (rows_valid rows)
  refine ⟨res, by simp [aggOps, he], ?_⟩
  cases res <;> simpa only [List.length_map] using hr

theorem replace_spec (s : RState T N) (rows : List (AddressesRoutes.Route T)) :
    ∃ b s', (aggOps T N).replace s rows = .ok (b, s') ∧ s'.generated = s.generated ∧
      ((b = true ∧ rows.length ≤ N.val ∧ Holds s'.table (rows.map codeRoute)) ∨
        (b = false ∧ ¬ rows.length ≤ N.val ∧ s' = s)) := by
  obtain ⟨b, s', rows', he, hg, hr⟩ := replace_source_spec (copy T) genSource (copy _)
    (rowSource T) (List.map codeRoute) (listSource_lawful _) s rows (rows_valid rows)
  exact ⟨b, s', by simp [aggOps, he], hg, by simpa only [List.length_map] using hr⟩

theorem pick_mem (l : List (fictionet_engine_ip.routes.Route T)) (a : fictionet_core.addresses.Address) (r : fictionet_engine_ip.routes.Route T)
    (h : pick l a = some r) : r ∈ l := by
  have := found_pick a l
  rw [h] at this
  exact this.1

/-- Every router state reached by configuring and replacing rows holds a
table of valid fictionet_engine_ip.routes. -/
theorem reachable_holds (s : RState T N)
    (hs : AddressesRoutes.AggregateReachable (aggOps T N) s) : ∃ l, Holds s.table l := by
  induction hs with
  | configure gen rows s hc =>
    obtain ⟨res, he, hres⟩ := configure_spec (T := T) (N := N) gen rows
    rw [he] at hc
    cases Except.ok.inj hc
    exact ⟨_, hres.2.2⟩
  | replace s rows success next _ hr ih =>
    obtain ⟨b, s', he, _, hres⟩ := replace_spec s rows
    rw [he] at hr
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
    rcases hres with ⟨-, -, hh⟩ | ⟨-, -, rfl⟩
    · exact ⟨_, hh⟩
    · exact ih

/-- The router meets the spec's `AggregateObligations` at capacity `N`
(RFC 4632 5.1 rule 2, 5.2): bounded configurations are accepted with their
aggregates, the rows are bounded, the lookup keeps the table's longest
match when it is safe for every generated aggregate and otherwise drops,
and replacing rows keeps the aggregates. -/
theorem router_obligations : AddressesRoutes.AggregateObligations N.val (aggOps T N) where
  configure := by
    intro gen rows
    obtain ⟨res, he, hres⟩ := configure_spec (T := T) (N := N) gen rows
    refine ⟨res, he, ?_⟩
    cases res with
    | none => exact hres
    | some s =>
      refine ⟨hres.1, hres.2.1, ?_⟩
      show rowsOf s.table = rows
      rw [rowsOf_holds _ _ hres.2.2, rows_round]
  bounded := by
    intro s hs
    obtain ⟨l, hl⟩ := reachable_holds s hs
    show (rowsOf s.table).length ≤ N.val
    rw [rowsOf_holds _ l hl, List.length_map, ← count_holds _ l hl]
    exact hl.1
  lookup := by
    intro s hs destination
    obtain ⟨l, hl⟩ := reachable_holds s hs
    obtain ⟨hlook, hlm⟩ := ops_lookup (routerLens T N) s l hl destination
    obtain ⟨b, hb, hbiff⟩ := lookup_source_spec (copy T) genSource (List.map codePrefix)
      (listSource_lawful _) (copy _) s l hl (gen_valid _) (codeAddr destination)
    have hiff : (b = true) ↔ ∀ p ∈ s.generated, AddressesRoutes.AggregateSafe p destination
        ((pick l (codeAddr destination)).map specRoute) := by
      rw [hbiff, specAddr_codeAddr]
      constructor
      · intro h p hp
        have := h (codePrefix p) (List.mem_map_of_mem hp)
        rwa [specPrefix_codePrefix] at this
      · intro h p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        rw [specPrefix_codePrefix]
        exact h x hx
    refine ⟨_, if b then (pick l (codeAddr destination)).map specRoute else none, hlook, hlm, ?_, ?_⟩
    · cases b <;> simp [aggOps, hb]
    · unfold AddressesRoutes.AggregateSelection
      cases b with
      | true => exact Or.inl ⟨hiff.mp rfl, rfl⟩
      | false => exact Or.inr ⟨fun h => Bool.false_ne_true (hiff.mpr h), rfl⟩
  replace := by
    intro s _ rows
    obtain ⟨b, s', he, hgen, hres⟩ := replace_spec s rows
    refine ⟨b, s', he, hgen, ?_⟩
    rcases hres with ⟨hb, hlen, hh⟩ | ⟨hb, hlen, hs⟩
    · left
      refine ⟨hb, hlen, ?_⟩
      show rowsOf s'.table = rows
      rw [rowsOf_holds _ _ hh, rows_round]
    · exact Or.inr ⟨hb, hlen, hs⟩

/-- The route operations on the router's table meet `RouteObligations`. -/
theorem router_table_obligations :
    AddressesRoutes.RouteObligations N.val (opsOn (routerLens T N)) :=
  obligations_on (routerLens T N)

end RoutesRouter
