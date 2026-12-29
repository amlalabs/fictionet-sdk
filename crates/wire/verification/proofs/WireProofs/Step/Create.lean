module

public import WireProofs.Effect.Core.Address
public import WireProofs.Effect.Network.New
public import WireProofs.Effect.Setup.Size
public import WireProofs.Lemmas.Adapter
import all FictionetWire.Groups.rank_Rank_NONE
import all FictionetWire.Groups.setup_Link_impl_gateway
import all FictionetWire.Groups.setup_Link_new

@[expose] public section

/-! # A created machine stands for the initial state

`new_inv`: `Network::new` over links and routes that stand for a valid
configuration makes a machine that stands for its initial state. `setupOf`
gives it such links and routes, so `create` answers for every valid
configuration with room (`creates`), with such a machine (`created`).
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetLookupBuild NetRanked NetModel NetNew

namespace NetCreate

/-! ## The machine `Network::new` makes -/

/-- Links with no rank are ranked: none of them is in the order. -/
theorem unranked {links : List Link} (bare : ∀ l ∈ links, l.rank = fictionet_wire.rank.Rank.NONE) :
    RInv u128Lt (ranksOf links) 0 := by
  have rank_at : ∀ id : Nat, (ranksOf links)[id]? = none ∨
      (ranksOf links)[id]? = some fictionet_wire.rank.Rank.NONE := by
    intro id
    rw [ranksOf, List.getElem?_map]
    cases h : links[id]? with
    | none => exact .inl rfl
    | some l => exact .inr (congrArg some (bare l (List.mem_of_getElem? h)))
  have row : ∀ id, rowOf (ranksOf links) id = none := by
    intro id
    rcases rank_at id with h | h <;> simp [rowOf, h, fictionet_wire.rank.Rank.NONE]
  have key : ∀ id, keyOf (ranksOf links) id = none := by
    intro id
    rcases rank_at id with h | h <;> simp [keyOf, h, fictionet_wire.rank.Rank.NONE]
  exact
    { ranks :=
        { fwd := fun i hi => absurd hi (Nat.not_lt_zero i)
          bwd := fun id i h => by rw [row] at h; cases h
          keyed := fun id => by rw [row, key]; rfl }
      heap := NetHeap.heap_empty _ (fun i => by simp [get_ks]) }

/-- Empty links make a machine with nothing in it. -/
theorem inv_of_new {setup : Setup} {m : Net} {c : NetworkSpec.Config}
    (h : NewPost setup m) (valid : c.Valid) (stands : Stands setup.links.val setup.routes.val c) :
    Inv c m (NetworkSpec.initial c) := by
  have emptied : ∀ t (ht : t < m.links.val.length), ∃ l, Emptied l m.links.val[t] := fun t ht =>
    ⟨_, h.links.get (h.links.length_eq ▸ ht) ht⟩
  have vacant : ∀ t (ht : t < m.links.val.length) i,
      NetHeap.get m.links.val[t].rows.val i = none := by
    intro t ht i
    obtain ⟨l, e⟩ := emptied t ht
    rw [e.rows, NetHeap.get, List.getElem?_replicate]
    split <;> rfl
  have no_rank : ∀ l ∈ m.links.val, l.rank = fictionet_wire.rank.Rank.NONE := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨_, e⟩ := emptied t ht
    exact e.rank
  have made : m.links.val.map fixedLink = setup.links.val.map fixedLink := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.links.flip.imp fun _ _ e => e.fixed_eq
  exact
    { config :=
        { stands := h.routing.routes_eq ▸ stands.of_fixed made
          routing := h.routing.routes_eq ▸ h.routing.answers
          ports := fun r hr => (valid.2.1 r hr).2 }
      ranking := h.ranked ▸ unranked no_rank
      now := h.now
      taken := h.taken
      delivered := h.delivered
      drops := h.drops
      held := h.held
      links := fun t ht => by
        obtain ⟨_, e⟩ := emptied t ht
        exact
          { heap := e.scheduled ▸ NetHeap.heap_empty _ (vacant t ht)
            rows := by simp [e.scheduled, NetHeap.contents, dueOf, NetworkSpec.initial]
            count := by simp [e.scheduled, NetworkSpec.occupancy, NetworkSpec.initial] }
      firsts := fun t ht => by
        rw [no_rank _ (List.getElem_mem ht), firstOf, vacant t ht]
        simp [fictionet_wire.rank.Rank.NONE] }

/-- `Network::new` over links and routes that stand for a valid configuration,
and nodes enough for its routes, makes a machine that stands for its initial
state, whatever the rows and nodes held before. -/
theorem new_inv (setup : Setup) (c : NetworkSpec.Config) (valid : c.Valid)
    (stands : Stands setup.links.val setup.routes.val c)
    (v4 : 1 + 32 * routesOf false c.routes ≤ setup.v4.val.length)
    (v6 : 1 + 128 * routesOf true c.routes ≤ setup.v6.val.length) :
    fictionet_wire.Network.new mem setup ⦃ r => ∃ m, r = .Ok m ∧ NewPost setup m ∧
      Inv c m (NetworkSpec.initial c) ⦄ := by
  apply WP.spec_mono (new_effect setup
    { valid := fun e he => by
        rw [stands.len]
        exact valid.2.1 (specRoute e) (stands.routes ▸ List.mem_map_of_mem he)
      v4 := stands.routes ▸ v4
      v6 := stands.routes ▸ v6 })
  rintro r ⟨m, rfl, h⟩
  exact ⟨m, rfl, h, inv_of_new h valid stands⟩

/-! ## The setup of a configuration -/

theorem scalarOf_fits {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    ∃ x, scalarOf ty n = some x ∧ x.val = n :=
  ⟨UScalar.ofNatCore n h, by simp [scalarOf, h], rfl⟩

theorem lt_usize {n : Nat} (h : n ≤ Usize.max) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 := Usize.max_def
  have h2 : Usize.numBits = UScalarTy.Usize.numBits := Usize.numBits_def
  rw [h2] at h1
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

theorem sliceOf_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (sliceOf l).val = l := by
  simp [sliceOf, List.take_of_length_le h]

theorem sliceOf_replicate {α : Type} (n : Nat) (a : α) (h : n ≤ Usize.max) :
    (sliceOf (List.replicate n a)).val.length = n := by
  rw [sliceOf_val (by simpa using h), List.length_replicate]

/-- A list goes through a call item by item. -/
theorem mapM_spec {α β : Type} {f : α → Result β} {R : α → β → Prop} {l : List α}
    (each : ∀ a ∈ l, f a ⦃ b => R a b ⦄) : l.mapM' f ⦃ bs => List.Forall₂ R l bs ⦄ := by
  induction l with
  | nil => exact (spec_ok _).2 .nil
  | cons a l ih =>
    rw [List.mapM']
    step with each a (by simp) as ⟨b, hb⟩
    step with ih (fun x hx => each x (by simp [hx])) as ⟨bs, hbs⟩
    exact .cons hb hbs

/-- `linkOf` makes the link of the spec's port. -/
theorem linkOf_spec (gateways : List NetworkSpec.Port) (at_ : NetworkSpec.Link × Nat)
    (delay : at_.1.delay < NetworkSpec.Limit) (holds : at_.1.holds ≤ Usize.max) :
    linkOf gateways at_ ⦃ l => specLink l = at_.1 ∧ l.gateway = decide (at_.2 ∈ gateways) ⦄ := by
  obtain ⟨d, hd, hdv⟩ := scalarOf_fits (ty := .U64) (n := at_.1.delay)
    (by simpa [NetworkSpec.Limit] using delay)
  simp only [linkOf, hd, need, bind_ok, fictionet_wire.setup.Link.new,
    fictionet_wire.setup.Link.impl.gateway]
  split <;> rename_i h <;> simp [specLink, hdv, h, sliceOf_replicate _ _ holds]

theorem addressOf_spec {address : NetworkSpec.Address} (valid : address.Valid) :
    ∃ a, addressOf address = some a ∧ NetHeader.specAddress a = address := by
  cases address with
  | v4 n =>
    obtain ⟨x, hx, hxv⟩ := scalarOf_fits (ty := .U32) (n := n) (by
      simpa [NetworkSpec.Address.Valid, NetworkSpec.Address.value,
        NetworkSpec.Address.width] using valid)
    exact ⟨.V4 (core.num.U32.to_be_bytes x), by simp [addressOf, hx],
      by simp [NetHeader.specAddress, AddressOctets.u32_from_to, hxv]⟩
  | v6 n =>
    obtain ⟨x, hx, hxv⟩ := scalarOf_fits (ty := .U128) (n := n) (by
      simpa [NetworkSpec.Address.Valid, NetworkSpec.Address.value,
        NetworkSpec.Address.width] using valid)
    exact ⟨.V6 (core.num.U128.to_be_bytes x), by simp [addressOf, hx],
      by simp [NetHeader.specAddress, AddressOctets.u128_from_to, hxv]⟩

/-- `routeOf` makes the spec's route. -/
theorem routeOf_spec (r : NetworkSpec.Route) (valid : r.network.Valid) (port : r.port ≤ Usize.max) :
    routeOf r ⦃ e => specRoute e = r ⦄ := by
  obtain ⟨hav, hlw⟩ := valid
  obtain ⟨a, ha, hav'⟩ := addressOf_spec hav
  have short : r.network.length < 2 ^ UScalarTy.U8.numBits := by
    show r.network.length < 2 ^ 8
    cases h : r.network.address <;> simp [h, NetworkSpec.Address.width] at hlw <;> omega
  obtain ⟨len, hl, hlv⟩ := scalarOf_fits short
  obtain ⟨p, hp, hpv⟩ := scalarOf_fits (lt_usize port)
  simp only [routeOf, ha, hl, hp, need, bind_ok, WireEffectCore.cidr_new]
  rw [iteT (by rw [hav', hlv]; exact hlw)]
  simp [specRoute, hav', hlv, hpv]

/-- Links made port by port with the spec's values, and routes made in order,
stand for the configuration. -/
theorem stands_of {c : NetworkSpec.Config} {links : List Link}
    {routes : List (fictionet_core.addresses.Cidr × Usize)}
    (hl : List.Forall₂ (fun (a : NetworkSpec.Link × Nat) l =>
      specLink l = a.1 ∧ l.gateway = decide (a.2 ∈ c.gateways)) c.links.zipIdx links)
    (hr : List.Forall₂ (fun r e => specRoute e = r) c.routes routes)
    (gateways : ∀ g ∈ c.gateways, g < c.links.length) : Stands links routes c := by
  have len : links.length = c.links.length := by simpa using hl.length_eq.symm
  have at_ : ∀ t (ht : t < links.length), specLink links[t] = c.links[t]'(len ▸ ht) ∧
      links[t].gateway = decide (t ∈ c.gateways) := fun t ht => by
    simpa using hl.get (by simpa [← len] using ht) ht
  exact
    { gateways := fun p => by
        by_cases hp : p < links.length
        · simp [hp, (at_ p hp).2]
        · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hp), Option.map_none, reduceCtorEq,
            iff_false]
          exact fun h => hp (len ▸ gateways p h)
      links := List.ext_getElem (by simp [len]) fun t ht _ => by
        rw [List.getElem_map]; exact (at_ t (by simpa using ht)).1
      routes := by
        rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
        exact hr.flip }

/-- A configuration's setup stands for it, with exactly the nodes its routes
need. -/
structure SetupPost (c : NetworkSpec.Config) (setup : Setup) : Prop where
  stands : Stands setup.links.val setup.routes.val c
  v4 : setup.v4.val.length = 1 + 32 * routesOf false c.routes
  v6 : setup.v6.val.length = 1 + 128 * routesOf true c.routes

theorem setupOf_spec (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    setupOf c ⦃ setup => SetupPost c setup ⦄ := by
  obtain ⟨vl, vr, vg⟩ := valid
  unfold setupOf
  step with mapM_spec (fun a ha => linkOf_spec c.gateways a
    (vl a.1 (List.fst_mem_of_mem_zipIdx ha)).1
    (room.holds a.1 (List.fst_mem_of_mem_zipIdx ha))) as ⟨links, hl⟩
  step with mapM_spec (fun r hr => routeOf_spec r (vr r hr).1
    ((vr r hr).2.le.trans room.links)) as ⟨routes, hr⟩
  have stands := stands_of hl hr vg
  have links_val : (sliceOf links).val = links := sliceOf_val (stands.len ▸ room.links)
  have routes_val : (sliceOf routes).val = routes := sliceOf_val (hr.length_eq ▸ room.routes)
  step with NetSize.size_of_spec (sliceOf routes) (by rw [routes_val, stands.routes]; exact room.v4)
    (by rw [routes_val, stands.routes]; exact room.v6) as ⟨o, size, ho, h4, h6⟩
  subst ho
  rw [routes_val, stands.routes] at h4 h6
  simp only [need, bind_ok, spec_ok]
  exact
    { stands := by rw [links_val, routes_val]; exact stands
      v4 := by rw [← h4]; exact sliceOf_replicate _ _ (by scalar_tac)
      v6 := by rw [← h6]; exact sliceOf_replicate _ _ (by scalar_tac) }

/-! ## `create` -/

theorem toOption_spec {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ x => p x ⦄) :
    ∃ a, toOption r = some a ∧ p a := by
  cases r with
  | ret x => exact ⟨x, by simp [toOption, Result.match.ok], (spec_ok x).1 h⟩
  | vis i k => exact absurd h (by simp [spec_vis])
  | div => exact absurd h (by simp [spec_div])

/-- What `create` answers a valid configuration with room: a machine that
stands for the initial state, over exactly the memory it needs. -/
theorem create_spec (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    ∃ m, create c = some m ∧ Inv c m (NetworkSpec.initial c) ∧ MemoryBound c m := by
  rw [create, iteT room]
  apply toOption_spec
  step with setupOf_spec c valid room as ⟨setup, h⟩
  step with new_inv setup c valid h.stands h.v4.ge h.v6.ge as ⟨made, m, hm, post, inv⟩
  subst hm
  simp only [spec_ok]
  exact ⟨inv,
    { links_len := inv.links_len
      link_len := inv.link_len
      routes_len := by rw [← inv.config.stands.routes, List.length_map]
      v4_len := post.routing.v4_cap.trans h.v4
      v6_len := post.routing.v6_cap.trans h.v6 }⟩

/-- A machine `create` gives for a valid configuration is that machine. -/
theorem created (c : NetworkSpec.Config) (valid : c.Valid) (m : Net) (made : create c = some m) :
    Inv c m (NetworkSpec.initial c) ∧ MemoryBound c m := by
  by_cases room : Room c
  · obtain ⟨m', e, h⟩ := create_spec c valid room
    rw [e] at made
    cases made
    exact h
  · rw [create, iteF room] at made
    cases made

/-- A configuration every 32-bit machine can index has room. -/
theorem small_room (c : NetworkSpec.Config) (small : c.Small) : Room c := by
  obtain ⟨links, routes, holds⟩ := small
  have word : 4294967295 ≤ Usize.max := by scalar_tac
  have few : ∀ six, routesOf six c.routes ≤ c.routes.length := fun _ => List.length_filter_le _ _
  have := few false
  have := few true
  exact
    { links := by omega
      holds := fun l hl => by have := holds l hl; omega
      routes := by omega
      v4 := by omega
      v6 := by omega }

end NetCreate
