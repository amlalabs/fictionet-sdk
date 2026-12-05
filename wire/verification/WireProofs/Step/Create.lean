module

public import WireProofs.Effect.Network.Prepare
public import WireProofs.Effect.Core.Address

@[expose] public section

/-! # Creating a machine

`new_inv` and `create`, which loads a spec configuration the way a world does:
it asks `Size::of` how much memory the configuration needs, makes that memory,
builds the configuration with `attach`, `route`, and `mark_gateway`, and hands
it, with the network's own memory, to `Network::new`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetLookupBuild NetModel
open fictionet_codec.machine

namespace NetCreate

theorem empty_get {T : Type} {l : List (Option T)} (h : NetRanked.Empty l) (i : Nat) :
    (l[i]?).getD none = none := by
  rcases h i with e | e <;> rw [e] <;> rfl

/-- No rows make a heap. -/
theorem heap_empty {T : Type} (lt : T → T → Bool) {rows : List (Option T)}
    (h : ∀ i, NetHeap.get rows i = none) : NetHeap.Heap lt rows 0 :=
  { le := Nat.zero_le _
    full := fun i hi => absurd hi (Nat.not_lt_zero i)
    vacant := fun i _ => h i
    order := fun i hi => absurd hi (Nat.not_lt_zero i) }

/-- A fresh `Ranked` is a `Ranked` over its ids. -/
theorem fresh_rinv (lt : U128 → U128 → Bool) {r : NetRanked.Rk} {n : Nat} (h : Fresh r n) :
    NetRanked.RInv lt r n := by
  have hrow : ∀ id, NetRanked.rowOf r id = none := by
    intro id; simp [NetRanked.rowOf, empty_get h.rows_empty]
  have hkey : ∀ id, NetRanked.keyOf r id = none := fun id => empty_get h.times_empty id
  have hlinks : NetRanked.Links r n :=
    { rows_len := h.rows_len
      times_len := h.times_len
      le := by rw [h.len_zero]; exact Nat.zero_le _
      cap := h.order_len
      fwd := fun i hi => by have := h.len_zero; omega
      bwd := fun id i e => by rw [hrow] at e; cases e
      keyed := fun id => by rw [hkey, hrow]; rfl
      outside := fun id _ => hrow id }
  have hks : NetRanked.ks r = [] := by simp [NetRanked.ks, h.len_zero]
  exact
    { links := hlinks
      heap := by rw [hks, h.len_zero]; exact heap_empty lt (fun i => by simp [NetHeap.get]) }

/-- Over exactly the memory the configuration needs, `Network::new` makes a
machine that stands for the initial state. -/
theorem new_inv (cfg : NetSetup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (memory : Tables) (hlanes : memory.lanes.val.length = c.links.length)
    (hrows : ∀ t (ht : t < memory.lanes.val.length),
      (memory.lanes.val[t]).rows.val.length = roomOf c t)
    (horder : memory.order.val.length = c.links.length)
    (hplaces : memory.places.val.length = c.links.length)
    (htimes : memory.times.val.length = c.links.length) :
    fictionet_network.Network.new mem cfg memory ⦃ r => ∃ m : Net, r = some m ∧
      Inv c m (NetworkSpec.initial c) ∧ m.config = cfg ⦄ := by
  apply WP.spec_mono (new_spec cfg c h memory (by omega)
    (fun t ht _ _ => by rw [hrows t ht]) (by omega) (by omega) (by omega))
  rintro r ⟨m, rfl, hp⟩
  refine ⟨m, rfl, ?_, hp.config_eq⟩
  have hcfg := hp.config_eq
  have hfp := hp.firsts_post
  have hfresh : Fresh m.firsts c.links.length :=
    { len_zero := hfp.len_zero
      order_len := by rw [hfp.order_eq]; exact horder
      rows_len := by rw [hfp.rows_len]; exact hplaces
      times_len := by rw [hfp.times_len]; exact htimes
      rows_empty := hfp.rows_empty
      times_empty := hfp.times_empty }
  have hkey : ∀ t, NetRanked.keyOf m.firsts t = none := fun t => empty_get hfp.times_empty t
  have hml : m.lanes.val.length = c.links.length := by rw [hp.lanes_len, hlanes]
  have hempty : ∀ t (ht : t < m.lanes.val.length),
      (m.lanes.val[t]).scheduled.val = 0 ∧ (m.lanes.val[t]).rows.val.length = roomOf c t ∧
        ∀ i, NetHeap.get (m.lanes.val[t]).rows.val i = none := by
    intro t ht
    have ht0 : t < c.links.length := by omega
    have htm : t < memory.lanes.val.length := by omega
    have he := hp.lanes_emptied t ht0 ht htm
    have hr := hrows t htm
    refine ⟨he.scheduled_zero, by rw [he.rows_len, hr], fun i => ?_⟩
    simp only [NetHeap.get, he.rows_at i]
    by_cases hi : i < roomOf c t
    · rw [iteT hi]; rfl
    · rw [iteF hi, List.getElem?_eq_none (by omega)]; rfl
  refine
    { config := by rw [hcfg]; exact h
      lanes_len := hml
      lane_len := fun t ht => (hempty t ht).2.1
      firsts := fresh_rinv _ hfresh
      now := hp.now_zero
      taken := hp.taken_zero
      delivered := hp.delivered_zero
      drops := hp.drops_zero
      held := hp.held_zero
      lanes := fun t ht => ?_ }
  obtain ⟨s0, _, rows0⟩ := hempty t ht
  exact
    { heap := by rw [s0]; exact heap_empty _ rows0
      rows := by rw [s0]; simp [NetHeap.contents, NetModel.dueOf, NetworkSpec.initial]
      count := by rw [s0]; simp [NetworkSpec.occupancy, NetworkSpec.initial]
      first := by rw [hkey, rows0]; rfl }

/-! ## Loading a configuration -/

/-- A natural number as a machine integer, when it fits. -/
def scalarOf (ty : UScalarTy) (n : Nat) : Option (UScalar ty) :=
  if h : n < 2 ^ ty.numBits then some (UScalar.ofNatCore n h) else none

theorem scalarOf_fits {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    ∃ x, scalarOf ty n = some x ∧ x.val = n :=
  ⟨UScalar.ofNatCore n h, by simp [scalarOf, h], rfl⟩

theorem lt_usize {n : Nat} (h : n ≤ Usize.max) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 := Usize.max_def
  have h2 : Usize.numBits = UScalarTy.Usize.numBits := Usize.numBits_def
  rw [h2] at h1
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

def need {α : Type} : Option α → Result α
  | some a => ok a
  | none => fail .panic

/-- A list as a slice, as much of it as a slice holds. -/
def sliceOf {α : Type} (l : List α) : Slice α := Slice.from (l.take Usize.max) (by simp)

theorem sliceOf_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (sliceOf l).val = l := by
  simp [sliceOf, List.take_of_length_le h]

def zeroLink : fictionet_network.setup.Link :=
  fictionet_network.setup.Link.mk 0#u64 0#usize

def zeroPrefix : fictionet_core.addresses.Prefix :=
  fictionet_core.addresses.Prefix.mk (.V4 (core.num.U32.to_be_bytes 0#u32)) 0#u8

def linkOf (l : NetworkSpec.Link) : Option fictionet_network.setup.Link :=
  match scalarOf .U64 l.delay, scalarOf .Usize l.holds with
  | some d, some h => some (fictionet_network.setup.Link.mk d h)
  | _, _ => none

def addressOf : NetworkSpec.Address → Option fictionet_core.addresses.Address
  | .v4 n => (scalarOf .U32 n).map (fun x => .V4 (core.num.U32.to_be_bytes x))
  | .v6 n => (scalarOf .U128 n).map (fun x => .V6 (core.num.U128.to_be_bytes x))

def attachAll : NetSetup.Config → List NetworkSpec.Link → Result NetSetup.Config
  | cfg, [] => ok cfg
  | cfg, l :: ls => do
    let link ← need (linkOf l)
    let (_, cfg) ← fictionet_network.setup.Config.attach mem cfg link
    attachAll cfg ls

def routeAll : NetSetup.Config → List NetworkSpec.Route → Result NetSetup.Config
  | cfg, [] => ok cfg
  | cfg, r :: rs => do
    let address ← need (addressOf r.network.address)
    let length ← need (scalarOf .U8 r.network.length)
    let port ← need (scalarOf .Usize r.port)
    let p ← fictionet_core.addresses.Prefix.new address length
    let p ← need p
    let (b, cfg) ← fictionet_network.setup.Config.route mem cfg p port
    if b then routeAll cfg rs else fail .panic

def gatewayAll : NetSetup.Config → List NetworkSpec.Port → Result NetSetup.Config
  | cfg, [] => ok cfg
  | cfg, g :: gs => do
    let port ← need (scalarOf .Usize g)
    let (b, cfg) ← fictionet_network.setup.Config.mark_gateway mem cfg port
    if b then gatewayAll cfg gs else fail .panic

/-- The rows of memory, by `Size`, a configuration's setup is given: each row
starts as anything, here a zero link, no gateway, the default route and a
leaf. -/
def setupOf (size : fictionet_network.setup.Size) : Setup :=
  fictionet_network.setup.Setup.mk
    (sliceOf (List.replicate size.ports.val zeroLink))
    (sliceOf (List.replicate size.ports.val false))
    (sliceOf (List.replicate size.routes.val (zeroPrefix, 0#usize)))
    (sliceOf (List.replicate size.v4_nodes.val fictionet_network.lookup.Node.LEAF))
    (sliceOf (List.replicate size.v6_nodes.val fictionet_network.lookup.Node.LEAF))

/-- The configuration, built over the memory it is given with the translated
setup calls. -/
def buildOver (c : NetworkSpec.Config) (memory : Setup) : Result NetSetup.Config := do
  let cfg ← fictionet_network.setup.Config.new mem memory
  let cfg ← need cfg
  let cfg ← attachAll cfg c.links
  let cfg ← routeAll cfg c.routes
  gatewayAll cfg c.gateways

/-- The spec's configuration, built with the translated setup calls over the
memory the translated `Size::of` says it needs. -/
def build (c : NetworkSpec.Config) : Result NetSetup.Config := do
  let ports ← need (scalarOf .Usize c.links.length)
  let v4 ← need (scalarOf .Usize (routesOf false c.routes))
  let v6 ← need (scalarOf .Usize (routesOf true c.routes))
  let size ← fictionet_network.setup.Size.of ports v4 v6
  let size ← need size
  buildOver c (setupOf size)

/-- The network's own memory for a configuration: a lane per link with a row
for each packet it holds, and a row per link in each part of `firsts`. -/
def tablesOf (c : NetworkSpec.Config) : Tables :=
  fictionet_network.Tables.mk
    (sliceOf (c.links.map (fun l => fictionet_network.Lane.mk (sliceOf (List.replicate l.holds none)) 0#usize)))
    (sliceOf (List.replicate c.links.length 0#usize))
    (sliceOf (List.replicate c.links.length none))
    (sliceOf (List.replicate c.links.length none))

/-- The configuration's sizes fit a machine word. -/
structure Room (c : NetworkSpec.Config) : Prop where
  links_fit : c.links.length ≤ Usize.max
  v4_fit : routesOf false c.routes ≤ (Usize.max - 1) / 32
  v6_fit : routesOf true c.routes ≤ (Usize.max - 1) / 128
  routes_fit : routesOf false c.routes + routesOf true c.routes ≤ Usize.max
  holds_fit : ∀ l ∈ c.links, l.holds ≤ Usize.max

instance (c : NetworkSpec.Config) : Decidable (Room c) :=
  if h1 : c.links.length ≤ Usize.max then
    if h2 : routesOf false c.routes ≤ (Usize.max - 1) / 32 then
      if h3 : routesOf true c.routes ≤ (Usize.max - 1) / 128 then
        if h4 : routesOf false c.routes + routesOf true c.routes ≤ Usize.max then
          if h5 : ∀ l ∈ c.links, l.holds ≤ Usize.max then
            isTrue { links_fit := h1, v4_fit := h2, v6_fit := h3, routes_fit := h4, holds_fit := h5 }
          else isFalse (fun h => h5 h.holds_fit)
        else isFalse (fun h => h4 h.routes_fit)
      else isFalse (fun h => h3 h.v6_fit)
    else isFalse (fun h => h2 h.v4_fit)
  else isFalse (fun h => h1 h.links_fit)

/-- Postcondition of `buildOver`: `CInv` holds and all memory capacities match `memory`. -/
structure BuildOverPost (c : NetworkSpec.Config) (memory : Setup) (cfg : NetSetup.Config) : Prop where
  inv : CInv cfg c
  links_cap : cfg.links.val.length = memory.links.val.length
  gateways_cap : cfg.gateways.val.length = memory.gateways.val.length
  routes_cap : cfg.routing.routes.val.length = memory.routes.val.length
  v4_cap : cfg.routing.v4.val.length = memory.v4.val.length
  v6_cap : cfg.routing.v6.val.length = memory.v6.val.length

/-- The configuration's memory is the memory `Size::of` says it needs. -/
structure Sized (cfg : NetSetup.Config) (c : NetworkSpec.Config) : Prop where
  links : cfg.links.val.length = c.links.length
  gateways : cfg.gateways.val.length = c.links.length
  routes : cfg.routing.routes.val.length = c.routes.length
  v4 : cfg.routing.v4.val.length = 1 + 32 * routesOf false c.routes
  v6 : cfg.routing.v6.val.length = 1 + 128 * routesOf true c.routes

/-- `tablesOf c` has exactly the lane and ranked-heap capacities `new_inv` asks for. -/
structure TablesFit (c : NetworkSpec.Config) (t : Tables) : Prop where
  lanes_len : t.lanes.val.length = c.links.length
  lane_rows : ∀ i (hi : i < t.lanes.val.length), (t.lanes.val[i]).rows.val.length = roomOf c i
  order_len : t.order.val.length = c.links.length
  places_len : t.places.val.length = c.links.length
  times_len : t.times.val.length = c.links.length

/-- Postcondition of `create_spec`. -/
structure CreatePost (c : NetworkSpec.Config) (m : Net) : Prop where
  inv : Inv c m (NetworkSpec.initial c)
  built : build c = ok m.config
  sized : Sized m.config c

theorem routesOf_app (six : Bool) (a b : List NetworkSpec.Route) :
    routesOf six (a ++ b) = routesOf six a + routesOf six b := by
  simp [routesOf, List.filter_append]

theorem routesOf_cons (six : Bool) (r : NetworkSpec.Route) (rs : List NetworkSpec.Route) :
    routesOf six (r :: rs) = (if Fam six r.network.address then 1 else 0) + routesOf six rs := by
  unfold routesOf
  rw [List.filter_cons]
  split <;> simp_all; omega

theorem attachAll_spec (c0 : NetworkSpec.Config) :
    ∀ (ls : List NetworkSpec.Link) (cfg : NetSetup.Config), CInv cfg c0 →
      c0.links.length + ls.length ≤ cfg.links.val.length →
      c0.links.length + ls.length ≤ cfg.gateways.val.length →
      (∀ l ∈ ls, l.delay < NetworkSpec.Limit ∧ l.holds < NetworkSpec.Limit) →
      (∀ l ∈ ls, l.holds ≤ Usize.max) →
      attachAll cfg ls ⦃ r => CInv r { c0 with links := c0.links ++ ls } ∧ SameMemory r cfg ⦄ := by
  intro ls
  induction ls generalizing c0 with
  | nil =>
    intro cfg h _ _ _ _
    simp only [attachAll, spec_ok, List.append_nil]
    exact ⟨h, SameMemory.refl _⟩
  | cons l ls ih =>
    intro cfg h hl hg hv hfit
    obtain ⟨hd, _⟩ := hv l (by simp)
    obtain ⟨d, hd', hdv⟩ := scalarOf_fits (ty := .U64) (n := l.delay)
      (by simpa [NetworkSpec.Limit] using hd)
    obtain ⟨k, hk', hkv⟩ := scalarOf_fits (ty := .Usize) (n := l.holds)
      (lt_usize (hfit l (by simp)))
    simp only [attachAll, linkOf, hd', hk', need, bind_ok]
    let link : fictionet_network.setup.Link := fictionet_network.setup.Link.mk d k
    apply WP.spec_bind (attach_spec cfg c0 h link)
    intro res hres
    obtain ⟨o, cfg1⟩ := res
    obtain ⟨hsm, _, hsome, hroom⟩ := hres
    simp only [List.length_cons] at hl hg
    obtain ⟨port, e⟩ := Option.isSome_iff_exists.mp (hroom (by omega) (by omega))
    obtain ⟨_, h1⟩ := hsome port e
    have hlink : specLink link = l := by
      cases l; simp [link, specLink, hdv, hkv]
    rw [hlink] at h1
    apply WP.spec_mono (ih _ cfg1 h1 (by simp; rw [hsm.links]; omega)
      (by simp; rw [hsm.gateways]; omega) (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (fun x hx => hfit x (List.mem_cons_of_mem _ hx)))
    rintro r ⟨hr, hm⟩
    exact ⟨by simpa using hr, hm.trans hsm⟩

theorem routeAll_spec (c0 : NetworkSpec.Config) :
    ∀ (rs : List NetworkSpec.Route) (cfg : NetSetup.Config), CInv cfg c0 →
      c0.routes.length + rs.length ≤ cfg.routing.routes.val.length →
      1 + 32 * routesOf false (c0.routes ++ rs) ≤ cfg.routing.v4.val.length →
      1 + 128 * routesOf true (c0.routes ++ rs) ≤ cfg.routing.v6.val.length →
      c0.links.length ≤ Usize.max →
      (∀ r ∈ rs, r.network.Valid ∧ r.port < c0.links.length) →
      routeAll cfg rs ⦃ r => CInv r { c0 with routes := c0.routes ++ rs } ∧ SameMemory r cfg ⦄ := by
  intro rs
  induction rs generalizing c0 with
  | nil =>
    intro cfg h _ _ _ _ _
    simp only [routeAll, spec_ok, List.append_nil]
    exact ⟨h, SameMemory.refl _⟩
  | cons r rs ih =>
    intro cfg h hroom h4 h6 hlinks hv
    obtain ⟨⟨hav, hlw⟩, hport⟩ := hv r (by simp)
    obtain ⟨⟨address, length⟩, port⟩ := r
    have hw : length ≤ 128 := by
      cases address <;> simp [NetworkSpec.Address.width] at hlw <;> omega
    obtain ⟨a, ha, hav'⟩ : ∃ a, addressOf address = some a ∧ NetHeader.specAddress a = address := by
      cases address with
      | v4 n =>
        have : n < 2 ^ 32 := by simpa [NetworkSpec.Address.Valid, NetworkSpec.Address.value,
          NetworkSpec.Address.width] using hav
        obtain ⟨x, hx, hxv⟩ := scalarOf_fits (ty := .U32) (n := n) (by simpa using this)
        exact ⟨.V4 (core.num.U32.to_be_bytes x), by simp [addressOf, hx],
          by simp [NetHeader.specAddress, AddressOctets.u32_from_to, hxv]⟩
      | v6 n =>
        have : n < 2 ^ 128 := by simpa [NetworkSpec.Address.Valid, NetworkSpec.Address.value,
          NetworkSpec.Address.width] using hav
        obtain ⟨x, hx, hxv⟩ := scalarOf_fits (ty := .U128) (n := n) (by simpa using this)
        exact ⟨.V6 (core.num.U128.to_be_bytes x), by simp [addressOf, hx],
          by simp [NetHeader.specAddress, AddressOctets.u128_from_to, hxv]⟩
    obtain ⟨len, hl, hlv⟩ := scalarOf_fits (ty := .U8) (n := length) (by show length < 2 ^ 8; omega)
    obtain ⟨p, hp, hpv⟩ := scalarOf_fits (ty := .Usize) (n := port)
      (lt_usize (Nat.le_of_lt (Nat.lt_of_lt_of_le hport hlinks)))
    simp only [routeAll, ha, hl, hp, need, bind_ok]
    have hlenw : len.val ≤ (NetHeader.specAddress a).width := by rw [hav', hlv]; exact hlw
    apply WP.spec_bind (WireEffectCore.prefix_new_spec a len)
    intro o ho
    obtain ⟨hsome, _⟩ := ho
    obtain ⟨pref, hpref, hpa, hpl⟩ := hsome hlenw
    subst hpref
    simp only [bind_ok]
    have hroute : specRoute (pref, p) = ⟨⟨address, length⟩, port⟩ := by
      simp [specRoute, hpa, hpl, hav', hlv, hpv]
    have hadded : cfg.routing.added.val = c0.routes.length := by
      have := congrArg List.length h.routes
      simp only [List.length_map, addedOf, List.length_take] at this
      have := h.routing.added
      omega
    simp only [List.length_cons] at hroom
    have h4o := h4
    have h6o := h6
    rw [routesOf_app, routesOf_cons] at h4 h6
    have room : RouteRoom cfg pref := by
      refine ⟨by omega, fun f => ?_, fun f => ?_⟩
      · have := h.v4
        simp only [hpa, hav'] at f
        rw [iteT f] at h4
        omega
      · have := h.v6
        simp only [hpa, hav'] at f
        rw [iteT f] at h6
        omega
    apply WP.spec_bind (route_spec cfg c0 h pref p (by rw [hroute]; exact ⟨hav, hlw⟩))
    intro res hres
    obtain ⟨b, cfg1⟩ := res
    obtain ⟨hsm, _, htrue, hb⟩ := hres
    have hbt := hb (by rw [hpv]; exact hport) room
    subst hbt
    obtain ⟨_, h1⟩ := htrue rfl
    rw [hroute] at h1
    change routeAll cfg1 rs ⦃ _ ⦄
    apply WP.spec_mono (ih _ cfg1 h1 (by simp; rw [hsm.routes]; omega)
      (by rw [hsm.v4]; simpa using h4o) (by rw [hsm.v6]; simpa using h6o)
      hlinks (fun x hx => hv x (List.mem_cons_of_mem _ hx)))
    rintro r ⟨hr, hm⟩
    exact ⟨by simpa using hr, hm.trans hsm⟩

theorem gatewayAll_spec (c0 : NetworkSpec.Config) :
    ∀ (gs : List NetworkSpec.Port) (cfg : NetSetup.Config), CInv cfg c0 →
      c0.links.length ≤ Usize.max → (∀ g ∈ gs, g < c0.links.length) →
      gatewayAll cfg gs ⦃ r =>
        CInv r { c0 with gateways := c0.gateways ++ gs } ∧ SameMemory r cfg ⦄ := by
  intro gs
  induction gs generalizing c0 with
  | nil =>
    intro cfg h _ _
    simp only [gatewayAll, spec_ok, List.append_nil]
    exact ⟨h, SameMemory.refl _⟩
  | cons g gs ih =>
    intro cfg h hlinks hv
    have hg := hv g (by simp)
    obtain ⟨p, hp, hpv⟩ := scalarOf_fits (ty := .Usize) (n := g)
      (lt_usize (Nat.le_of_lt (Nat.lt_of_lt_of_le hg hlinks)))
    simp only [gatewayAll, hp, need, bind_ok]
    apply WP.spec_bind (mark_gateway_spec cfg c0 h p)
    intro res hres
    obtain ⟨b, cfg1⟩ := res
    obtain ⟨hsm, hpost, _⟩ := hres
    obtain ⟨hb, h1⟩ := hpost (by rw [hpv]; exact hg)
    subst hb
    rw [hpv] at h1
    change gatewayAll cfg1 gs ⦃ _ ⦄
    apply WP.spec_mono (ih _ cfg1 h1 hlinks (fun x hx => hv x (List.mem_cons_of_mem _ hx)))
    rintro r ⟨hr, hm⟩
    exact ⟨by simpa using hr, hm.trans hsm⟩

/-- Every route is of one family. -/
theorem routesOf_split (rs : List NetworkSpec.Route) :
    routesOf false rs + routesOf true rs = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [routesOf_cons, routesOf_cons, List.length_cons]
    cases r.network.address <;> simp [Fam] <;> omega

/-- The setup calls never refuse a valid configuration over memory at least
as large as `Size::of` says it needs, and they build it. -/
theorem buildOver_spec (c : NetworkSpec.Config) (valid : c.Valid) (memory : Setup)
    (hlinks : c.links.length ≤ memory.links.val.length)
    (hgateways : c.links.length ≤ memory.gateways.val.length)
    (hroutes : c.routes.length ≤ memory.routes.val.length)
    (hv4 : 1 + 32 * routesOf false c.routes ≤ memory.v4.val.length)
    (hv6 : 1 + 128 * routesOf true c.routes ≤ memory.v6.val.length)
    (hholds : ∀ l ∈ c.links, l.holds ≤ Usize.max) :
    buildOver c memory ⦃ cfg => BuildOverPost c memory cfg ⦄ := by
  obtain ⟨vl, vr, vg⟩ := valid
  have fits : c.links.length ≤ Usize.max := Nat.le_trans hlinks memory.links.property
  unfold buildOver
  step with NetSetup.new_spec memory as ⟨o, hiff, hpost⟩
  obtain ⟨cfg0, rfl⟩ := Option.isSome_iff_exists.mp (hiff.2 ⟨by omega, by omega⟩)
  have hp0 := hpost _ rfl
  simp only [need, bind_ok]
  step with attachAll_spec empty c.links cfg0 hp0.inv (by simp [empty]; rw [hp0.links_eq]; omega)
    (by simp [empty]; rw [hp0.gateways_eq]; omega) vl hholds as ⟨cfg1, h1, s1⟩
  simp only [empty, List.nil_append] at h1
  step with routeAll_spec _ c.routes cfg1 h1 (by simp; rw [s1.routes, hp0.routes_eq]; omega)
    (by simp; rw [s1.v4, hp0.v4_cap]; omega) (by simp; rw [s1.v6, hp0.v6_cap]; omega) fits vr
    as ⟨cfg2, h2, s2⟩
  simp only [List.nil_append] at h2
  apply WP.spec_mono (gatewayAll_spec _ c.gateways cfg2 h2 fits vg)
  rintro cfg3 ⟨h3, s3⟩
  have s := s3.trans (s2.trans s1)
  simp only [List.nil_append] at h3
  exact
    { inv := h3
      links_cap := by rw [s.links, hp0.links_eq]
      gateways_cap := by rw [s.gateways, hp0.gateways_eq]
      routes_cap := by rw [s.routes, hp0.routes_eq]
      v4_cap := by rw [s.v4, hp0.v4_cap]
      v6_cap := by rw [s.v6, hp0.v6_cap] }

theorem sliceOf_replicate {α : Type} (n : Nat) (a : α) (h : n ≤ Usize.max) :
    (sliceOf (List.replicate n a)).val.length = n := by
  rw [sliceOf_val (by simpa using h), List.length_replicate]

/-- `build` builds every valid configuration with room, over exactly the
memory `Size::of` says it needs. -/
theorem build_spec (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    build c ⦃ cfg => CInv cfg c ∧ Sized cfg c ⦄ := by
  obtain ⟨ports, hp, hpv⟩ := scalarOf_fits (ty := .Usize) (lt_usize room.links_fit)
  obtain ⟨v4, h4, h4v⟩ := scalarOf_fits (ty := .Usize) (n := routesOf false c.routes)
    (lt_usize (by have := room.v4_fit; omega))
  obtain ⟨v6, h6, h6v⟩ := scalarOf_fits (ty := .Usize) (n := routesOf true c.routes)
    (lt_usize (by have := room.v6_fit; omega))
  unfold build
  simp only [hp, h4, h6, need, bind_ok]
  apply WP.spec_bind (size_of_spec ports v4 v6 (by have := room.v4_fit; omega)
    (by have := room.v6_fit; omega) (by have := room.routes_fit; omega))
  intro o ho
  obtain ⟨size, rfl, hs⟩ := ho
  dsimp only
  rw [bind_ok]
  have split := routesOf_split c.routes
  have sp' : size.ports.val = c.links.length := by rw [hs.ports_eq, hpv]
  have sr : size.routes.val = routesOf false c.routes + routesOf true c.routes := by
    rw [hs.routes_eq, h4v, h6v]
  have s4 : size.v4_nodes.val = 1 + 32 * routesOf false c.routes := by
    rw [hs.v4_nodes_eq, h4v]
  have s6 : size.v6_nodes.val = 1 + 128 * routesOf true c.routes := by
    rw [hs.v6_nodes_eq, h6v]
  have l1 := sliceOf_replicate size.ports.val zeroLink (by scalar_tac)
  have l2 := sliceOf_replicate size.ports.val false (by scalar_tac)
  have l3 := sliceOf_replicate size.routes.val (zeroPrefix, 0#usize) (by scalar_tac)
  have l4 := sliceOf_replicate size.v4_nodes.val fictionet_network.lookup.Node.LEAF (by scalar_tac)
  have l5 := sliceOf_replicate size.v6_nodes.val fictionet_network.lookup.Node.LEAF (by scalar_tac)
  apply WP.spec_mono (buildOver_spec c valid (setupOf size) (by simp only [setupOf]; omega)
    (by simp only [setupOf]; omega) (by simp only [setupOf]; omega)
    (by simp only [setupOf]; omega) (by simp only [setupOf]; omega) room.holds_fit)
  intro cfg hbo
  have e1 := hbo.links_cap
  have e2 := hbo.gateways_cap
  have e3 := hbo.routes_cap
  have e4 := hbo.v4_cap
  have e5 := hbo.v6_cap
  simp only [setupOf] at e1 e2 e3 e4 e5
  exact
    ⟨hbo.inv,
      { links := by omega
        gateways := by omega
        routes := by omega
        v4 := by omega
        v6 := by omega }⟩

/-- The network's own memory for a configuration with room is the memory
`new_inv` asks for. -/
theorem tablesOf_spec (c : NetworkSpec.Config) (room : Room c) : TablesFit c (tablesOf c) := by
  have lanes : (tablesOf c).lanes.val =
      c.links.map (fun l => fictionet_network.Lane.mk (sliceOf (List.replicate l.holds none)) 0#usize) :=
    sliceOf_val (by simpa using room.links_fit)
  refine
    { lanes_len := by rw [lanes, List.length_map]
      lane_rows := fun t ht => ?_
      order_len := sliceOf_replicate _ _ room.links_fit
      places_len := sliceOf_replicate _ _ room.links_fit
      times_len := sliceOf_replicate _ _ room.links_fit }
  have ht' : t < c.links.length := by rw [lanes, List.length_map] at ht; exact ht
  simp only [lanes, List.getElem_map, roomOf, List.getElem?_eq_getElem ht', Option.map_some,
    Option.getD_some]
  exact sliceOf_replicate _ _ (room.holds_fit _ (List.getElem_mem ht'))

/-! ## `create` -/

/-- A call's value, if it returns one. -/
def toOption {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok a => some a
  | _ => none

theorem toOption_eq {α : Type} {r : Result α} {a : α} (e : toOption r = some a) : r = ok a := by
  cases r with
  | ret x => simp only [toOption, Result.match.ok, Option.some.injEq] at e; rw [e]
  | vis i k => simp [toOption, Result.match.vis] at e
  | div => simp [toOption, Result.match.div] at e

theorem toOption_spec {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ x => p x ⦄) :
    ∃ a, toOption r = some a ∧ p a := by
  cases r with
  | ret x => exact ⟨x, by simp [toOption, Result.match.ok], (spec_ok x).1 h⟩
  | vis i k => exact absurd h (by simp [spec_vis])
  | div => exact absurd h (by simp [spec_div])

/-- Creating: a configuration with room, built over the memory `Size::of`
says it needs and handed, with the network's own memory, to `Network::new`. -/
def create (c : NetworkSpec.Config) : Option Net :=
  if Room c then
    (toOption (do
      let cfg ← build c
      fictionet_network.Network.new mem cfg (tablesOf c))).join
  else none

theorem create_spec (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    (do
      let cfg ← build c
      fictionet_network.Network.new mem cfg (tablesOf c)) ⦃ r =>
      ∃ m : Net, r = some m ∧ CreatePost c m ⦄ := by
  have hb := build_spec c valid room
  obtain ⟨cfg, hcfg, hc, hs⟩ := toOption_spec hb
  rw [toOption_eq hcfg, bind_ok]
  have tf := tablesOf_spec c room
  apply WP.spec_mono (new_inv cfg c hc (tablesOf c) tf.lanes_len tf.lane_rows tf.order_len
    tf.places_len tf.times_len)
  rintro r ⟨m, rfl, inv, e⟩
  exact ⟨m, rfl, { inv := inv, built := by rw [e]; exact toOption_eq hcfg, sized := by rw [e]; exact hs }⟩

/-- A machine `create` gives stands for the initial state, and its
configuration is the one `build` builds, over the memory `Size::of` says it
needs. -/
theorem created (c : NetworkSpec.Config) (valid : c.Valid) (m : Net) (made : create c = some m) :
    Inv c m (NetworkSpec.initial c) ∧ build c = ok m.config ∧ Sized m.config c := by
  unfold create at made
  split at made
  · rename_i room
    obtain ⟨r, hr, hcp⟩ := toOption_spec (create_spec c valid room)
    obtain ⟨m', e, hpost⟩ := hcp
    rw [hr, Option.join, e] at made
    cases made
    exact ⟨hpost.inv, hpost.built, hpost.sized⟩
  · cases made

/-- A valid configuration with room is created. -/
theorem creates (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    ∃ m, create c = some m := by
  obtain ⟨r, hr, hcp⟩ := toOption_spec (create_spec c valid room)
  obtain ⟨m, e, _⟩ := hcp
  refine ⟨m, ?_⟩
  simp only [create, room, ite_true, hr, e]
  rfl

/-- A configuration every 32-bit machine can index has room. -/
theorem small_room (c : NetworkSpec.Config) (small : c.Small) : Room c := by
  obtain ⟨sl, sr, sh⟩ := small
  have hb : 4294967295 ≤ Usize.max := by scalar_tac
  have split := routesOf_split c.routes
  exact
    { links_fit := by omega
      v4_fit := by omega
      v6_fit := by omega
      routes_fit := by omega
      holds_fit := fun l hl => by have := sh l hl; omega }

#print axioms new_inv
#print axioms buildOver_spec
#print axioms build_spec
#print axioms created
#print axioms creates
#print axioms small_room

end NetCreate
