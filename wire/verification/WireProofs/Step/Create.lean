module

public import WireProofs.Lemmas.Model

@[expose] public section

/-! # Creating a machine

`Network::new` over the caller's memory, and `create`, which loads a spec
configuration the way a world does: it asks the translated `Size::of` how
much memory the configuration needs, makes that memory, builds the
configuration with the translated setup calls (`attach`, `route`,
`mark_gateway`) and hands it, with the network's own memory, to the
translated `Network::new`. The adapter only converts: natural numbers to
machine integers, the spec's records to the translation's.

Two results. Over any memory at least as large as the configuration needs,
the setup calls and `Network::new` never refuse (`build_spec`, `new_some`).
Over exactly that memory, the machine stands for the spec's initial state
(`new_inv`, `created`). The loader needs the configuration's sizes to fit a
machine word (`Room`); the spec's portable floor does (`small_room`), and
every valid configuration within it is created (`creates`).
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetLookupBuild NetModel
open fictionet_codec.machine

namespace NetCreate

/-! ## `prepare` -/

theorem prepare_loop_unfold (cfg : NetSetup.Config) (lanes : Slice Lane) (ports port : Usize) :
    fictionet_network.prepare_loop mem cfg lanes ports port =
      Std.bind (fictionet_network.prepare_loop.body mem cfg ports lanes port) (fun r =>
        match r with
        | cont x => fictionet_network.prepare_loop mem cfg x.1 ports x.2
        | done x => ok x) := by
  unfold fictionet_network.prepare_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

/-- A lane as `prepare` leaves it: nothing scheduled, the first `holds`
rows empty, and the rest as they were. -/
def Emptied (holds : Nat) (before after : Lane) : Prop :=
  after.scheduled.val = 0 ∧ after.rows.val.length = before.rows.val.length ∧
    ∀ i, after.rows.val[i]? = if i < holds then some none else before.rows.val[i]?

/-- Each lane of a port from `port` on has a row for each packet its link
holds. -/
def Roomy (c : NetworkSpec.Config) (lanes : Slice Lane) (port : Nat) : Prop :=
  ∀ t (ht : t < lanes.val.length), port ≤ t → t < c.links.length →
    roomOf c t ≤ (lanes.val[t]).rows.val.length

theorem link_holds (cfg : NetSetup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (port : Usize) (hp : port.val < c.links.length) :
    fictionet_network.setup.Config.link mem cfg port ⦃ o =>
      ∃ l, o = some l ∧ l.holds.val = roomOf c port.val ⦄ := by
  apply WP.spec_mono (link_spec cfg c h port)
  intro o ho
  cases o with
  | none =>
    rw [Option.map_none, eq_comm, List.getElem?_eq_none_iff] at ho
    omega
  | some l =>
    refine ⟨l, rfl, ?_⟩
    simp only [roomOf, ← ho, Option.map_some, Option.getD_some, specLink]

/-- The loop empties the lanes of the ports from `port` on and leaves the
others. -/
theorem prepare_loop_spec (cfg : NetSetup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (ports : Usize) (hports : ports.val = c.links.length) :
    ∀ (n : Nat) (lanes : Slice Lane) (port : Usize), ports.val - port.val = n →
      port.val ≤ ports.val → ports.val ≤ lanes.val.length → Roomy c lanes port.val →
      fictionet_network.prepare_loop mem cfg lanes ports port ⦃ r =>
        r.1 = true ∧ r.2.val.length = lanes.val.length ∧
        ∀ t (ht : t < lanes.val.length) (ht' : t < r.2.val.length),
          (port.val ≤ t → t < ports.val →
            Emptied (roomOf c t) (lanes.val[t]) (r.2.val[t])) ∧
          (¬ (port.val ≤ t ∧ t < ports.val) → r.2.val[t] = lanes.val[t]) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro lanes port hn hle hlen hroomy
    rw [prepare_loop_unfold]
    simp only [fictionet_network.prepare_loop.body]
    have hge : ¬ port < ports := by scalar_tac
    simp only [hge, ↓reduceIte, bind_ok]
    rw [spec_ok]
    exact ⟨rfl, rfl, fun t ht ht' => ⟨fun h1 h2 => by omega, fun _ => rfl⟩⟩
  | succ n ih =>
    intro lanes port hn hle hlen hroomy
    rw [prepare_loop_unfold]
    simp only [fictionet_network.prepare_loop.body]
    have hlt : port < ports := by scalar_tac
    have hpl : port.val < c.links.length := by scalar_tac
    simp only [hlt, ↓reduceIte]
    step with link_holds cfg c h port hpl as ⟨o, l, ho, hl⟩
    subst ho
    simp only [bind_ok, mem, asMut_ok, uncurry_apply_pair]
    have hpt : port.val < lanes.val.length := by omega
    rw [index_mut_eq lanes port hpt]
    simp only [bind_ok, uncurry_apply_pair]
    have hroom := hroomy port.val hpt (le_refl _) hpl
    step with NetRanked.vacate_spec (lanes.val[port.val]).rows l.holds as ⟨v, hb, hl1, hr1⟩
    rcases v with ⟨b, rows1⟩
    simp only at hb hl1 hr1 ⊢
    have hbt : b = true := by rw [hb]; simp; omega
    subst hbt
    simp only [uncurry_apply_pair, ↓reduceIte]
    step as ⟨port1, hport1⟩
    set lanes1 : Slice Lane := lanes.set port ⟨rows1, 0#usize⟩ with hlanes1
    have hlen1 : lanes1.val.length = lanes.val.length := by simp [lanes1, Slice.set_val_eq]
    apply WP.spec_mono (ih lanes1 port1 (by omega) (by omega) (by omega) (fun t ht h1 h2 => ?_))
    · rintro ⟨b2, r2⟩ ⟨hb2, hlen2, hr2⟩
      refine ⟨hb2, by rw [hlen2, hlen1], fun t ht ht' => ⟨fun h1 h2 => ?_, fun hout => ?_⟩⟩
      · by_cases htp : t = port.val
        · subst htp
          have ⟨_, keep⟩ := hr2 port.val (by omega) ht'
          rw [keep (by omega)]
          simp only [lanes1, Slice.set_val_eq, List.getElem_set_self]
          refine ⟨rfl, hl1, fun i => ?_⟩
          rw [hr1 i, hl]
          simp
        · have e := (hr2 t (by omega) ht').1 (by omega) h2
          simp only [lanes1, Slice.set_val_eq] at e
          rwa [List.getElem_set_ne (by omega)] at e
      · have ⟨_, keep⟩ := hr2 t (by omega) ht'
        rw [keep (by omega)]
        simp only [lanes1, Slice.set_val_eq]
        rw [List.getElem_set_ne (by omega)]
    · simp only [lanes1, Slice.set_val_eq] at ht ⊢
      rw [List.getElem_set_ne (by omega)]
      exact hroomy t (by simpa using ht) (by omega) h2

/-- `prepare` empties the lanes of every attached port, over lanes with a
row for each packet each link holds. -/
theorem prepare_spec (cfg : NetSetup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (lanes : Slice Lane) (hlen : c.links.length ≤ lanes.val.length) (hroomy : Roomy c lanes 0) :
    fictionet_network.prepare mem cfg lanes ⦃ r =>
      r.1 = true ∧ r.2.val.length = lanes.val.length ∧
      ∀ t (ht : t < lanes.val.length) (ht' : t < r.2.val.length),
        (t < c.links.length → Emptied (roomOf c t) (lanes.val[t]) (r.2.val[t])) ∧
        (c.links.length ≤ t → r.2.val[t] = lanes.val[t]) ⦄ := by
  unfold fictionet_network.prepare
  step with ports_spec cfg c h as ⟨ports, hports⟩
  split
  · rename_i hlt
    have : lanes.val.length < ports.val := by scalar_tac
    omega
  · apply WP.spec_mono (prepare_loop_spec cfg c h ports hports _ lanes 0#usize rfl (by simp)
      (by omega) (by simpa using hroomy))
    rintro r ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht ht' => ⟨fun hlt => (h3 t ht ht').1 (by simp) (by omega),
      fun hge => (h3 t ht ht').2 (by omega)⟩⟩

/-! ## `Network::new` -/

/-- A `Ranked` as `Ranked::new` gives it over `n` rows in each part: no id
has a row or a time. -/
def Fresh (r : NetRanked.Rk) (n : Nat) : Prop :=
  r.len.val = 0 ∧ r.order.val.length = n ∧ r.rows.val.length = n ∧ r.times.val.length = n ∧
    NetRanked.Empty r.rows.val ∧ NetRanked.Empty r.times.val

theorem empty_get {T : Type} {l : List (Option T)} (h : NetRanked.Empty l) (i : Nat) :
    (l[i]?).getD none = none := by
  rcases h i with e | e <;> rw [e] <;> rfl

/-- No rows make a heap. -/
theorem heap_empty {T : Type} (lt : T → T → Bool) {rows : List (Option T)}
    (h : ∀ i, NetHeap.get rows i = none) : NetHeap.Heap lt rows 0 :=
  ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ => h i,
    fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- A fresh `Ranked` is a `Ranked` over its ids. -/
theorem fresh_rinv (lt : U128 → U128 → Bool) {r : NetRanked.Rk} {n : Nat} (h : Fresh r n) :
    NetRanked.RInv lt r n := by
  obtain ⟨hl, ho, hr, ht, er, et⟩ := h
  have hrow : ∀ id, NetRanked.rowOf r id = none := by
    intro id; simp [NetRanked.rowOf, empty_get er]
  have hkey : ∀ id, NetRanked.keyOf r id = none := fun id => empty_get et id
  refine ⟨⟨hr, ht, by rw [hl]; exact Nat.zero_le _, ho, fun i hi => by omega,
    fun id i e => (by rw [hrow] at e; cases e), fun id => (by rw [hkey, hrow]; rfl),
    fun id _ => hrow id⟩, ?_⟩
  have hks : NetRanked.ks r = [] := by simp [NetRanked.ks, hl]
  rw [hks, hl]
  exact heap_empty lt (fun i => by simp [NetHeap.get])

/-- Over memory at least as large as the configuration needs, `Network::new`
makes a machine: the configuration given, the lanes emptied, a fresh
`firsts`, at time zero with every count zero. -/
theorem new_spec (cfg : NetSetup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (memory : Tables) (hlanes : c.links.length ≤ memory.lanes.val.length)
    (hroomy : Roomy c memory.lanes 0) (horder : c.links.length ≤ memory.order.val.length)
    (hplaces : c.links.length ≤ memory.places.val.length)
    (htimes : c.links.length ≤ memory.times.val.length) :
    fictionet_network.Network.new mem cfg memory ⦃ r => ∃ m : Net, r = some m ∧
      m.config = cfg ∧ m.lanes.val.length = memory.lanes.val.length ∧
      (∀ t (ht : t < c.links.length) (ht' : t < m.lanes.val.length),
        Emptied (roomOf c t) (memory.lanes.val[t]'(by omega)) (m.lanes.val[t])) ∧
      m.firsts.len.val = 0 ∧ m.firsts.order = memory.order ∧
      m.firsts.rows.val.length = memory.places.val.length ∧
      m.firsts.times.val.length = memory.times.val.length ∧
      NetRanked.Empty m.firsts.rows.val ∧ NetRanked.Empty m.firsts.times.val ∧
      m.at.val = 0 ∧ tval m.now = 0 ∧ m.held.val = 0 ∧ m.taken.val = 0 ∧
      m.delivered.val = 0 ∧ m.drops = ⟨0#u64, 0#u64, 0#u64⟩ ⦄ := by
  unfold fictionet_network.Network.new
  simp only [mem_lanes_mut, asMut_ok, bind_ok, uncurry_apply_pair]
  step with prepare_spec cfg c h memory.lanes hlanes hroomy as ⟨b, lanes1, h1, h2, h3⟩
  subst h1
  simp only [↓reduceIte]
  step with ports_spec cfg c h as ⟨ports, hports⟩
  simp only [mem_order_ref, mem_order_mut, mem_places_ref, mem_places_mut, mem_times_ref,
    mem_times_mut]
  step with NetRanked.new_spec memory.order memory.places memory.times ports as ⟨o, hs, ho⟩
  have hsome : o.isSome := by rw [hs]; exact ⟨by omega, by omega, by omega⟩
  obtain ⟨firsts, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ho firsts rfl
  dsimp only
  rw [spec_ok]
  refine ⟨_, rfl, rfl, h2, fun t ht ht' => (h3 t (by omega) ht').1 ht, f1, f2, f3, f4, f5, f6,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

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
  rintro r ⟨m, rfl, hcfg, hl, he, f1, f2, f3, f4, f5, f6, _, hnow, hheld, htaken, hdel, hdrops⟩
  refine ⟨m, rfl, ?_, hcfg⟩
  subst hcfg
  have hfresh : Fresh m.firsts c.links.length :=
    ⟨f1, by rw [f2]; exact horder, by rw [f3]; exact hplaces, by rw [f4]; exact htimes, f5, f6⟩
  have hkey : ∀ t, NetRanked.keyOf m.firsts t = none := fun t => empty_get f6 t
  have hempty : ∀ t (ht : t < m.lanes.val.length),
      (m.lanes.val[t]).scheduled.val = 0 ∧ (m.lanes.val[t]).rows.val.length = roomOf c t ∧
        ∀ i, NetHeap.get (m.lanes.val[t]).rows.val i = none := by
    intro t ht
    have ht0 : t < c.links.length := by omega
    obtain ⟨s0, len0, rows0⟩ := he t ht0 ht
    have hr := hrows t (by omega)
    refine ⟨s0, by rw [len0, hr], fun i => ?_⟩
    simp only [NetHeap.get, rows0 i]
    by_cases hi : i < roomOf c t
    · rw [iteT hi]; rfl
    · rw [iteF hi, List.getElem?_eq_none (by omega)]; rfl
  refine ⟨h, by omega, fun t ht => (hempty t ht).2.1, fresh_rinv _ hfresh, hnow, htaken, hdel,
    by rw [hdrops]; rfl, hheld, fun t ht => ?_⟩
  obtain ⟨s0, _, rows0⟩ := hempty t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [s0]; exact heap_empty _ rows0
  · rw [s0]
    simp [NetHeap.contents, NetModel.dueOf, NetworkSpec.initial]
  · rw [s0]; simp [NetworkSpec.occupancy, NetworkSpec.initial]
  · rw [hkey, rows0]; rfl

/-! ## The memory a configuration needs -/

/-- `Size::of` answers the rows a configuration of `ports` ports, `v4`
IPv4 routes and `v6` IPv6 routes needs, when they fit a machine word. -/
theorem size_of_spec (ports v4 v6 : Usize) (h4 : v4.val ≤ (Usize.max - 1) / 32)
    (h6 : v6.val ≤ (Usize.max - 1) / 128) (hs : v4.val + v6.val ≤ Usize.max) :
    fictionet_network.setup.Size.of ports v4 v6 ⦃ o => ∃ size, o = some size ∧
      size.ports = ports ∧ size.routes.val = v4.val + v6.val ∧
      size.v4_nodes.val = 1 + 32 * v4.val ∧ size.v6_nodes.val = 1 + 128 * v6.val ⦄ := by
  unfold fictionet_network.setup.Size.of
  have hmax : (core.num.Usize.MAX).val = Usize.max := rfl
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have c4 : ¬ v4 > i1 := by scalar_tac
  simp only [c4, ↓reduceIte]
  step as ⟨i2, hi2⟩
  have c6 : ¬ v6 > i2 := by scalar_tac
  simp only [c6, ↓reduceIte]
  step as ⟨i3, hi3⟩
  have cs : ¬ v4 > i3 := by scalar_tac
  simp only [cs, ↓reduceIte]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  exact ⟨_, rfl, rfl, hi4, by rw [hi6, hi5], by rw [hi8, hi7]⟩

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

def linkOf (l : NetworkSpec.Link) : Option fictionet_network.setup.Link :=
  match scalarOf .U64 l.delay, scalarOf .Usize l.holds with
  | some d, some h => some ⟨d, h⟩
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
  { links := sliceOf (List.replicate size.ports.val ⟨0#u64, 0#usize⟩),
    gateways := sliceOf (List.replicate size.ports.val false),
    routes := sliceOf (List.replicate size.routes.val (⟨.V4 (core.num.U32.to_be_bytes 0#u32), 0#u8⟩, 0#usize)),
    v4 := sliceOf (List.replicate size.v4_nodes.val fictionet_network.lookup.Node.LEAF),
    v6 := sliceOf (List.replicate size.v6_nodes.val fictionet_network.lookup.Node.LEAF) }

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
  { lanes := sliceOf (c.links.map (fun l => ⟨sliceOf (List.replicate l.holds none), 0#usize⟩)),
    order := sliceOf (List.replicate c.links.length 0#usize),
    places := sliceOf (List.replicate c.links.length none),
    times := sliceOf (List.replicate c.links.length none) }

/-- The configuration's sizes fit a machine word. -/
def Room (c : NetworkSpec.Config) : Prop :=
  c.links.length ≤ Usize.max ∧ routesOf false c.routes ≤ (Usize.max - 1) / 32 ∧
    routesOf true c.routes ≤ (Usize.max - 1) / 128 ∧
    routesOf false c.routes + routesOf true c.routes ≤ Usize.max ∧
    ∀ l ∈ c.links, l.holds ≤ Usize.max

instance (c : NetworkSpec.Config) : Decidable (Room c) := by unfold Room; infer_instance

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
    step with attach_spec cfg c0 h ⟨d, k⟩ as ⟨o, cfg1, hsm, _, hsome, hroom⟩
    simp only [List.length_cons] at hl hg
    obtain ⟨port, e⟩ := Option.isSome_iff_exists.mp (hroom (by omega) (by omega))
    obtain ⟨_, h1⟩ := hsome port e
    have hlink : specLink ⟨d, k⟩ = l := by
      cases l; simp [specLink, hdv, hkv]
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
    step with prefix_new_spec a len as ⟨o, ho⟩
    rw [iteT hlenw] at ho
    subst ho
    simp only [bind_ok]
    have hroute : specRoute (⟨a, len⟩, p) = ⟨⟨address, length⟩, port⟩ := by
      simp [specRoute, hav', hlv, hpv]
    -- The memory has a row for the route and the nodes its prefix adds.
    have hadded : cfg.routing.added.val = c0.routes.length := by
      have := congrArg List.length h.routes
      simp only [List.length_map, addedOf, List.length_take] at this
      have := h.routing.added
      omega
    simp only [List.length_cons] at hroom
    have h4o := h4
    have h6o := h6
    rw [routesOf_app, routesOf_cons] at h4 h6
    have room : RouteRoom cfg ⟨a, len⟩ := by
      refine ⟨by omega, fun f => ?_, fun f => ?_⟩
      · have := h.v4
        simp only [hav'] at f
        rw [iteT f] at h4
        omega
      · have := h.v6
        simp only [hav'] at f
        rw [iteT f] at h6
        omega
    step with route_spec cfg c0 h ⟨a, len⟩ p (by rw [hroute]; exact ⟨hav, hlw⟩)
      as ⟨b, cfg1, hsm, _, htrue, hb⟩
    have hbt := hb (by rw [hpv]; exact hport) room
    subst hbt
    obtain ⟨_, h1⟩ := htrue rfl
    simp only [iteT]
    rw [hroute] at h1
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
    step with mark_gateway_spec cfg c0 h p as ⟨b, cfg1, hsm, hpost, _⟩
    obtain ⟨hb, h1⟩ := hpost (by rw [hpv]; exact hg)
    subst hb
    simp only [iteT]
    rw [hpv] at h1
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
    buildOver c memory ⦃ cfg => CInv cfg c ∧
      cfg.links.val.length = memory.links.val.length ∧
      cfg.gateways.val.length = memory.gateways.val.length ∧
      cfg.routing.routes.val.length = memory.routes.val.length ∧
      cfg.routing.v4.val.length = memory.v4.val.length ∧
      cfg.routing.v6.val.length = memory.v6.val.length ⦄ := by
  obtain ⟨vl, vr, vg⟩ := valid
  have fits : c.links.length ≤ Usize.max := Nat.le_trans hlinks memory.links.property
  unfold buildOver
  step with NetSetup.new_spec memory as ⟨o, hiff, hpost⟩
  obtain ⟨cfg0, rfl⟩ := Option.isSome_iff_exists.mp (hiff.2 ⟨by omega, by omega⟩)
  obtain ⟨h0, el, eg, er, e4, e6⟩ := hpost _ rfl
  simp only [need, bind_ok]
  step with attachAll_spec empty c.links cfg0 h0 (by simp [empty]; rw [el]; omega)
    (by simp [empty]; rw [eg]; omega) vl hholds as ⟨cfg1, h1, s1⟩
  simp only [empty, List.nil_append] at h1
  step with routeAll_spec _ c.routes cfg1 h1 (by simp; rw [s1.routes, er]; omega)
    (by simp; rw [s1.v4, e4]; omega) (by simp; rw [s1.v6, e6]; omega) fits vr
    as ⟨cfg2, h2, s2⟩
  simp only [List.nil_append] at h2
  apply WP.spec_mono (gatewayAll_spec _ c.gateways cfg2 h2 fits vg)
  rintro cfg3 ⟨h3, s3⟩
  have s := s3.trans (s2.trans s1)
  simp only [List.nil_append] at h3
  exact ⟨h3, by rw [s.links, el], by rw [s.gateways, eg], by rw [s.routes, er],
    by rw [s.v4, e4], by rw [s.v6, e6]⟩

theorem sliceOf_replicate {α : Type} (n : Nat) (a : α) (h : n ≤ Usize.max) :
    (sliceOf (List.replicate n a)).val.length = n := by
  rw [sliceOf_val (by simpa using h), List.length_replicate]

/-- The configuration's memory is the memory `Size::of` says it needs. -/
structure Sized (cfg : NetSetup.Config) (c : NetworkSpec.Config) : Prop where
  links : cfg.links.val.length = c.links.length
  gateways : cfg.gateways.val.length = c.links.length
  routes : cfg.routing.routes.val.length = c.routes.length
  v4 : cfg.routing.v4.val.length = 1 + 32 * routesOf false c.routes
  v6 : cfg.routing.v6.val.length = 1 + 128 * routesOf true c.routes

/-- `build` builds every valid configuration with room, over exactly the
memory `Size::of` says it needs. -/
theorem build_spec (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    build c ⦃ cfg => CInv cfg c ∧ Sized cfg c ⦄ := by
  obtain ⟨rl, r4, r6, rs, rh⟩ := room
  obtain ⟨ports, hp, hpv⟩ := scalarOf_fits (ty := .Usize) (lt_usize rl)
  obtain ⟨v4, h4, h4v⟩ := scalarOf_fits (ty := .Usize) (n := routesOf false c.routes)
    (lt_usize (by omega))
  obtain ⟨v6, h6, h6v⟩ := scalarOf_fits (ty := .Usize) (n := routesOf true c.routes)
    (lt_usize (by omega))
  unfold build
  simp only [hp, h4, h6, need, bind_ok]
  step with size_of_spec ports v4 v6 (by omega) (by omega) (by omega)
    as ⟨o, size, ho, sp, sr, s4, s6⟩
  subst ho
  dsimp only
  rw [bind_ok]
  have split := routesOf_split c.routes
  have sp' : size.ports.val = c.links.length := by rw [sp, hpv]
  rw [h4v, h6v] at sr
  rw [h4v] at s4
  rw [h6v] at s6
  have l1 := sliceOf_replicate size.ports.val (⟨0#u64, 0#usize⟩ : fictionet_network.setup.Link)
    (by scalar_tac)
  have l2 := sliceOf_replicate size.ports.val false (by scalar_tac)
  have l3 := sliceOf_replicate size.routes.val
    ((⟨.V4 (core.num.U32.to_be_bytes 0#u32), 0#u8⟩, 0#usize) : fictionet_core.addresses.Prefix × Usize) (by scalar_tac)
  have l4 := sliceOf_replicate size.v4_nodes.val fictionet_network.lookup.Node.LEAF (by scalar_tac)
  have l5 := sliceOf_replicate size.v6_nodes.val fictionet_network.lookup.Node.LEAF (by scalar_tac)
  apply WP.spec_mono (buildOver_spec c valid (setupOf size) (by simp only [setupOf]; omega)
    (by simp only [setupOf]; omega) (by simp only [setupOf]; omega)
    (by simp only [setupOf]; omega) (by simp only [setupOf]; omega) rh)
  rintro cfg ⟨h, e1, e2, e3, e4, e5⟩
  simp only [setupOf] at e1 e2 e3 e4 e5
  exact ⟨h, by omega, by omega, by omega, by omega, by omega⟩

/-- The network's own memory for a configuration with room is the memory
`new_inv` asks for. -/
theorem tablesOf_spec (c : NetworkSpec.Config) (room : Room c) :
    (tablesOf c).lanes.val.length = c.links.length ∧
    (∀ t (ht : t < (tablesOf c).lanes.val.length),
      ((tablesOf c).lanes.val[t]).rows.val.length = roomOf c t) ∧
    (tablesOf c).order.val.length = c.links.length ∧
    (tablesOf c).places.val.length = c.links.length ∧
    (tablesOf c).times.val.length = c.links.length := by
  obtain ⟨rl, _, _, _, rh⟩ := room
  have lanes : (tablesOf c).lanes.val =
      c.links.map (fun l => (⟨sliceOf (List.replicate l.holds none), 0#usize⟩ : Lane)) :=
    sliceOf_val (by simpa using rl)
  refine ⟨by rw [lanes, List.length_map], fun t ht => ?_, sliceOf_replicate _ _ rl,
    sliceOf_replicate _ _ rl, sliceOf_replicate _ _ rl⟩
  have ht' : t < c.links.length := by rw [lanes, List.length_map] at ht; exact ht
  simp only [lanes, List.getElem_map, roomOf, List.getElem?_eq_getElem ht', Option.map_some,
    Option.getD_some]
  exact sliceOf_replicate _ _ (rh _ (List.getElem_mem ht'))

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
      ∃ m : Net, r = some m ∧ Inv c m (NetworkSpec.initial c) ∧ build c = ok m.config ∧
        Sized m.config c ⦄ := by
  have hb := build_spec c valid room
  obtain ⟨cfg, hcfg, hc, hs⟩ := toOption_spec hb
  rw [toOption_eq hcfg, bind_ok]
  obtain ⟨l1, l2, l3, l4, l5⟩ := tablesOf_spec c room
  apply WP.spec_mono (new_inv cfg c hc (tablesOf c) l1 l2 l3 l4 l5)
  rintro r ⟨m, rfl, inv, e⟩
  exact ⟨m, rfl, inv, by rw [e], by rw [e]; exact hs⟩

/-- A machine `create` gives stands for the initial state, and its
configuration is the one `build` builds, over the memory `Size::of` says it
needs. -/
theorem created (c : NetworkSpec.Config) (valid : c.Valid) (m : Net) (made : create c = some m) :
    Inv c m (NetworkSpec.initial c) ∧ build c = ok m.config ∧ Sized m.config c := by
  unfold create at made
  split at made
  · rename_i room
    obtain ⟨r, hr, m', e, inv, b, sized⟩ := toOption_spec (create_spec c valid room)
    rw [hr, Option.join, e] at made
    cases made
    exact ⟨inv, b, sized⟩
  · cases made

/-- A valid configuration with room is created. -/
theorem creates (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    ∃ m, create c = some m := by
  obtain ⟨r, hr, m, e, _⟩ := toOption_spec (create_spec c valid room)
  refine ⟨m, ?_⟩
  simp only [create, room, ite_true, hr, e]
  rfl

/-- A configuration every 32-bit machine can index has room. -/
theorem small_room (c : NetworkSpec.Config) (small : c.Small) : Room c := by
  obtain ⟨sl, sr, sh⟩ := small
  have hb : 4294967295 ≤ Usize.max := by scalar_tac
  have split := routesOf_split c.routes
  refine ⟨by omega, by omega, by omega, by omega, fun l hl => ?_⟩
  have := sh l hl
  omega

#print axioms prepare_spec
#print axioms new_spec
#print axioms new_inv
#print axioms size_of_spec
#print axioms buildOver_spec
#print axioms build_spec
#print axioms created
#print axioms creates
#print axioms small_room

end NetCreate
