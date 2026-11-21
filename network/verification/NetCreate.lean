module

public import NetModel

@[expose] public section

/-! # Creating a machine

`create` builds a spec configuration with the translated setup calls
(`attach`, `route`, `mark_gateway`, `add_window`) and hands it to the
translated `Network::new`. The adapter only converts: natural numbers to
machine integers, the spec's records to the translation's.

The loader uses sufficient size bounds (`Room`) before building the
configuration: Aeneas knows only `Usize.max ≥ U32.max`, and `Config.Valid`
does not bound list lengths. These bounds are conservative; failing them
does not imply that the configuration's actual trees or timelines would
overflow. They are not limits in the Rust setup API or `Network::new`.
Every valid configuration within the bounds is created (`creates`), the
spec's portable floor satisfies them (`small_room`), and a created machine
stands for the spec's initial state (`created`). `new_inv` needs no such
bounds on a configuration already built by the setup calls.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetLookupBuild NetTimelineBuild NetTimeline NetModel

namespace NetCreate

/-! ## `Network::new` -/

section New

variable {P : Type}

theorem new_loop0_unfold (config : fictionet_network.setup.Config) (lanes : alloc.vec.Vec (fictionet_network.Lane P)) :
    fictionet_network.Network.new_loop0 config lanes = Std.bind (fictionet_network.Network.new_loop0.body config lanes) (fun r =>
      match r with
      | cont x => fictionet_network.Network.new_loop0 config x
      | done x => ok x) := by
  unfold fictionet_network.Network.new_loop0
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with x | x <;> rfl

theorem new_loop1_unfold (config : fictionet_network.setup.Config) (holds : alloc.vec.Vec (fictionet_network.Hold P)) :
    fictionet_network.Network.new_loop1 config holds = Std.bind (fictionet_network.Network.new_loop1.body config holds) (fun r =>
      match r with
      | cont x => fictionet_network.Network.new_loop1 config x
      | done x => ok x) := by
  unfold fictionet_network.Network.new_loop1
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with x | x <;> rfl

/-- An empty link: no rows, nothing scheduled, nothing held. -/
def EmptyLane (l : fictionet_network.Lane P) : Prop := l.rows.val = [] ∧ l.scheduled.val = 0 ∧ l.held.val = 0

/-- A pair holding nothing: no rows. -/
def EmptyHold (h : fictionet_network.Hold P) : Prop := h.rows.val = [] ∧ h.len.val = 0 ∧ h.next.val = 0

/-- A `Ranked` as `Ranked::new` gives it: the ids `0..n`, none with a key. -/
def Fresh {K : Type} (r : fictionet_network.heap.Ranked K) (n : Nat) : Prop :=
  r.len.val = 0 ∧ r.order.val = [] ∧ r.rows.val = List.replicate n none ∧
    r.keys.val = List.replicate n none

/-- The first loop of `new` pushes one empty link per port. Measure: the
ports still without a link. -/
theorem new_loop0_spec (config : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv config c) :
    ∀ (n : Nat) (lanes : alloc.vec.Vec (fictionet_network.Lane P)), c.links.length - lanes.val.length = n →
      lanes.val.length ≤ c.links.length → (∀ l ∈ lanes.val, EmptyLane l) →
      fictionet_network.Network.new_loop0 config lanes ⦃ r =>
        r.val.length = c.links.length ∧ ∀ l ∈ r.val, EmptyLane l ⦄ := by
  intro n
  induction n with
  | zero =>
    intro lanes hn hle he
    rw [new_loop0_unfold]
    simp only [fictionet_network.Network.new_loop0.body]
    step with ports_spec config c h as ⟨k, hk⟩
    split
    · rename_i hlt
      have : lanes.val.length < k.val := by scalar_tac
      omega
    · simp only [bind_ok, spec_ok]
      exact ⟨by omega, he⟩
  | succ n ih =>
    intro lanes hn hle he
    rw [new_loop0_unfold]
    simp only [fictionet_network.Network.new_loop0.body]
    step with ports_spec config c h as ⟨k, hk⟩
    split
    · rename_i hlt
      have hlt' : lanes.val.length < k.val := by scalar_tac
      step with alloc.vec.Vec.push_spec lanes _ (by scalar_tac) as ⟨lanes1, hl1⟩
      apply ih lanes1 (by rw [hl1]; simp; omega) (by rw [hl1]; simp; omega)
      intro l hl
      rw [hl1, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | hl
      · exact he l hl
      · subst hl; simp [EmptyLane]
    · rename_i hge
      have : ¬ lanes.val.length < k.val := by scalar_tac
      omega

/-- The second loop of `new` pushes one empty hold per pair. Measure: the
pairs still without a hold. -/
theorem new_loop1_spec (config : fictionet_network.setup.Config) :
    ∀ (n : Nat) (holds : alloc.vec.Vec (fictionet_network.Hold P)),
      config.windows.pairs.val.length - holds.val.length = n →
      holds.val.length ≤ config.windows.pairs.val.length → (∀ x ∈ holds.val, EmptyHold x) →
      fictionet_network.Network.new_loop1 config holds ⦃ r =>
        r.val.length = config.windows.pairs.val.length ∧ ∀ x ∈ r.val, EmptyHold x ⦄ := by
  intro n
  induction n with
  | zero =>
    intro holds hn hle he
    rw [new_loop1_unfold]
    simp only [fictionet_network.Network.new_loop1.body]
    step with pairs_spec config as ⟨k, hk⟩
    split
    · rename_i hlt
      have : holds.val.length < k.val := by scalar_tac
      omega
    · simp only [bind_ok, spec_ok]
      exact ⟨by omega, he⟩
  | succ n ih =>
    intro holds hn hle he
    rw [new_loop1_unfold]
    simp only [fictionet_network.Network.new_loop1.body]
    step with pairs_spec config as ⟨k, hk⟩
    split
    · rename_i hlt
      have hlt' : holds.val.length < k.val := by scalar_tac
      step with alloc.vec.Vec.push_spec holds _ (by scalar_tac) as ⟨holds1, hh1⟩
      apply ih holds1 (by rw [hh1]; simp; omega) (by rw [hh1]; simp; omega)
      intro x hx
      rw [hh1, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact he x hx
      · subst hx; simp [EmptyHold]
    · rename_i hge
      have : ¬ holds.val.length < k.val := by scalar_tac
      omega

/-- `Network::new` keeps the configuration and holds nothing: an empty link
per port, an empty hold per pair, no key in either `Ranked`, no marked
drops, at time zero with every count zero. -/
theorem new_spec (config : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv config c) :
    fictionet_network.Network.new P config ⦃ n => n.config = config ∧
      n.lanes.val.length = c.links.length ∧ (∀ l ∈ n.lanes.val, EmptyLane l) ∧
      n.holds.val.length = config.windows.pairs.val.length ∧ (∀ x ∈ n.holds.val, EmptyHold x) ∧
      Fresh n.firsts c.links.length ∧ Fresh n.edges config.windows.pairs.val.length ∧
      n.drops_due.val = [] ∧ n.dropping.val = 0 ∧ n.at.val = 0 ∧ tval n.now = 0 ∧
      n.held.val = 0 ∧ n.taken.val = 0 ∧ n.delivered.val = 0 ∧
      n.drops = ⟨0#u64, 0#u64, 0#u64, 0#u64⟩ ⦄ := by
  unfold fictionet_network.Network.new
  step with new_loop0_spec config c h _ (alloc.vec.Vec.new (fictionet_network.Lane P)) rfl (by simp) (by simp)
    as ⟨lanes, hl, hle⟩
  step with new_loop1_spec config _ (alloc.vec.Vec.new (fictionet_network.Hold P)) rfl (by simp) (by simp)
    as ⟨holds, hh, hhe⟩
  step with ports_spec config c h as ⟨k, hk⟩
  step with NetRanked.new_spec _ _ k as ⟨firsts, hf1, hf2, hf3, hf4⟩
  step with pairs_spec config as ⟨k1, hk1⟩
  step with NetRanked.new_spec _ _ k1 as ⟨edges, he1, he2, he3, he4⟩
  rw [hk] at hf3 hf4
  rw [hk1] at he3 he4
  exact ⟨hl, hle, hh, hhe, ⟨hf1, hf2, hf3, hf4⟩, ⟨he1, he2, he3, he4⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

end New

/-! ## A new machine's parts -/

/-- No rows make a fictionet_network.heap. -/
theorem heap_nil {T : Type} (lt : T → T → Bool) : NetHeap.Heap lt ([] : List (Option T)) 0 := by
  refine ⟨Nat.le_refl _, fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ => ?_,
    fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  simp [NetHeap.get]

/-- A fresh `Ranked` gives no id a key. -/
theorem fresh_key {K : Type} {r : fictionet_network.heap.Ranked K} {n : Nat} (h : Fresh r n) (id : Nat) :
    NetRanked.keyOf r id = none := by
  obtain ⟨_, _, _, hk⟩ := h
  simp only [NetRanked.keyOf, hk, List.getElem?_replicate]
  split <;> rfl

/-- A fresh `Ranked` is a `Ranked` over its ids, in any order. -/
theorem fresh_rinv {K : Type} (lt : K → K → Bool) {r : fictionet_network.heap.Ranked K} {n : Nat} (h : Fresh r n) :
    NetRanked.RInv lt r n := by
  have hkey := fresh_key h
  obtain ⟨hl, ho, hr, hk⟩ := h
  have hrow : ∀ id, NetRanked.rowOf r id = none := by
    intro id
    simp only [NetRanked.rowOf, hr, List.getElem?_replicate]
    split <;> rfl
  refine ⟨⟨by rw [hr, List.length_replicate], by rw [hk, List.length_replicate], by rw [hl]; omega,
    by rw [ho]; exact Nat.zero_le _, fun i hi => by omega, fun id i e => ?_, fun id => by rw [hkey, hrow]; rfl⟩, ?_⟩
  · rw [hrow] at e; cases e
  · have hks : NetRanked.ks r = [] := by simp [NetRanked.ks, hl]
    rw [hks, hl]
    exact heap_nil lt

/-! ## Building a configuration -/

/-- A natural number as a machine integer, when it fits. -/
def scalarOf (ty : UScalarTy) (n : Nat) : Option (UScalar ty) :=
  if h : n < 2 ^ ty.numBits then some (UScalar.ofNatCore n h) else none

theorem scalarOf_fits {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    ∃ x, scalarOf ty n = some x ∧ x.val = n := by
  refine ⟨UScalar.ofNatCore n h, by simp [scalarOf, h], rfl⟩

theorem lt_usize {n : Nat} (h : n ≤ Usize.max) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 := Usize.max_def
  have h2 : Usize.numBits = UScalarTy.Usize.numBits := Usize.numBits_def
  rw [h2] at h1
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

def need {α : Type} : Option α → Result α
  | some a => ok a
  | none => fail .panic

def linkOf (l : NetworkSpec.Link) : Option fictionet_network.setup.Link :=
  match scalarOf .U64 l.delay, scalarOf .Usize l.holds with
  | some d, some h => some ⟨d, h⟩
  | _, _ => none

def addressOf : NetworkSpec.Address → Option fictionet_core.addresses.Address
  | .v4 n => (scalarOf .U32 n).map .V4
  | .v6 n => (scalarOf .U128 n).map .V6

def conditionOf : NetworkSpec.Condition → Option fictionet_network.setup.Condition
  | .open e => (scalarOf .U64 e).map .Open
  | .drop => some .Drop
  | .hold => some .Hold

def stopOf : Option Nat → Option (Option Time)
  | none => some none
  | some s => (scalarOf .U64 s).map some

def windowOf (w : NetworkSpec.Window) : Option fictionet_network.setup.Window :=
  match scalarOf .Usize w.fromPort, scalarOf .Usize w.toPort, scalarOf .U64 w.start, stopOf w.stop,
      conditionOf w.effect with
  | some f, some t, some s, some st, some e => some ⟨f, t, s, st, e⟩
  | _, _, _, _, _ => none

def attachAll : fictionet_network.setup.Config → List NetworkSpec.Link → Result fictionet_network.setup.Config
  | cfg, [] => ok cfg
  | cfg, l :: ls => do
    let link ← need (linkOf l)
    let (_, cfg) ← fictionet_network.setup.Config.attach cfg link
    attachAll cfg ls

def routeAll : fictionet_network.setup.Config → List NetworkSpec.Route → Result fictionet_network.setup.Config
  | cfg, [] => ok cfg
  | cfg, r :: rs => do
    let address ← need (addressOf r.network.address)
    let length ← need (scalarOf .U8 r.network.length)
    let port ← need (scalarOf .Usize r.port)
    let p ← fictionet_core.addresses.Prefix.new address length
    let p ← need p
    let (b, cfg) ← fictionet_network.setup.Config.route cfg p port
    if b then routeAll cfg rs else fail .panic

def gatewayAll : fictionet_network.setup.Config → List NetworkSpec.Port → Result fictionet_network.setup.Config
  | cfg, [] => ok cfg
  | cfg, g :: gs => do
    let port ← need (scalarOf .Usize g)
    let (b, cfg) ← fictionet_network.setup.Config.mark_gateway cfg port
    if b then gatewayAll cfg gs else fail .panic

def windowAll : fictionet_network.setup.Config → List NetworkSpec.Window → Result fictionet_network.setup.Config
  | cfg, [] => ok cfg
  | cfg, w :: ws => do
    let window ← need (windowOf w)
    let (b, cfg) ← fictionet_network.setup.Config.add_window cfg window
    if b then windowAll cfg ws else fail .panic

/-- The spec's configuration, built with the translated setup calls. -/
def build (c : NetworkSpec.Config) : Result fictionet_network.setup.Config := do
  let cfg ← fictionet_network.setup.Config.new
  let cfg ← attachAll cfg c.links
  let cfg ← routeAll cfg c.routes
  let cfg ← gatewayAll cfg c.gateways
  windowAll cfg c.windows

/-- Sufficient bounds for loading configuration into machine words. Route
and timeline storage estimates can exceed their actual sizes. -/
def Room (c : NetworkSpec.Config) : Prop :=
  c.links.length ≤ Usize.max ∧ 1 + 128 * c.routes.length ≤ Usize.max ∧
    2 * c.windows.length + 1 < Usize.max ∧ ∀ l ∈ c.links, l.holds ≤ Usize.max

instance (c : NetworkSpec.Config) : Decidable (Room c) := by unfold Room; infer_instance

theorem attachAll_spec (c0 : NetworkSpec.Config) :
    ∀ (ls : List NetworkSpec.Link) (cfg : fictionet_network.setup.Config), CInv cfg c0 →
      c0.links.length + ls.length ≤ Usize.max →
      (∀ l ∈ ls, l.delay < NetworkSpec.Limit ∧ l.holds < NetworkSpec.Limit) →
      (∀ l ∈ ls, l.holds ≤ Usize.max) →
      attachAll cfg ls ⦃ r => CInv r { c0 with links := c0.links ++ ls } ⦄ := by
  intro ls
  induction ls generalizing c0 with
  | nil =>
    intro cfg h _ _ _
    simp only [attachAll, spec_ok, List.append_nil]
    exact h
  | cons l ls ih =>
    intro cfg h hroom hv hfit
    obtain ⟨hd, _⟩ := hv l (by simp)
    obtain ⟨d, hd', hdv⟩ := scalarOf_fits (ty := .U64) (n := l.delay) (by simpa [NetworkSpec.Limit] using hd)
    obtain ⟨k, hk', hkv⟩ := scalarOf_fits (ty := .Usize) (n := l.holds) (lt_usize (hfit l (by simp)))
    simp only [attachAll, linkOf, hd', hk', need, bind_ok]
    have hlen : cfg.links.val.length < Usize.max := by
      rw [links_length h]; simp at hroom; omega
    step with attach_spec cfg c0 h ⟨d, k⟩ hlen as ⟨port, cfg1, _, h1⟩
    have hlink : specLink ⟨d, k⟩ = l := by
      cases l; simp [specLink, hdv, hkv]
    rw [hlink] at h1
    apply WP.spec_mono (ih _ cfg1 h1 (by simp at hroom ⊢; omega)
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (fun x hx => hfit x (List.mem_cons_of_mem _ hx)))
    intro r hr
    simpa using hr

theorem routeAll_spec (c0 : NetworkSpec.Config) :
    ∀ (rs : List NetworkSpec.Route) (cfg : fictionet_network.setup.Config), CInv cfg c0 →
      1 + 128 * (c0.routes.length + rs.length) ≤ Usize.max → c0.links.length ≤ Usize.max →
      (∀ r ∈ rs, r.network.Valid ∧ r.port < c0.links.length) →
      routeAll cfg rs ⦃ r => CInv r { c0 with routes := c0.routes ++ rs } ⦄ := by
  intro rs
  induction rs generalizing c0 with
  | nil =>
    intro cfg h _ _ _
    simp only [routeAll, spec_ok, List.append_nil]
    exact h
  | cons r rs ih =>
    intro cfg h hroom hlinks hv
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
        exact ⟨.V4 x, by simp [addressOf, hx], by simp [NetHeader.specAddress, hxv]⟩
      | v6 n =>
        have : n < 2 ^ 128 := by simpa [NetworkSpec.Address.Valid, NetworkSpec.Address.value,
          NetworkSpec.Address.width] using hav
        obtain ⟨x, hx, hxv⟩ := scalarOf_fits (ty := .U128) (n := n) (by simpa using this)
        exact ⟨.V6 x, by simp [addressOf, hx], by simp [NetHeader.specAddress, hxv]⟩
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
    step with route_spec cfg c0 h ⟨a, len⟩ p (by rw [hroute]; exact ⟨hav, hlw⟩)
      (by simp at hroom; omega) as ⟨b, cfg1, hpost, _⟩
    obtain ⟨hb, h1⟩ := hpost (by rw [hpv]; exact hport)
    subst hb
    simp only [iteT]
    rw [hroute] at h1
    apply WP.spec_mono (ih _ cfg1 h1 (by simp at hroom ⊢; omega) hlinks
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)))
    intro r hr
    simpa using hr

theorem gatewayAll_spec (c0 : NetworkSpec.Config) :
    ∀ (gs : List NetworkSpec.Port) (cfg : fictionet_network.setup.Config), CInv cfg c0 →
      c0.links.length ≤ Usize.max → (∀ g ∈ gs, g < c0.links.length) →
      gatewayAll cfg gs ⦃ r => CInv r { c0 with gateways := c0.gateways ++ gs } ⦄ := by
  intro gs
  induction gs generalizing c0 with
  | nil =>
    intro cfg h _ _
    simp only [gatewayAll, spec_ok, List.append_nil]
    exact h
  | cons g gs ih =>
    intro cfg h hlinks hv
    have hg := hv g (by simp)
    obtain ⟨p, hp, hpv⟩ := scalarOf_fits (ty := .Usize) (n := g)
      (lt_usize (Nat.le_of_lt (Nat.lt_of_lt_of_le hg hlinks)))
    simp only [gatewayAll, hp, need, bind_ok]
    step with mark_gateway_spec cfg c0 h p as ⟨b, cfg1, hpost, _⟩
    obtain ⟨hb, h1⟩ := hpost (by rw [hpv]; exact hg)
    subst hb
    simp only [iteT]
    rw [hpv] at h1
    apply WP.spec_mono (ih _ cfg1 h1 hlinks (fun x hx => hv x (List.mem_cons_of_mem _ hx)))
    intro r hr
    simpa using hr

/-- What `Config.Valid` asks of a window, for `n` links. -/
def WindowOk (n : Nat) (w : NetworkSpec.Window) : Prop :=
  w.fromPort < n ∧ w.toPort < n ∧ w.start < NetworkSpec.Limit ∧ w.effect.Bounded ∧
    ∀ stop, w.stop = some stop → w.start < stop ∧ stop < NetworkSpec.Limit

theorem windowOf_spec (w : NetworkSpec.Window) (n : Nat) (hn : n ≤ Usize.max) (hv : WindowOk n w) :
    ∃ x, windowOf w = some x ∧ specWindow x = w ∧ x.from.val < n ∧ x.to.val < n ∧
      ∀ stop, x.stop = some stop → x.start.val < stop.val := by
  obtain ⟨hf, ht, hs, he, hst⟩ := hv
  obtain ⟨f, hf', hfv⟩ := scalarOf_fits (ty := .Usize) (n := w.fromPort)
    (lt_usize (Nat.le_of_lt (Nat.lt_of_lt_of_le hf hn)))
  obtain ⟨t, ht', htv⟩ := scalarOf_fits (ty := .Usize) (n := w.toPort)
    (lt_usize (Nat.le_of_lt (Nat.lt_of_lt_of_le ht hn)))
  obtain ⟨s, hs', hsv⟩ := scalarOf_fits (ty := .U64) (n := w.start) (by simpa [NetworkSpec.Limit] using hs)
  obtain ⟨st, hst', hstv⟩ : ∃ st, stopOf w.stop = some st ∧ st.map tval = w.stop ∧
      ∀ stop, st = some stop → s.val < stop.val := by
    cases hw : w.stop with
    | none => exact ⟨none, rfl, rfl, fun _ e => by cases e⟩
    | some stop =>
      replace hst := hst stop hw
      obtain ⟨x, hx, hxv⟩ := scalarOf_fits (ty := .U64) (n := stop) (by simpa [NetworkSpec.Limit] using hst.2)
      refine ⟨some x, by simp [stopOf, hx], by simp [tval, hxv], fun y e => ?_⟩
      cases e; rw [hxv, hsv]; exact hst.1
  obtain ⟨e, he', hev⟩ : ∃ e, conditionOf w.effect = some e ∧ specCondition e = w.effect := by
    cases hw : w.effect with
    | «open» extra =>
      rw [hw] at he
      obtain ⟨x, hx, hxv⟩ := scalarOf_fits (ty := .U64) (n := extra) (by simpa [NetworkSpec.Limit,
        NetworkSpec.Condition.Bounded] using he)
      exact ⟨.Open x, by simp [conditionOf, hx], by simp [specCondition, hxv]⟩
    | drop => exact ⟨.Drop, rfl, rfl⟩
    | hold => exact ⟨.Hold, rfl, rfl⟩
  refine ⟨⟨f, t, s, st, e⟩, by simp [windowOf, hf', ht', hs', hst', he'], ?_, by simpa [hfv] using hf,
    by simpa [htv] using ht, hstv.2⟩
  cases w
  simp_all [specWindow, tval]

theorem windowAll_spec (c0 : NetworkSpec.Config) :
    ∀ (ws : List NetworkSpec.Window) (cfg : fictionet_network.setup.Config), CInv cfg c0 →
      2 * (c0.windows.length + ws.length) + 1 < Usize.max → c0.links.length ≤ Usize.max →
      (∀ w ∈ ws, WindowOk c0.links.length w) →
      windowAll cfg ws ⦃ r => CInv r { c0 with windows := c0.windows ++ ws } ⦄ := by
  intro ws
  induction ws generalizing c0 with
  | nil =>
    intro cfg h _ _ _
    simp only [windowAll, spec_ok, List.append_nil]
    exact h
  | cons w ws ih =>
    intro cfg h hroom hlinks hv
    obtain ⟨x, hx, hxw, hxf, hxt, hxs⟩ := windowOf_spec w _ hlinks (hv w (by simp))
    simp only [windowAll, hx, need, bind_ok]
    step with add_window_spec cfg c0 h x (by simp at hroom; omega) as ⟨b, cfg1, hpost, _⟩
    obtain ⟨hb, h1⟩ := hpost ⟨hxf, hxt, hxs⟩
    subst hb
    simp only [iteT]
    rw [hxw] at h1
    apply WP.spec_mono (ih _ cfg1 h1 (by simp at hroom ⊢; omega) hlinks
      (fun y hy => hv y (List.mem_cons_of_mem _ hy)))
    intro r hr
    simpa using hr

/-- Every valid configuration with room is built, as itself. -/
theorem build_spec (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    build c ⦃ cfg => CInv cfg c ⦄ := by
  obtain ⟨vl, vr, vg, vw⟩ := valid
  obtain ⟨rl, rr, rw, rh⟩ := room
  unfold build
  step with NetSetup.new_spec as ⟨cfg0, h0⟩
  step with attachAll_spec empty c.links cfg0 h0 (by simpa [empty] using rl) vl rh as ⟨cfg1, h1⟩
  step with routeAll_spec _ c.routes cfg1 h1 (by simpa [empty] using rr) (by simpa [empty] using rl)
    (by simpa [empty] using vr) as ⟨cfg2, h2⟩
  step with gatewayAll_spec _ c.gateways cfg2 h2 (by simpa [empty] using rl)
    (by simpa [empty] using vg) as ⟨cfg3, h3⟩
  apply WP.spec_mono (windowAll_spec _ c.windows cfg3 h3 (by simpa [empty] using rw)
    (by simpa [empty] using rl) (fun w hw => ?_))
  · intro r hr
    cases c
    simpa [empty] using hr
  obtain ⟨a, b, s, e, st⟩ := vw w hw
  refine ⟨a, b, s, e, fun stop hs => ?_⟩
  rw [hs] at st
  exact st

/-! ## Creating -/

/-- A call's answer, if it answered. -/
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

/-- Creating: the configuration, if it has room, built and handed to
`Network::new`. -/
def create (c : NetworkSpec.Config) : Option (fictionet_network.Network Packet) :=
  if Room c then toOption (do let cfg ← build c; fictionet_network.Network.new Packet cfg) else none

/-- A machine as `Network::new` gives it stands for the initial state,
whatever configuration the setup calls built. -/
theorem new_inv (c : NetworkSpec.Config) (cfg : fictionet_network.setup.Config) (h : CInv cfg c) :
    fictionet_network.Network.new Packet cfg ⦃ n => Inv c n (NetworkSpec.initial c) ∧ n.config = cfg ⦄ := by
  apply WP.spec_mono (new_spec (P := Packet) cfg c h)
  rintro n ⟨hcfg, hl, hle, hh, hhe, hf, he, hd, hdr, _, hnow, hheld, htaken, hdel, hdrops⟩
  refine ⟨?_, hcfg⟩
  subst hcfg
  have hroom : ∀ l ∈ c.links, l.holds ≤ Usize.max := by
    intro l hmem
    rw [← h.links] at hmem
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hmem
    show x.holds.val ≤ Usize.max
    scalar_tac
  refine ⟨h, hroom, hl, hh, fresh_rinv _ hf, fresh_rinv _ he, hnow, htaken, hdel, ?_, hheld,
    fun t ht => ?_, fun k _ hp => ?_, ⟨?_, hdr⟩, fun t ht => ?_, fun k _ hp => ?_, ?_⟩
  · rw [hdrops]; rfl
  · obtain ⟨e1, e2, e3⟩ := hle _ (List.getElem_mem ht)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1, e2]; exact heap_nil _
    · rw [e1, e2]; simp [NetHeap.contents, dueOf, NetworkSpec.initial]
    · rw [e3]; simp [NetworkSpec.occupancy, NetworkSpec.initial]
    · rw [fresh_key hf, e1]; simp [NetHeap.get]
  · obtain ⟨e1, e2, e3⟩ := hhe _ (List.getElem_mem hp)
    refine ⟨?_, e3, ?_, ?_⟩
    · rw [e2]; omega
    · rw [e1]; simp [heldOf, NetworkSpec.initial]
    · rw [fresh_key he]; simp [heldOf, NetworkSpec.initial]
  · rw [hd]; exact heap_nil _
  · rw [(hle _ (List.getElem_mem ht)).1]; exact Nat.zero_le _
  · rw [(hhe _ (List.getElem_mem hp)).1]; exact Nat.zero_le _
  · rw [hd]; exact Nat.zero_le _

/-- Building then `Network::new` answers, with a machine that stands for the
initial state and holds the configuration built. -/
theorem create_spec (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    (do let cfg ← build c; fictionet_network.Network.new Packet cfg) ⦃ n =>
      Inv c n (NetworkSpec.initial c) ∧ build c = ok n.config ⦄ := by
  obtain ⟨cfg, hb, h⟩ := toOption_spec (build_spec c valid room)
  have hb' := toOption_eq hb
  rw [hb']
  simp only [bind_ok]
  apply WP.spec_mono (new_inv c cfg h)
  rintro n ⟨hinv, hcfg⟩
  exact ⟨hinv, by rw [hcfg]⟩

/-- A machine `create` gives stands for the initial state, and its configuration is the one built. -/
theorem created (c : NetworkSpec.Config) (valid : c.Valid) (m : fictionet_network.Network Packet)
    (made : create c = some m) :
    Inv c m (NetworkSpec.initial c) ∧ build c = ok m.config := by
  unfold create at made
  split at made
  · rename_i room
    have h := create_spec c valid room
    rw [toOption_eq made] at h
    exact (spec_ok (p := fun n => Inv c n (NetworkSpec.initial c) ∧ build c = ok n.config) m).1 h
  · cases made

/-- A valid configuration with room is created. -/
theorem creates (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) : ∃ m, create c = some m := by
  obtain ⟨n, hn, _⟩ := toOption_spec (create_spec c valid room)
  refine ⟨n, ?_⟩
  simp only [create, room, ite_true]
  exact hn

/-- A configuration every 32-bit machine can index has room. -/
theorem small_room (c : NetworkSpec.Config) (small : c.Small) : Room c := by
  obtain ⟨sl, sr, sw, sh⟩ := small
  have hb : 4294967295 ≤ Usize.max := by scalar_tac
  refine ⟨by omega, by omega, by omega, fun l hl => ?_⟩
  have := sh l hl
  omega

#print axioms new_loop0_spec
#print axioms new_loop1_spec
#print axioms new_spec
#print axioms build_spec
#print axioms new_inv
#print axioms created
#print axioms creates
#print axioms small_room

end NetCreate
