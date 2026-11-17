module

public import NetSetup
public import NetRanked
public import NetContainment

@[expose] public section

/-! # The translated network as an implementation of the spec

`translated` is the spec's `Implementation` built from the Aeneas
translation of `core/src/net.rs` and `core/src/net/setup.rs`. The adapter
only converts: a spec configuration is built with the translated setup calls
(`attach`, `route`, `mark_gateway`, `add_window`) and handed to
`Network::new`; a step picks the port with the translated `at` and calls the
translated `step` with the packets as a list source and the drop notes
collected in order; a pull picks the port and calls the translated `Source`
instance of the network. `view` reads the translated machine's own fields:
its configuration, its clock, the rows of its link heaps and of its held
pairs, and its counters.

Packets are lists of bytes, so every byte string is a packet
(`bytes_cover`). A packet longer than `Usize.max` cannot be read as a Rust
slice; a step given one fails rather than answering.

A configuration too large for a `Vec` on the platform (`Room`) is refused at
creation: Aeneas knows only `Usize.max ≥ U32.max`, and `Config.Valid` does
not bound list lengths. Within `Room`, every valid configuration is created
(`initialization_in_room`), and any created machine stands for the spec's
initial state (`created_represents`), which is what the trace lift needs.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetLookupBuild NetTimelineBuild NetTimeline

namespace NetImpl

/-! ## `Network::new` -/

section New

variable {P : Type}

theorem new_loop0_unfold (config : net.setup.Config) (lanes : alloc.vec.Vec (net.Lane P)) :
    net.Network.new_loop0 config lanes = Std.bind (net.Network.new_loop0.body config lanes) (fun r =>
      match r with
      | cont x => net.Network.new_loop0 config x
      | done x => ok x) := by
  unfold net.Network.new_loop0
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with x | x <;> rfl

theorem new_loop1_unfold (config : net.setup.Config) (holds : alloc.vec.Vec (net.Hold P)) :
    net.Network.new_loop1 config holds = Std.bind (net.Network.new_loop1.body config holds) (fun r =>
      match r with
      | cont x => net.Network.new_loop1 config x
      | done x => ok x) := by
  unfold net.Network.new_loop1
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with x | x <;> rfl

/-- An empty link. -/
def Lane.Empty (l : net.Lane P) : Prop := l.scheduled.val = 0 ∧ l.held.val = 0

/-- A pair holding nothing. -/
def Hold.Empty (h : net.Hold P) : Prop := h.len.val = 0 ∧ h.next.val = 0

theorem new_loop0_spec (config : net.setup.Config) (c : NetworkSpec.Config) (h : CInv config c) :
    ∀ (n : Nat) (lanes : alloc.vec.Vec (net.Lane P)), c.links.length - lanes.val.length = n →
      lanes.val.length ≤ c.links.length → (∀ l ∈ lanes.val, Lane.Empty l) →
      net.Network.new_loop0 config lanes ⦃ r =>
        r.val.length = c.links.length ∧ ∀ l ∈ r.val, Lane.Empty l ⦄ := by
  intro n
  induction n with
  | zero =>
    intro lanes hn hle he
    rw [new_loop0_unfold]
    simp only [net.Network.new_loop0.body]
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
    simp only [net.Network.new_loop0.body]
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
      · subst hl; simp [Lane.Empty]
    · rename_i hge
      have : ¬ lanes.val.length < k.val := by scalar_tac
      omega

theorem new_loop1_spec (config : net.setup.Config) :
    ∀ (n : Nat) (holds : alloc.vec.Vec (net.Hold P)),
      config.windows.pairs.val.length - holds.val.length = n →
      holds.val.length ≤ config.windows.pairs.val.length → (∀ x ∈ holds.val, Hold.Empty x) →
      net.Network.new_loop1 config holds ⦃ r =>
        r.val.length = config.windows.pairs.val.length ∧ ∀ x ∈ r.val, Hold.Empty x ⦄ := by
  intro n
  induction n with
  | zero =>
    intro holds hn hle he
    rw [new_loop1_unfold]
    simp only [net.Network.new_loop1.body]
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
    simp only [net.Network.new_loop1.body]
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
      · subst hx; simp [Hold.Empty]
    · rename_i hge
      have : ¬ holds.val.length < k.val := by scalar_tac
      omega

/-- `Network::new` holds nothing, at time zero, with every count zero. -/
theorem network_new_spec (config : net.setup.Config) (c : NetworkSpec.Config) (h : CInv config c) :
    net.Network.new P config ⦃ n => n.config = config ∧ n.lanes.val.length = c.links.length ∧
      (∀ l ∈ n.lanes.val, Lane.Empty l) ∧
      n.holds.val.length = config.windows.pairs.val.length ∧ (∀ x ∈ n.holds.val, Hold.Empty x) ∧
      n.now.val = 0 ∧ n.held.val = 0 ∧ n.taken.val = 0 ∧ n.delivered.val = 0 ∧
      n.drops = ⟨0#u64, 0#u64, 0#u64, 0#u64⟩ ⦄ := by
  unfold net.Network.new
  step with new_loop0_spec config c h _ (alloc.vec.Vec.new (net.Lane P)) rfl (by simp) (by simp)
    as ⟨lanes, hl, hle⟩
  step with new_loop1_spec config _ (alloc.vec.Vec.new (net.Hold P)) rfl (by simp) (by simp)
    as ⟨holds, hh, hhe⟩
  step with ports_spec config c h as ⟨k, hk⟩
  step with NetRanked.new_spec _ _ k as ⟨firsts, _⟩
  step with pairs_spec config as ⟨k1, hk1⟩
  step with NetRanked.new_spec _ _ k1 as ⟨edges, _⟩
  exact ⟨hl, hle, hh, hhe, rfl, rfl, rfl, rfl⟩

end New

/-! ## Building a configuration -/

/-- A natural number as a machine integer, when it fits. -/
def scalarOf (ty : UScalarTy) (n : Nat) : Option (UScalar ty) :=
  if h : n < 2 ^ ty.numBits then some (UScalar.ofNatCore n h) else none

theorem scalarOf_val {ty : UScalarTy} {n : Nat} {x : UScalar ty} (e : scalarOf ty n = some x) :
    x.val = n := by
  unfold scalarOf at e
  split at e
  · cases e; rfl
  · cases e

theorem scalarOf_fits {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    ∃ x, scalarOf ty n = some x ∧ x.val = n := by
  refine ⟨UScalar.ofNatCore n h, by simp [scalarOf, h], rfl⟩

theorem lt_usize {n : Nat} (h : n ≤ Usize.max) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 := Usize.max_def
  have h2 : Usize.numBits = UScalarTy.Usize.numBits := Usize.numBits_def
  rw [h2] at h1
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

/-- A port as a machine integer. A port too large for one is never
attached, and becomes the largest machine integer, which is not attached
either (`Room` keeps the links below it). -/
def usizeSat (n : Nat) : Usize :=
  if h : n < 2 ^ UScalarTy.Usize.numBits then UScalar.ofNatCore n h
  else UScalar.ofNatCore (2 ^ UScalarTy.Usize.numBits - 1)
    (by have := Nat.two_pow_pos UScalarTy.Usize.numBits; omega)

def need {α : Type} : Option α → Result α
  | some a => ok a
  | none => fail .panic

def linkOf (l : NetworkSpec.Link) : Option net.setup.Link :=
  match scalarOf .U64 l.delay, scalarOf .U64 l.holds with
  | some d, some h => some ⟨d, h⟩
  | _, _ => none

def addressOf : NetworkSpec.Address → Option net.header.Address
  | .v4 n => (scalarOf .U32 n).map .V4
  | .v6 n => (scalarOf .U128 n).map .V6

def conditionOf : NetworkSpec.Condition → Option net.setup.Condition
  | .open e => (scalarOf .U64 e).map .Open
  | .drop => some .Drop
  | .hold => some .Hold

def stopOf : Option Nat → Option (Option Time)
  | none => some none
  | some s => (scalarOf .U64 s).map some

def windowOf (w : NetworkSpec.Window) : Option net.setup.Window :=
  match scalarOf .Usize w.fromPort, scalarOf .Usize w.toPort, scalarOf .U64 w.start, stopOf w.stop,
      conditionOf w.effect with
  | some f, some t, some s, some st, some e => some ⟨f, t, s, st, e⟩
  | _, _, _, _, _ => none

def attachAll : net.setup.Config → List NetworkSpec.Link → Result net.setup.Config
  | cfg, [] => ok cfg
  | cfg, l :: ls => do
    let link ← need (linkOf l)
    let (_, cfg) ← net.setup.Config.attach cfg link
    attachAll cfg ls

def routeAll : net.setup.Config → List NetworkSpec.Route → Result net.setup.Config
  | cfg, [] => ok cfg
  | cfg, r :: rs => do
    let address ← need (addressOf r.network.address)
    let length ← need (scalarOf .U8 r.network.length)
    let port ← need (scalarOf .Usize r.port)
    let p ← net.header.Prefix.new address length
    let p ← need p
    let (b, cfg) ← net.setup.Config.route cfg p port
    if b then routeAll cfg rs else fail .panic

def gatewayAll : net.setup.Config → List NetworkSpec.Port → Result net.setup.Config
  | cfg, [] => ok cfg
  | cfg, g :: gs => do
    let port ← need (scalarOf .Usize g)
    let (b, cfg) ← net.setup.Config.mark_gateway cfg port
    if b then gatewayAll cfg gs else fail .panic

def windowAll : net.setup.Config → List NetworkSpec.Window → Result net.setup.Config
  | cfg, [] => ok cfg
  | cfg, w :: ws => do
    let window ← need (windowOf w)
    let (b, cfg) ← net.setup.Config.add_window cfg window
    if b then windowAll cfg ws else fail .panic

/-- The spec's configuration, built with the translated setup calls. -/
def build (c : NetworkSpec.Config) : Result net.setup.Config := do
  let cfg ← net.setup.Config.new
  let cfg ← attachAll cfg c.links
  let cfg ← routeAll cfg c.routes
  let cfg ← gatewayAll cfg c.gateways
  windowAll cfg c.windows

/-- A configuration whose lists fit the `Vec`s that hold them. -/
def Room (c : NetworkSpec.Config) : Prop :=
  c.links.length ≤ Usize.max ∧ 1 + 128 * c.routes.length ≤ Usize.max ∧
    2 * c.windows.length + 1 < Usize.max

instance (c : NetworkSpec.Config) : Decidable (Room c) := by unfold Room; infer_instance

theorem attachAll_spec (c0 : NetworkSpec.Config) :
    ∀ (ls : List NetworkSpec.Link) (cfg : net.setup.Config), CInv cfg c0 →
      c0.links.length + ls.length ≤ Usize.max →
      (∀ l ∈ ls, l.delay < NetworkSpec.Limit ∧ l.holds < NetworkSpec.Limit) →
      attachAll cfg ls ⦃ r => CInv r { c0 with links := c0.links ++ ls } ⦄ := by
  intro ls
  induction ls generalizing c0 with
  | nil =>
    intro cfg h _ _
    simp only [attachAll, spec_ok, List.append_nil]
    exact h
  | cons l ls ih =>
    intro cfg h hroom hv
    obtain ⟨hd, hh⟩ := hv l (by simp)
    obtain ⟨d, hd', hdv⟩ := scalarOf_fits (ty := .U64) (n := l.delay) (by simpa [NetworkSpec.Limit] using hd)
    obtain ⟨k, hk', hkv⟩ := scalarOf_fits (ty := .U64) (n := l.holds) (by simpa [NetworkSpec.Limit] using hh)
    simp only [attachAll, linkOf, hd', hk', need, bind_ok]
    have hlen : cfg.links.val.length < Usize.max := by
      rw [links_length h]; simp at hroom; omega
    step with attach_spec cfg c0 h ⟨d, k⟩ hlen as ⟨port, cfg1, _, h1⟩
    have hlink : specLink ⟨d, k⟩ = l := by
      cases l; simp [specLink, hdv, hkv]
    rw [hlink] at h1
    apply WP.spec_mono (ih _ cfg1 h1 (by simp at hroom ⊢; omega)
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)))
    intro r hr
    simpa using hr

theorem routeAll_spec (c0 : NetworkSpec.Config) :
    ∀ (rs : List NetworkSpec.Route) (cfg : net.setup.Config), CInv cfg c0 →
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
    ∀ (gs : List NetworkSpec.Port) (cfg : net.setup.Config), CInv cfg c0 →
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
    ∀ (ws : List NetworkSpec.Window) (cfg : net.setup.Config), CInv cfg c0 →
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
  obtain ⟨rl, rr, rw⟩ := room
  unfold build
  step with NetSetup.new_spec as ⟨cfg0, h0⟩
  step with attachAll_spec empty c.links cfg0 h0 (by simpa [empty] using rl) vl as ⟨cfg1, h1⟩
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

/-! ## The implementation -/

/-- A packet: its bytes. -/
abbrev Packet := List U8

/-- A packet read as a Rust slice. One longer than `Usize.max` cannot be. -/
def asRef : core.convert.AsRef Packet (Slice U8) where
  as_ref p := if h : p.length ≤ Usize.max then ok (Slice.from p h) else fail .maximumSizeExceeded

/-- A step's packets, handed over in order. -/
def listSource : Source (List Packet) Packet where
  next l := match l with
    | [] => ok (none, [])
    | x :: xs => ok (some x, xs)
  ready := Source.ready.default Packet
  skip := Source.skip.default Packet

/-- A step's drop notes, collected in order. -/
def collect : core.ops.function.FnMut (List (net.Dropped Packet)) (net.Dropped Packet) Unit where
  FnOnceInst := ⟨fun _ _ => ok ()⟩
  call_mut notes d := ok ((), notes ++ [d])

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

def reasonOf : net.Reason → NetworkSpec.DropReason
  | .Malformed => .malformed
  | .Unrouted => .unrouted
  | .Full => .full
  | .Condition => .condition

def countsOf (c : net.Counts) : NetworkSpec.Counts :=
  ⟨c.malformed.val, c.unrouted.val, c.full.val, c.condition.val⟩

/-- The translated configuration, read back as the spec's. -/
def specConfig (cfg : net.setup.Config) : NetworkSpec.Config :=
  ⟨cfg.links.val.map specLink, cfg.routing.added.val.map specRoute,
    (List.range cfg.gateways.val.length).filter (fun p => (cfg.gateways.val[p]?).getD false),
    cfg.windows.added.val.map specWindow⟩

/-- The port a pair's packets go to. -/
def targetOf (cfg : net.setup.Config) (pair : Nat) : Nat :=
  ((cfg.windows.pairs.val[pair]?).map (fun p => p.to.val)).getD 0

/-- The packets in a link's heap: bytes, port and due time. -/
def laneRows (port : Nat) (l : net.Lane Packet) : List (NetworkSpec.Bytes × Nat × Option Nat) :=
  ((l.rows.val.take l.scheduled.val).filterMap id).map
    (fun d => (NetHeader.specBytes d.packet, port, some d.due.val))

/-- The packets a pair holds, with no due time. -/
def holdRows (cfg : net.setup.Config) (pair : Nat) (h : net.Hold Packet) :
    List (NetworkSpec.Bytes × Nat × Option Nat) :=
  (((h.rows.val.take h.len.val).drop h.next.val).filterMap id).map
    (fun w => (NetHeader.specBytes w.packet, targetOf cfg pair, none))

/-- `f i x ++ f (i + 1) y ++ ...` over a list. -/
def flatIdx {α β : Type} (f : Nat → α → List β) : Nat → List α → List β
  | _, [] => []
  | i, x :: xs => f i x ++ flatIdx f (i + 1) xs

/-- What the machine shows: its own configuration, clock, rows and counters. -/
def view (n : net.Network Packet) : NetworkSpec.VisibleState :=
  ⟨specConfig n.config, n.now.val,
    flatIdx laneRows 0 n.lanes.val ++ flatIdx (holdRows n.config) 0 n.holds.val,
    n.taken.val, n.delivered.val, countsOf n.drops⟩

/-- What a step returns: whether the port has a link and the wake, the
packets it did not take, and the notes of those it dropped. -/
abbrev StepResult := (Bool × Option U128) × List Packet × List (net.Dropped Packet)

def stepResult (r : StepResult) : NetworkSpec.VisibleStep :=
  ⟨r.1.1, r.2.2.map (fun d => (NetHeader.specBytes d.packet, reasonOf d.reason)),
    r.2.1.map NetHeader.specBytes, r.1.2.map (·.val)⟩

/-- Creating: the configuration, if it has room, built and handed to
`Network::new`. -/
def create (c : NetworkSpec.Config) : Option (net.Network Packet) :=
  if Room c then toOption (do let cfg ← build c; net.Network.new Packet cfg) else none

/-- A step: the port picked with `at`, then `step` at that time. A time past
64 bits is not a timely call and gets no answer. -/
def stepAt (m : net.Network Packet) (now : Nat) (port : Nat) (packets : List Packet) :
    Option (net.Network Packet × StepResult) :=
  match scalarOf .U64 now with
  | none => none
  | some t => toOption (do
      let (m1, _) ← net.Network.impl.at m (usizeSat port)
      let (out, m2, rest, notes) ← net.Network.step asRef listSource collect m1 t packets []
      ok (m2, (out, rest, notes)))

/-- A pull: the port picked with `at`, then the network's `Source::next`. -/
def nextAt (m : net.Network Packet) (port : Nat) : Option (net.Network Packet × Option Packet) :=
  toOption (do
    let (m1, _) ← net.Network.impl.at m (usizeSat port)
    let (o, m2) ← (net.Network.Insts.Fictionet_coreSource Packet).next m1
    ok (m2, o))

/-- The translated network as the spec's implementation. -/
def translated : NetworkSpec.Implementation where
  Machine := net.Network Packet
  PacketBytes := Packet
  StepResult := StepResult
  NextResult := Option Packet
  create := create
  step := stepAt
  next := nextAt
  view := view
  bytes := NetHeader.specBytes
  stepResult := stepResult
  nextResult o := o.map NetHeader.specBytes

/-! ## Obligations met so far -/

/-- `RequiredRefinement.bytes_cover`: every byte string is a packet, so an
execution's agent may send any bytes at all. -/
theorem bytes_cover : ∀ bytes : NetworkSpec.Bytes, ∃ packet : translated.PacketBytes,
    translated.bytes packet = bytes := by
  intro bytes
  refine ⟨bytes.map (fun u => (⟨u.toBitVec⟩ : U8)), ?_⟩
  show NetHeader.specBytes _ = bytes
  simp only [NetHeader.specBytes, List.map_map]
  conv_rhs => rw [← List.map_id bytes]
  apply List.map_congr_left
  intro u _
  rfl

theorem flatIdx_nil {α β : Type} (f : Nat → α → List β) (hf : ∀ i x, f i x = []) :
    ∀ (l : List α) (i : Nat), flatIdx f i l = [] := by
  intro l
  induction l with
  | nil => intro i; rfl
  | cons x xs ih => intro i; simp [flatIdx, hf, ih]

theorem specConfig_same (cfg : net.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c) :
    (specConfig cfg).Same c := by
  refine ⟨h.links, h.routes, h.windows.added, fun p => ?_⟩
  rw [h.gateways p]
  simp only [specConfig, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hg⟩
    refine ⟨hp, ?_⟩
    rw [List.getElem?_eq_getElem hp] at hg
    simpa using hg
  · rintro ⟨hp, hg⟩
    refine ⟨hp, ?_⟩
    rw [List.getElem?_eq_getElem hp]
    simpa using hg

/-- The machine `create` makes from a valid configuration with room stands
for the spec's initial state. -/
theorem create_spec (c : NetworkSpec.Config) (valid : c.Valid) (room : Room c) :
    (do let cfg ← build c; net.Network.new Packet cfg) ⦃ n =>
      NetworkSpec.Represents translated n (NetworkSpec.initial c) ⦄ := by
  step with build_spec c valid room as ⟨cfg, h⟩
  step with network_new_spec (P := Packet) cfg c h as ⟨n, hcfg, _, hl, _, hh, hnow, _, htaken, hdel, hdrops⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (specConfig n.config).Same c
    rw [hcfg]; exact specConfig_same cfg c h
  · show n.now.val = 0
    exact hnow
  · show (flatIdx laneRows 0 n.lanes.val ++ flatIdx (holdRows n.config) 0 n.holds.val).Perm _
    have h1 : ∀ (l : List (net.Lane Packet)), (∀ x ∈ l, Lane.Empty x) →
        ∀ i, flatIdx laneRows i l = [] := by
      intro l
      induction l with
      | nil => intro _ i; rfl
      | cons x xs ih =>
        intro he i
        have hx := (he x (by simp)).1
        simp [flatIdx, laneRows, hx, ih (fun y hy => he y (by simp [hy]))]
    have h2 : ∀ (l : List (net.Hold Packet)), (∀ x ∈ l, Hold.Empty x) →
        ∀ i, flatIdx (holdRows n.config) i l = [] := by
      intro l
      induction l with
      | nil => intro _ i; rfl
      | cons x xs ih =>
        intro he i
        have hx := (he x (by simp)).1
        simp [flatIdx, holdRows, hx, ih (fun y hy => he y (by simp [hy]))]
    rw [h1 _ hl 0, h2 _ hh 0]
    simp [NetworkSpec.initial]
  · show n.taken.val = 0
    exact htaken
  · show n.delivered.val = 0
    exact hdel
  · show countsOf n.drops = {}
    rw [hdrops]
    rfl

/-- The `Represents` half of `RequiredRefinement.initialization`: any machine
`create` gives stands for the spec's initial state. This is what
`NetContainment.trace_lift_of_refinement` needs from creation. -/
theorem created_represents : ∀ c s, c.Valid → translated.create c = some s →
    NetworkSpec.Represents translated s (NetworkSpec.initial c) := by
  intro c s valid made
  change create c = some s at made
  unfold create at made
  split at made
  · rename_i room
    have h := create_spec c valid room
    rw [toOption_eq made] at h
    exact (spec_ok (p := fun n => NetworkSpec.Represents translated n (NetworkSpec.initial c)) (s : net.Network Packet)).1 h
  · cases made

/-- `RequiredRefinement.initialization` for every valid configuration that
fits the platform's `Vec`s. -/
theorem initialization_in_room : ∀ c, c.Valid → Room c →
    ∃ s, translated.create c = some s ∧ NetworkSpec.Represents translated s (NetworkSpec.initial c) := by
  intro c valid room
  obtain ⟨n, hn, hr⟩ := toOption_spec (create_spec c valid room)
  refine ⟨n, ?_, hr⟩
  show create c = some n
  simp only [create, room, ite_true]
  exact hn

#print axioms network_new_spec
#print axioms build_spec
#print axioms bytes_cover
#print axioms created_represents
#print axioms initialization_in_room

end NetImpl
