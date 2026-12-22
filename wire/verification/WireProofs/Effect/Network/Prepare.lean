module

public import WireProofs.Lemmas.Model
public import WireProofs.Effect.Setup.Config
public import WireProofs.Effect.Ranked.New
import all FictionetNetwork.Groups.Network_new
import all FictionetNetwork.Groups.prepare_loop_body
import all FictionetNetwork.Groups.setup_Size_of

@[expose] public section

/-! # Effect lemmas for `prepare`, `Network::new`, and `Size::of`

Effect lemmas for the machine-construction functions in `network/src/lib.rs`
and `network/src/setup.rs`: `prepare_loop`, `prepare`, `Network::new`, and
`Size::of`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetLookupBuild NetModel

namespace NetCreate

/-- A lane as `prepare` leaves it: nothing scheduled, the first `holds`
rows empty, and the rest as they were. -/
structure Emptied (holds : Nat) (before after : Lane) : Prop where
  scheduled_zero : after.scheduled.val = 0
  rows_len : after.rows.val.length = before.rows.val.length
  rows_at : ∀ i, after.rows.val[i]? = if i < holds then some none else before.rows.val[i]?

/-- Each lane of a port from `port` on has a row for each packet its link
holds. -/
def Roomy (c : NetworkSpec.Config) (lanes : Slice Lane) (port : Nat) : Prop :=
  ∀ t (ht : t < lanes.val.length), port ≤ t → t < c.links.length →
    roomOf c t ≤ (lanes.val[t]).rows.val.length

/-- A `Ranked` as `Ranked::new` gives it over `n` rows in each part: no id
has a row or a time. -/
structure Fresh (r : NetRanked.Rk) (n : Nat) : Prop where
  len_zero : r.len.val = 0
  order_len : r.order.val.length = n
  rows_len : r.rows.val.length = n
  times_len : r.times.val.length = n
  rows_empty : NetRanked.Empty r.rows.val
  times_empty : NetRanked.Empty r.times.val

/-- Postcondition of `Network::new` over memory at least as large as `c` needs. -/
structure NewNetPost (cfg : NetSetup.Config) (c : NetworkSpec.Config) (memory : Tables)
    (m : Net) : Prop where
  config_eq : m.config = cfg
  lanes_len : m.lanes.val.length = memory.lanes.val.length
  lanes_emptied : ∀ t, t < c.links.length → ∀ (ht' : t < m.lanes.val.length)
    (htm : t < memory.lanes.val.length), Emptied (roomOf c t) (memory.lanes.val[t]) (m.lanes.val[t])
  firsts_post : NetRanked.RankedNewPost memory.order memory.places memory.times m.firsts
  at_zero : m.«at».val = 0
  now_zero : tval m.now = 0
  held_zero : m.held.val = 0
  taken_zero : m.taken.val = 0
  delivered_zero : m.delivered.val = 0
  drops_zero : countsOf m.drops = (NetworkSpec.initial c).drops

/-- Postcondition of `Size::of`. -/
structure SizeOfPost (ports v4 v6 : Usize) (size : fictionet_network.setup.Size) : Prop where
  ports_eq : size.ports = ports
  routes_eq : size.routes.val = v4.val + v6.val
  v4_nodes_eq : size.v4_nodes.val = 1 + 32 * v4.val
  v6_nodes_eq : size.v6_nodes.val = 1 + 128 * v6.val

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
    set lanes1 : Slice Lane :=
      lanes.set port { lanes.val[port.val] with rows := rows1, scheduled := 0#usize } with hlanes1
    have hlen1 : lanes1.val.length = lanes.val.length := by simp [lanes1, Slice.set_val_eq]
    apply WP.spec_mono (ih lanes1 port1 (by omega) (by omega) (by omega) (fun t ht h1 h2 => ?_))
    · rintro ⟨b2, r2⟩ ⟨hb2, hlen2, hr2⟩
      refine ⟨hb2, by rw [hlen2, hlen1], fun t ht ht' => ⟨fun h1 h2 => ?_, fun hout => ?_⟩⟩
      · by_cases htp : t = port.val
        · subst htp
          have ⟨_, keep⟩ := hr2 port.val (by omega) ht'
          rw [keep (by omega)]
          simp only [lanes1, Slice.set_val_eq, List.getElem_set_self]
          exact
            { scheduled_zero := rfl
              rows_len := hl1
              rows_at := fun i => by rw [hr1 i, hl]; simp }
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

/-- Over memory at least as large as the configuration needs, `Network::new`
makes a machine: the configuration given, the lanes emptied, a fresh
`firsts`, at time zero with every count zero. -/
theorem new_spec (cfg : NetSetup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (memory : Tables) (hlanes : c.links.length ≤ memory.lanes.val.length)
    (hroomy : Roomy c memory.lanes 0) (horder : c.links.length ≤ memory.order.val.length)
    (hplaces : c.links.length ≤ memory.places.val.length)
    (htimes : c.links.length ≤ memory.times.val.length) :
    fictionet_network.Network.new mem cfg memory ⦃ r =>
      ∃ m : Net, r = some m ∧ NewNetPost cfg c memory m ⦄ := by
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
  have hf := ho firsts rfl
  dsimp only
  rw [spec_ok]
  refine ⟨_, rfl, ?_⟩
  exact
    { config_eq := rfl
      lanes_len := h2
      lanes_emptied := fun t ht ht' htm => (h3 t htm ht').1 ht
      firsts_post := hf
      at_zero := rfl
      now_zero := rfl
      held_zero := rfl
      taken_zero := rfl
      delivered_zero := rfl
      drops_zero := rfl }

/-- `Size::of` answers the rows a configuration of `ports` ports, `v4`
IPv4 routes and `v6` IPv6 routes needs, when they fit a machine word. -/
theorem size_of_spec (ports v4 v6 : Usize) (h4 : v4.val ≤ (Usize.max - 1) / 32)
    (h6 : v6.val ≤ (Usize.max - 1) / 128) (hs : v4.val + v6.val ≤ Usize.max) :
    fictionet_network.setup.Size.of ports v4 v6 ⦃ o =>
      ∃ size, o = some size ∧ SizeOfPost ports v4 v6 size ⦄ := by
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
  refine ⟨_, rfl, ?_⟩
  exact
    { ports_eq := rfl
      routes_eq := hi4
      v4_nodes_eq := by rw [hi6, hi5]
      v6_nodes_eq := by rw [hi8, hi7] }

end NetCreate
