module

public import NetLookupBuild
public import NetTimelineBuild

@[expose] public section

/-! # The configuration

Theorems about the Aeneas translation of `network/src/setup.rs`, one per
translated function. `CInv cfg c` says the translated configuration `cfg` is
the spec's configuration `c`: the same links in order, the same gateways as a
set, route trees that answer for the same routes in order, and pairs that
answer for the same windows in order. Each call that builds a configuration
keeps it the spec's configuration with the item added, or refuses and
changes nothing, as `setup.rs` documents. Each call that reads one answers in
the spec's terms.

A call that grows a store needs room for it below `Usize.max`, which Aeneas
bounds only below by `U32.max`; such calls state the room they need.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetTimeFacts NetTimeline NetTimelineBuild NetLookupBuild

namespace NetSetup

/-- The translation's link as the spec's. -/
def specLink (l : fictionet_network.setup.Link) : NetworkSpec.Link := ⟨l.delay.val, l.holds.val⟩

/-- The translated configuration is the spec's. -/
structure CInv (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) : Prop where
  links : cfg.links.val.map specLink = c.links
  gw_len : cfg.gateways.val.length = cfg.links.val.length
  gateways : ∀ p, p ∈ c.gateways ↔ ∃ h : p < cfg.gateways.val.length, cfg.gateways.val[p] = true
  routing : Answers cfg.routing
  routes : cfg.routing.added.val.map specRoute = c.routes
  v4 : cfg.routing.v4.val.length ≤ 1 + 32 * c.routes.length
  v6 : cfg.routing.v6.val.length ≤ 1 + 128 * c.routes.length
  windows : WInv cfg.windows c.windows

theorem links_length {cfg c} (h : CInv cfg c) : cfg.links.val.length = c.links.length := by
  rw [← h.links, List.length_map]

/-- The empty configuration. -/
def empty : NetworkSpec.Config := ⟨[], [], [], []⟩

theorem new_spec : fictionet_network.setup.Config.new ⦃ cfg => CInv cfg empty ⦄ := by
  unfold fictionet_network.setup.Config.new
  step with new_answers as ⟨r, hr, hadded, h4, h6⟩
  step with NetTimelineBuild.new_spec as ⟨w, hw, hwp⟩
  refine ⟨by simp [empty], by simp, ?_, hr, by simp [hadded, empty], by simp [h4],
    by simp [h6], hw⟩
  intro p
  simp [empty]

theorem default_spec : fictionet_network.setup.Config.Insts.CoreDefaultDefault.default ⦃ cfg => CInv cfg empty ⦄ := by
  unfold fictionet_network.setup.Config.Insts.CoreDefaultDefault.default
  exact new_spec

/-- `attach` adds a link at the next port. -/
theorem attach_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (link : fictionet_network.setup.Link) (hroom : cfg.links.val.length < Usize.max) :
    fictionet_network.setup.Config.attach cfg link ⦃ r => r.1.val = c.links.length ∧
      CInv r.2 { c with links := c.links ++ [specLink link] } ⦄ := by
  unfold fictionet_network.setup.Config.attach
  step as ⟨v, hv⟩
  step with alloc.vec.Vec.push_spec cfg.gateways false (by rw [h.gw_len]; exact hroom) as ⟨v1, hv1⟩
  refine ⟨by simp [links_length h], ?_⟩
  refine ⟨by simp only; rw [hv, List.map_append, h.links]; rfl, by simp only; rw [hv, hv1]; simp [h.gw_len],
    ?_, h.routing, h.routes, h.v4, h.v6, h.windows⟩
  intro p
  simp only
  rw [h.gateways p]
  constructor
  · rintro ⟨hp, hg⟩
    refine ⟨by rw [hv1, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hp, ?_⟩
    simp only [List.getElem_of_eq hv1]
    rw [List.getElem_append_left hp]; exact hg
  · rintro ⟨hp, hg⟩
    simp only [List.getElem_of_eq hv1] at hg
    have hp' : p < cfg.gateways.val.length ∨ p = cfg.gateways.val.length := by
      rw [hv1, List.length_append, List.length_singleton] at hp; exact Nat.lt_succ_iff_lt_or_eq.mp hp
    rcases hp' with hp' | hp'
    · rw [List.getElem_append_left hp'] at hg; exact ⟨hp', hg⟩
    · subst hp'; simp at hg

/-- `attached` says whether a port has a link. -/
theorem attached_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (port : Usize) :
    fictionet_network.setup.Config.attached cfg port ⦃ b => b = decide (port.val < c.links.length) ⦄ := by
  unfold fictionet_network.setup.Config.attached
  simp only [spec_ok, ← links_length h]
  simp only [decide_eq_decide]
  constructor <;> intro <;> scalar_tac

/-- `route` adds a route to an attached port, or refuses. -/
theorem route_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (p : fictionet_core.addresses.Prefix) (port : Usize) (hp : (specRoute (p, port)).network.Valid)
    (hroom : 1 + 128 * (c.routes.length + 1) ≤ Usize.max) :
    fictionet_network.setup.Config.route cfg p port ⦃ r =>
      (port.val < c.links.length → r.1 = true ∧
        CInv r.2 { c with routes := c.routes ++ [specRoute (p, port)] }) ∧
      (c.links.length ≤ port.val → r.1 = false ∧ r.2 = cfg) ⦄ := by
  unfold fictionet_network.setup.Config.route
  step with attached_spec cfg c h port as ⟨b, hb⟩
  have hlen : cfg.routing.added.val.length = c.routes.length := by
    rw [← h.routes, List.length_map]
  split
  · rename_i hbt
    have hlt : port.val < c.links.length := by rw [hb] at hbt; simpa using hbt
    step with add_spec cfg.routing h.routing p port hp (by omega) (by have := h.v4; omega)
      (by have := h.v6; omega) as ⟨r, hr, hadd, h4, h6⟩
    refine ⟨fun _ => ?_, fun hge => absurd hlt (by omega)⟩
    refine ⟨h.links, h.gw_len, h.gateways, hr, ?_, ?_, ?_, h.windows⟩
    · simp only; rw [hadd, List.map_append, h.routes]; rfl
    · simp only [List.length_append, List.length_singleton]; have := h.v4; omega
    · simp only [List.length_append, List.length_singleton]; have := h.v6; omega
  · rename_i hbf
    have hge : c.links.length ≤ port.val := by rw [hb] at hbf; simpa using hbf
    simp only [spec_ok]
    exact ⟨fun hlt => absurd hlt (by omega), fun _ => ⟨trivial, trivial⟩⟩

/-- `mark_gateway` adds an attached port to the gateways, or refuses. -/
theorem mark_gateway_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (port : Usize) :
    fictionet_network.setup.Config.mark_gateway cfg port ⦃ r =>
      (port.val < c.links.length → r.1 = true ∧
        CInv r.2 { c with gateways := c.gateways ++ [port.val] }) ∧
      (c.links.length ≤ port.val → r.1 = false ∧ r.2 = cfg) ⦄ := by
  unfold fictionet_network.setup.Config.mark_gateway
  step with attached_spec cfg c h port as ⟨b, hb⟩
  split
  · rename_i hbt
    have hlt : port.val < c.links.length := by rw [hb] at hbt; simpa using hbt
    have hglt : port.val < cfg.gateways.val.length := by rw [h.gw_len, links_length h]; exact hlt
    step as ⟨g, back, hg, hback⟩
    refine ⟨fun _ => ?_, fun hge => absurd hlt (by omega)⟩
    have hset : (back true).val = cfg.gateways.val.set port.val true := by
      rw [hback, alloc.vec.Vec.set_val_eq]
    refine ⟨h.links, by simp only; rw [hset, List.length_set, h.gw_len], ?_, h.routing, h.routes,
      h.v4, h.v6, h.windows⟩
    intro q
    simp only [List.mem_append, List.mem_singleton]
    rw [h.gateways q]
    simp only [hset, List.length_set]
    by_cases hq : q = port.val
    · subst hq
      simp [hglt]
    · constructor
      · rintro (⟨hq', hg'⟩ | hq')
        · exact ⟨hq', by rw [List.getElem_set_ne (Ne.symm hq)]; exact hg'⟩
        · exact absurd hq' hq
      · rintro ⟨hq', hg'⟩
        rw [List.getElem_set_ne (Ne.symm hq)] at hg'
        exact Or.inl ⟨hq', hg'⟩
  · rename_i hbf
    have hge : c.links.length ≤ port.val := by rw [hb] at hbf; simpa using hbf
    simp only [spec_ok]
    exact ⟨fun hlt => absurd hlt (by omega), fun _ => ⟨trivial, trivial⟩⟩

/-- Whether `add_window` takes a window: both ports attached and the stop,
if any, after the start. -/
def Takes (c : NetworkSpec.Config) (w : fictionet_network.setup.Window) : Prop :=
  w.from.val < c.links.length ∧ w.to.val < c.links.length ∧
    ∀ stop, w.stop = some stop → w.start.val < stop.val

/-- `add_window` adds a window it takes, or refuses. -/
theorem add_window_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (w : fictionet_network.setup.Window) (hroom : 2 * c.windows.length + 3 < Usize.max) :
    fictionet_network.setup.Config.add_window cfg w ⦃ r =>
      (Takes c w → r.1 = true ∧ CInv r.2 { c with windows := c.windows ++ [specWindow w] }) ∧
      (¬ Takes c w → r.1 = false ∧ r.2 = cfg) ⦄ := by
  unfold fictionet_network.setup.Config.add_window
  -- The window taken.
  have taken : ∀ hc : Takes c w,
      fictionet_network.timeline.Windows.add cfg.windows w ⦃ v =>
        (fun r : Bool × fictionet_network.setup.Config =>
          (Takes c w → r.1 = true ∧ CInv r.2 { c with windows := c.windows ++ [specWindow w] }) ∧
          (¬ Takes c w → r.1 = false ∧ r.2 = cfg)) (true, { cfg with windows := v }) ⦄ := by
    intro hc
    apply WP.spec_mono (winv_add cfg.windows c.windows h.windows w hroom)
    intro v hv
    exact ⟨fun _ => ⟨rfl, ⟨h.links, h.gw_len, h.gateways, h.routing, h.routes, h.v4, h.v6, hv⟩⟩,
      fun hn => absurd hc hn⟩
  step with attached_spec cfg c h w.from as ⟨b, hb⟩
  split
  · rename_i hbt
    have hf : w.from.val < c.links.length := by rw [hb] at hbt; simpa using hbt
    step with attached_spec cfg c h w.to as ⟨b1, hb1⟩
    split
    · rename_i hbt1
      have ht : w.to.val < c.links.length := by rw [hb1] at hbt1; simpa using hbt1
      cases hst : w.stop with
      | none =>
        simp only
        have hc : Takes c w := ⟨hf, ht, fun s hs => by rw [hst] at hs; cases hs⟩
        apply WP.spec_bind (taken hc)
        intro v hv
        rw [spec_ok]; exact hv
      | some stop =>
        simp only
        split
        · rename_i hle
          simp only [spec_ok]
          have hn : ¬ Takes c w := fun ⟨_, _, hs⟩ => by
            have := hs stop hst; scalar_tac
          exact ⟨fun hc => absurd hc hn, fun _ => ⟨trivial, trivial⟩⟩
        · rename_i hlt
          have hc : Takes c w := ⟨hf, ht, fun s hs => by
            rw [hst] at hs; cases hs; scalar_tac⟩
          apply WP.spec_bind (taken hc)
          intro v hv
          rw [spec_ok]; exact hv
    · rename_i hbf1
      have hn : ¬ Takes c w := fun ⟨_, ht, _⟩ => by rw [hb1] at hbf1; simp at hbf1; omega
      simp only [spec_ok]
      exact ⟨fun hc => absurd hc hn, fun _ => ⟨trivial, trivial⟩⟩
  · rename_i hbf
    have hn : ¬ Takes c w := fun ⟨hf, _, _⟩ => by rw [hb] at hbf; simp at hbf; omega
    simp only [spec_ok]
    exact ⟨fun hc => absurd hc hn, fun _ => ⟨trivial, trivial⟩⟩

/-- `link` reads the link at a port. -/
theorem link_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c) (port : Usize) :
    fictionet_network.setup.Config.link cfg port ⦃ l => l.map specLink = c.links[port.val]? ⦄ := by
  unfold fictionet_network.setup.Config.link
  simp only
  split
  · rename_i hlt
    have hlt' : port.val < cfg.links.val.length := by scalar_tac
    step as ⟨l, hl⟩
    simp only [Option.map_some, ← h.links, List.getElem?_map, List.getElem?_eq_getElem hlt', hl]
  · rename_i hge
    have hge' : cfg.links.val.length ≤ port.val := by scalar_tac
    simp only [spec_ok, Option.map_none, ← h.links, List.getElem?_map]
    rw [List.getElem?_eq_none hge']; rfl

/-- `is_gateway` says whether a port is a gateway. -/
theorem is_gateway_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (port : Usize) :
    fictionet_network.setup.Config.is_gateway cfg port ⦃ b => (b = true ↔ port.val ∈ c.gateways) ⦄ := by
  unfold fictionet_network.setup.Config.is_gateway
  rw [h.gateways]
  simp only
  split
  · rename_i hlt
    have hlt' : port.val < cfg.gateways.val.length := by scalar_tac
    step as ⟨b, hb⟩
    rw [hb]
    exact ⟨fun hg => ⟨hlt', hg⟩, fun ⟨_, hg⟩ => hg⟩
  · rename_i hge
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨hlt, _⟩
    exact hge (by scalar_tac)

theorem ports_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c) :
    fictionet_network.setup.Config.ports cfg ⦃ n => n.val = c.links.length ⦄ := by
  unfold fictionet_network.setup.Config.ports
  simp [links_length h]

/-- `port_for` answers the spec's route. -/
theorem config_port_for_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (wanted : fictionet_core.addresses.Address) :
    fictionet_network.setup.Config.port_for cfg wanted ⦃ p =>
      p.map (·.val) = NetworkSpec.route c.routes (NetHeader.specAddress wanted) ⦄ := by
  unfold fictionet_network.setup.Config.port_for
  rw [← h.routes]
  exact port_for_route cfg.routing h.routing wanted

theorem pairs_spec (cfg : fictionet_network.setup.Config) :
    fictionet_network.setup.Config.pairs cfg ⦃ n => n.val = cfg.windows.pairs.val.length ⦄ := by
  unfold fictionet_network.setup.Config.pairs
  exact NetTimelineBuild.pairs_spec cfg.windows

theorem config_pair_spec (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (f t : Usize) :
    fictionet_network.setup.Config.pair cfg f t ⦃ r =>
      (∀ p, r = some p → ∃ k ∈ cfg.windows.keys.val, k.from = f ∧ k.to = t ∧ k.pair = p) ∧
      (r = none → pairOf c.windows f.val t.val = []) ⦄ := by
  unfold fictionet_network.setup.Config.pair
  exact pair_spec cfg.windows c.windows h.windows.keys f t

theorem config_target_spec (cfg : fictionet_network.setup.Config) (pair : Usize)
    (hp : pair.val < cfg.windows.pairs.val.length) :
    fictionet_network.setup.Config.target cfg pair ⦃ r => r = (cfg.windows.pairs.val[pair.val]).to ⦄ := by
  unfold fictionet_network.setup.Config.target
  exact target_spec cfg.windows pair hp

/-- A pair's phase is the spec's condition between its ports, and the next
start or stop of a window between them. -/
theorem config_phase (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (k : fictionet_network.timeline.Key) (hk : k ∈ cfg.windows.keys.val) (now : Time) :
    fictionet_network.setup.Config.phase cfg k.pair now ⦃ ph =>
      specCondition ph.effect = NetworkSpec.condition c (tval now) k.from.val k.to.val ∧
      ph.until.map tval = nextBoundary (pairOf c.windows k.from.val k.to.val) (tval now) ⦄ := by
  unfold fictionet_network.setup.Config.phase
  rw [condition_pair]
  exact phase_keys cfg.windows c.windows h.windows.keys k hk now

#print axioms new_spec
#print axioms attach_spec
#print axioms attached_spec
#print axioms route_spec
#print axioms mark_gateway_spec
#print axioms add_window_spec
#print axioms link_spec
#print axioms is_gateway_spec
#print axioms ports_spec
#print axioms config_port_for_spec
#print axioms pairs_spec
#print axioms config_pair_spec
#print axioms config_target_spec
#print axioms config_phase

end NetSetup
