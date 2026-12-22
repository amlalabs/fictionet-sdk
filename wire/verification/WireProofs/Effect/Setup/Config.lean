module

public import WireProofs.Inv.Config.Frame
public import WireProofs.Effect.Lookup.Grow
import all FictionetNetwork.Groups.setup_Config_attach
import all FictionetNetwork.Groups.setup_Config_attached
import all FictionetNetwork.Groups.setup_Config_impl_ports
import all FictionetNetwork.Groups.setup_Config_is_gateway
import all FictionetNetwork.Groups.setup_Config_link
import all FictionetNetwork.Groups.setup_Config_mark_gateway
import all FictionetNetwork.Groups.setup_Config_port_for
import all FictionetNetwork.Groups.setup_Config_route
import all FictionetNetwork.Groups.setup_Setup
import all FictionetNetwork.Groups.setup_Config_new

@[expose] public section

/-! # Effect lemmas for `Config` in `network/src/setup.rs`

Effect lemmas for `Config::new`, `attach`, `attached`, `route`, `mark_gateway`,
`link`, `is_gateway`, `ports`, and `port_for`. Each mutating step preserves
`CInv` through the field-indexed frame lemmas in `WireProofs.Inv.Config.Frame`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetLookupBuild WireRecord WireInvConfig

namespace NetSetup

/-- `new` refuses memory with no row for a route tree's root, and otherwise
makes the empty configuration over the memory it was given. -/
theorem new_spec (memory : Setup) :
    fictionet_network.setup.Config.new mem memory ⦃ r =>
      (r.isSome ↔ 0 < memory.v4.val.length ∧ 0 < memory.v6.val.length) ∧
      ∀ cfg, r = some cfg → ConfigNewPost memory cfg ⦄ := by
  unfold fictionet_network.setup.Config.new
  simp only [mem]
  step with NetLookupBuild.new_spec memory.routes memory.v4 memory.v6 as ⟨o, hs, ho⟩
  cases o with
  | none =>
    rw [spec_ok]
    exact ⟨by simpa using hs, fun _ e => by cases e⟩
  | some routing =>
    rw [spec_ok]
    refine ⟨by simpa using hs, fun cfg e => ?_⟩
    cases e
    have hr := ho routing rfl
    have hinv : CInv (fictionet_network.setup.Config.mk memory.links 0#usize memory.gateways routing)
        empty :=
      { ports := rfl
        links_len := by simp [empty]
        links := by simp [empty]
        gw_len := by simp [empty]
        gateways := fun _ => by simp [empty]
        routing := hr.answers
        routes := by simp [hr.added_empty, empty]
        v4 := by simp [hr.v4_len_one, empty]
        v6 := by simp [hr.v6_len_one, empty] }
    exact
      { inv := hinv
        links_eq := rfl
        gateways_eq := rfl
        routes_eq := hr.routes_eq
        v4_cap := hr.v4_cap
        v6_cap := hr.v6_cap }

/-- `attach` adds a link at the next port, or refuses, changing nothing,
when the memory has no row for another port. -/
theorem attach_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (link : fictionet_network.setup.Link) :
    fictionet_network.setup.Config.attach mem cfg link ⦃ r =>
      SameMemory r.2 cfg ∧
      (r.1 = none → r.2 = cfg) ∧
      (∀ port, r.1 = some port → port.val = c.links.length ∧
        CInv r.2 { c with links := c.links ++ [specLink link] }) ∧
      (c.links.length < cfg.links.val.length → c.links.length < cfg.gateways.val.length →
        r.1.isSome) ⦄ := by
  unfold fictionet_network.setup.Config.attach
  simp only [mem, asMut_ok, bind_ok, uncurry_apply_pair]
  have hp := h.ports
  split
  · rename_i hfull
    rw [spec_ok]
    refine ⟨SameMemory.refl _, fun _ => rfl, fun _ e => by simp at e, fun hl _ => ?_⟩
    have : cfg.links.val.length ≤ cfg.ports.val := by scalar_tac
    omega
  · rename_i hlink
    split
    · rename_i hfull
      rw [spec_ok]
      refine ⟨SameMemory.refl _, fun _ => rfl, fun _ e => by simp at e, fun _ hg => ?_⟩
      have : cfg.gateways.val.length ≤ cfg.ports.val := by scalar_tac
      omega
    · rename_i hgate
      have hl : cfg.ports.val < cfg.links.val.length := by scalar_tac
      have hg : cfg.ports.val < cfg.gateways.val.length := by scalar_tac
      step as ⟨gw1, hgw1⟩
      step as ⟨links1, hlinks1⟩
      step as ⟨i2, hi2⟩
      subst hgw1 hlinks1
      have hsm : SameMemory
          { cfg with
            links := cfg.links.set cfg.ports link
            gateways := cfg.gateways.set cfg.ports false
            ports := i2 } cfg :=
        { links := by simp
          gateways := by simp
          routes := rfl
          v4 := rfl
          v6 := rfl }
      refine ⟨hsm, fun e => by simp at e, fun port e => ?_, fun _ _ => rfl⟩
      simp only [Option.some.injEq] at e
      subst e
      refine ⟨hp, frame_attach h (by intro p hp'; cases p <;> simp_all [ConfigPart.Same]) rfl
        (by simp [hi2, hp]) (by simp; omega) ?_ (by simp; omega) ?_⟩
      · simp only [Slice.set_val_eq, List.length_append, List.length_singleton]
        rw [List.take_add_one, List.take_set_of_le (by omega), List.map_append, h.links, ← hp,
          List.getElem?_set_self hl]
        simp
      · intro q
        rw [h.gateways q]
        simp only [Slice.set_val_eq, List.length_append, List.length_singleton, List.getElem?_set]
        by_cases hq : q = c.links.length
        · subst hq; simp [hp]
        · have hne : cfg.ports.val ≠ q := by rw [hp]; exact Ne.symm hq
          simp only [hne, ↓reduceIte]
          constructor
          · rintro ⟨hq', hg'⟩; exact ⟨Nat.lt_succ_of_lt hq', hg'⟩
          · rintro ⟨hq', hg'⟩; exact ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq') hq, hg'⟩

/-- `attached` says whether a port has a link. -/
theorem attached_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) (port : Usize) :
    fictionet_network.setup.Config.attached mem cfg port ⦃ b =>
      b = decide (port.val < c.links.length) ⦄ := by
  unfold fictionet_network.setup.Config.attached
  simp only [spec_ok, ← h.ports, decide_eq_decide]
  constructor <;> intro <;> scalar_tac

/-- `route` adds a route to an attached port, or refuses, changing nothing,
when the port has no link or the memory has no row for the route. -/
theorem route_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (p : fictionet_core.addresses.Prefix) (port : Usize)
    (hp : (specRoute (p, port)).network.Valid) :
    fictionet_network.setup.Config.route mem cfg p port ⦃ r =>
      SameMemory r.2 cfg ∧
      (r.1 = false → r.2 = cfg) ∧
      (r.1 = true → port.val < c.links.length ∧
        CInv r.2 { c with routes := c.routes ++ [specRoute (p, port)] }) ∧
      (port.val < c.links.length → RouteRoom cfg p → r.1 = true) ⦄ := by
  unfold fictionet_network.setup.Config.route
  step with attached_spec cfg c h port as ⟨b, hb⟩
  split
  · rename_i hbt
    have hlt : port.val < c.links.length := by rw [hb] at hbt; simpa using hbt
    simp only [mem]
    step with add_spec cfg.routing h.routing p port hp as ⟨added, routing, hfalse, htrue, hroom⟩
    refine ⟨?_, fun e => ?_, fun e => ?_, fun _ room => hroom room.1 room.2.1 room.2.2⟩
    · cases added
      · rw [hfalse rfl]; exact SameMemory.refl _
      · have hok := htrue rfl
        exact
          { links := rfl
            gateways := rfl
            routes := hok.routes_cap
            v4 := hok.v4_cap
            v6 := hok.v6_cap }
    · subst e; rw [hfalse rfl]
    · subst e
      have hok := htrue rfl
      refine ⟨hlt, frame_route h (by intro q hq; cases q <;> simp_all [ConfigPart.Same]) rfl rfl
        hok.answers ?_ ?_ ?_⟩
      · simp only; rw [hok.added_eq, List.map_append, h.routes]; rfl
      · rw [routesOf_append]; have := h.v4; have h4 := hok.v4_len_le
        simp only [specRoute] at h4 ⊢
        by_cases hf : Fam false (NetHeader.specAddress p.address) = true <;> simp_all <;> omega
      · rw [routesOf_append]; have := h.v6; have h6 := hok.v6_len_le
        simp only [specRoute] at h6 ⊢
        by_cases hf : Fam true (NetHeader.specAddress p.address) = true <;> simp_all <;> omega
  · rename_i hbf
    have hge : c.links.length ≤ port.val := by rw [hb] at hbf; simpa using hbf
    rw [spec_ok]
    exact ⟨SameMemory.refl _, fun _ => rfl, fun e => by simp at e, fun hlt => absurd hlt (by omega)⟩

/-- `mark_gateway` adds an attached port to the gateways, or refuses. -/
theorem mark_gateway_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) (port : Usize) :
    fictionet_network.setup.Config.mark_gateway mem cfg port ⦃ r =>
      SameMemory r.2 cfg ∧
      (port.val < c.links.length → r.1 = true ∧
        CInv r.2 { c with gateways := c.gateways ++ [port.val] }) ∧
      (c.links.length ≤ port.val → r.1 = false ∧ r.2 = cfg) ⦄ := by
  unfold fictionet_network.setup.Config.mark_gateway
  step with attached_spec cfg c h port as ⟨b, hb⟩
  split
  · rename_i hbt
    have hlt : port.val < c.links.length := by rw [hb] at hbt; simpa using hbt
    have hglt : port.val < cfg.gateways.val.length := by have := h.gw_len; omega
    simp only [mem, asMut_ok, bind_ok, uncurry_apply_pair]
    step as ⟨g1, hg1⟩
    subst hg1
    have hsm : SameMemory { cfg with gateways := cfg.gateways.set port true } cfg :=
      { links := rfl, gateways := by simp, routes := rfl, v4 := rfl, v6 := rfl }
    refine ⟨hsm, fun _ => ?_, fun hge => absurd hlt (by omega)⟩
    refine frame_mark_gateway h (by intro q hq; cases q <;> simp_all [ConfigPart.Same]) rfl rfl
      (by simpa using h.gw_len) fun q => ?_
    simp only [List.mem_append, List.mem_singleton, Slice.set_val_eq]
    rw [h.gateways q, List.getElem?_set]
    by_cases hq : q = port.val
    · subst hq; simp [hlt, hglt]
    · rw [iteF (Ne.symm hq)]
      constructor
      · rintro (hq' | hq')
        · exact hq'
        · exact absurd hq' hq
      · intro hq'; exact Or.inl hq'
  · rename_i hbf
    have hge : c.links.length ≤ port.val := by rw [hb] at hbf; simpa using hbf
    rw [spec_ok]
    exact ⟨SameMemory.refl _, fun hlt => absurd hlt (by omega), fun _ => ⟨rfl, rfl⟩⟩

/-- `link` reads the link at a port. -/
theorem link_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) (port : Usize) :
    fictionet_network.setup.Config.link mem cfg port ⦃ l =>
      l.map specLink = c.links[port.val]? ⦄ := by
  unfold fictionet_network.setup.Config.link
  have hp := h.ports
  split
  · rename_i hge
    have hge' : c.links.length ≤ port.val := by scalar_tac
    simp only [spec_ok, Option.map_none]
    exact (List.getElem?_eq_none hge').symm
  · rename_i hlt
    have hlt' : port.val < c.links.length := by scalar_tac
    have hll := h.links_len
    simp only [mem, asRef_ok, bind_ok]
    step as ⟨l, hl⟩
    simp only [Option.map_some, link_at h hlt', hl]

/-- `is_gateway` says whether a port is a gateway. -/
theorem is_gateway_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) (port : Usize) :
    fictionet_network.setup.Config.is_gateway mem cfg port ⦃ b =>
      (b = true ↔ port.val ∈ c.gateways) ⦄ := by
  unfold fictionet_network.setup.Config.is_gateway
  rw [h.gateways]
  have hp := h.ports
  split
  · rename_i hge
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro hlt; exact absurd hlt (by scalar_tac)
  · rename_i hlt
    have hlt' : port.val < c.links.length := by scalar_tac
    have hgl : port.val < cfg.gateways.val.length := by have := h.gw_len; omega
    simp only [mem, asRef_ok, bind_ok]
    step as ⟨b, hb⟩
    rw [hb, List.getElem?_eq_getElem hgl]
    simp [hlt']

theorem ports_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) :
    fictionet_network.setup.Config.impl.ports mem cfg ⦃ n => n.val = c.links.length ⦄ := by
  unfold fictionet_network.setup.Config.impl.ports
  simp [h.ports]

/-- `port_for` answers the spec's route. -/
theorem config_port_for_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (wanted : fictionet_core.addresses.Address) :
    fictionet_network.setup.Config.port_for mem cfg wanted ⦃ p =>
      p.map (·.val) = NetworkSpec.route c.routes (NetHeader.specAddress wanted) ⦄ := by
  unfold fictionet_network.setup.Config.port_for
  rw [← h.routes]
  exact port_for_route cfg.routing h.routing wanted

end NetSetup
