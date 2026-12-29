import LinkLayer.Inv.State.Invariant
import PartFrame
import LinkLayer.Record.Link
import LinkLayer.Record.Spec

/-! # Frame for `StateInv`: ND routers, destinations, variables, RS and the due bound

`NdFld` names each field of `LinkLayerState.StateInv` in this group, with
`holds` (the field's statement, word for word), `reads` and `specReads`
(the native and RFC-state parts it reads), `ofInv`, and `frame`: a
field holds after any step that keeps every part it reads. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host
open LinkLayerState LinkRecord

set_option autoImplicit false
open PartFrame

namespace LinkStateFrame

variable {lm : _root_.Link.Calls.LinkMemory}

/-- One field of `StateInv` in this group. -/
inductive NdFld where
  | routersNodup | routersEq | routersFields | routerTold | routerPlaces | routerNext | destsNodup | destsNonmcast | destNextLt | destsEq
  | varsEq | mtuBounds | retransBounds | reachableBounds | enabledEq | enabledInv | rsLen
  | rsLast | rsSolicitAt | rsAsked | dueBoundFld | random | nonces
  deriving DecidableEq, Repr

/-- The `Part`s of the native record that each field reads. -/
def NdFld.reads : NdFld → List Part
  | .routersNodup => [.ndRouters]
  | .routersEq => [.ndRouters]
  | .routersFields => [.ndRouters, .now]
  | .routerTold => [.ndRouterTold]
  | .routerPlaces => [.ndRouters]
  | .routerNext => [.ndRouterNext]
  | .destsNodup => [.ndDests]
  | .destsNonmcast => [.ndDests]
  | .destNextLt => [.ndDestNext]
  | .destsEq => [.ndDests]
  | .varsEq => [.ndLinkMtu, .ndCurHopLimit, .ndBaseReachableMs, .ndReachableMs, .ndRetransMs]
  | .mtuBounds => [.ndLinkMtu, .deviceMtu]
  | .retransBounds => [.ndRetransMs]
  | .reachableBounds => [.ndReachableMs, .ndBaseReachableMs]
  | .enabledEq => [.ndEnabled, .ndEnabledAt]
  | .enabledInv => [.ndEnabled, .ndSolicitations, .ndEnabledAt, .ndRsDelay, .now]
  | .rsLen => [.ndSolicitations, .now]
  | .rsLast => [.ndSolicitations, .ndEnabledAt, .ndRsDelay, .ndLastRs, .now]
  | .rsSolicitAt => [.ndSolicitAt, .ndEnabled, .ndEnabledAt]
  | .rsAsked => [.ndEnabled, .ndSolicitations, .ndSolicitAt]
  | .dueBoundFld => [.due, .ndSolicitAt, .ndOwnLen, .ndOwn, .ndCache, .ndRetransMs, .ndRouters]
  | .random => [.ndRandom]
  | .nonces => [.ndNonces]

/-- The `SpecPart`s of the RFC state that each field reads. -/
def NdFld.specReads : NdFld → List SpecPart
  | .routersNodup => []
  | .routersEq => [.ndRouters]
  | .routersFields => []
  | .routerTold => [.ndRouterTold]
  | .routerPlaces => [.ndRouterPlaces]
  | .routerNext => [.ndRouterNext]
  | .destsNodup => []
  | .destsNonmcast => []
  | .destNextLt => []
  | .destsEq => [.ndDest]
  | .varsEq => [.ndVars]
  | .mtuBounds => []
  | .retransBounds => []
  | .reachableBounds => []
  | .enabledEq => [.ndEnabled]
  | .enabledInv => []
  | .rsLen => [.ndRs, .ndRas]
  | .rsLast => [.ndRs, .ndRas]
  | .rsSolicitAt => [.ndRs, .ndRas]
  | .rsAsked => []
  | .dueBoundFld => []
  | .random => []
  | .nonces => []

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def NdFld.Touched (f : NdFld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged

/-- Each field's exact statement in `StateInv`. -/
def NdFld.holds (f : NdFld) (_c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) : Prop :=
  match f with
  | .routersNodup => ∀ i j, i < 2 → j < 2 → i ≠ j →
        ∀ r1 r2, s.nd.routers.val[i]? = some r1 → s.nd.routers.val[j]? = some r2 →
          r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address
  | .routersEq => ∀ a : _root_.Link.Nd.Ip6,
        q.nd.routers a =
          (s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
            (fun r => r.since.val + r.lifetime_ms.val)
  | .routersFields => ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 →
        r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val)
  | .routerTold => q.nd.routerTold = routerOf s.nd.router_told
  | .routerPlaces => q.nd.routerPlaces = s.nd.routers.val.map (fun r => routerOf r.address)
  | .routerNext => q.nd.routerNext = s.nd.router_next.val ∧ s.nd.router_next.val < 2
  | .destsNodup => ∀ i j, i < 8 → j < 8 → i ≠ j →
        ∀ d1 d2, s.nd.dests.val[i]? = some d1 → s.nd.dests.val[j]? = some d2 →
          d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination
  | .destsNonmcast => ∀ d ∈ s.nd.dests.val, d.destination ≠ 0#u128 →
        d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff
  | .destNextLt => s.nd.dest_next.val < 8
  | .destsEq => ∀ a : _root_.Link.Nd.Ip6,
        q.nd.dest a =
          (s.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
            (fun d => ip6Of d.hop)
  | .varsEq => q.nd.vars =
        ⟨s.nd.link_mtu.val, s.nd.cur_hop_limit.val, s.nd.base_reachable_ms.val,
         s.nd.reachable_ms.val, s.nd.retrans_ms.val⟩
  | .mtuBounds => 1280 ≤ s.nd.link_mtu.val ∧ s.nd.link_mtu.val ≤ s.device_mtu.val
  | .retransBounds => 0 < s.nd.retrans_ms.val ∧ s.nd.retrans_ms.val ≤ U32.max
  | .reachableBounds => 0 < s.nd.reachable_ms.val ∧ s.nd.base_reachable_ms.val ≤ U32.max ∧
        _root_.Link.Nd.Host.ReachableTimeOk s.nd.base_reachable_ms.val s.nd.reachable_ms.val
  | .enabledEq => (q.nd.enabled = match s.nd.enabled with | .No => none | .Yes => some s.nd.enabled_at.val)
  | .enabledInv => (s.nd.enabled = .No → s.nd.solicitations = 0#u8) ∧
        (s.nd.enabled = .Yes → s.nd.enabled_at.val ≤ s.now.val ∧ 1 ≤ s.nd.rs_delay.val ∧ s.nd.rs_delay.val ≤ 1000)
  | .rsLen => q.nd.rs.length = s.nd.solicitations.val ∧ s.nd.solicitations.val ≤ 3 ∧
        (∀ a ∈ q.nd.ras, a ≤ s.now.val)
  | .rsLast => (s.nd.solicitations = 0#u8 → ∀ a ∈ q.nd.ras,
          s.nd.enabled_at.val + s.nd.rs_delay.val ≤ a →
          ∃ m : U64, s.nd.last_rs = .At m ∧ a ≤ m.val ∧ m.val ≤ s.now.val) ∧
        (s.nd.solicitations ≠ 0#u8 → ∃ l : U64, s.nd.last_rs = .At l ∧ l.val ≤ s.now.val ∧
          ∀ t ∈ q.nd.rs, t ≤ l.val)
  | .rsSolicitAt => s.nd.solicit_at ≠ core.num.U64.MAX →
        s.nd.enabled = .Yes ∧
        _root_.Link.Nd.Host.RsTimes s.nd.enabled_at.val q.nd.rs q.nd.ras ∧
        (∀ a ∈ q.nd.ras, ∀ t ∈ q.nd.rs, ¬ t ≤ a)
  | .rsAsked => s.nd.enabled = .Yes → s.nd.solicitations = 0#u8 →
        s.nd.solicit_at ≠ core.num.U64.MAX
  | .dueBoundFld => dueBound s
  | .random => LinkEffect.Nd.StreamOk s.nd.random
  | .nonces => LinkEffect.Nd.StreamOk s.nd.nonces

/-- Every field of this group holds of a state satisfying `StateInv`. -/
theorem NdFld.ofInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (h : StateInv c s q) :
    ∀ f : NdFld, f.holds c s q := by
  intro f
  cases f with
  | routersNodup => exact h.routers_nodup
  | routersEq => exact h.routers_eq
  | routersFields => exact h.routers_fields
  | routerTold => exact h.router_told
  | routerPlaces => exact h.router_places
  | routerNext => exact h.router_next
  | destsNodup => exact h.dests_nodup
  | destsNonmcast => exact h.dests_nonmcast
  | destNextLt => exact h.dest_next_lt
  | destsEq => exact h.dests_eq
  | varsEq => exact h.vars_eq
  | mtuBounds => exact h.mtu_bounds
  | retransBounds => exact h.retrans_bounds
  | reachableBounds => exact h.reachable_bounds
  | enabledEq => exact h.enabled_eq
  | enabledInv => exact h.enabled_inv
  | rsLen => exact h.rs_len
  | rsLast => exact h.rs_last
  | rsSolicitAt => exact h.rs_solicit_at
  | rsAsked => exact h.rs_asked
  | dueBoundFld => exact h.due_bound
  | random => exact h.random
  | nonces => exact h.nonces

/-- A field holds after a step that keeps every part it reads. -/
theorem NdFld.frame (f : NdFld) {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State}
    (ha : LinkAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds c s q) : f.holds c s' q' := by
  cases f with
  | routersNodup =>
    have e0 : s'.nd.routers = s.nd.routers := ha .ndRouters (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0]
    exact h
  | routersEq =>
    have e0 : s'.nd.routers = s.nd.routers := ha .ndRouters (by decide)
    have g0 : q'.nd.routers = q.nd.routers := hq .ndRouters (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | routersFields =>
    have e0 : s'.nd.routers = s.nd.routers := ha .ndRouters (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | routerTold =>
    have e0 : s'.nd.router_told = s.nd.router_told := ha .ndRouterTold (by decide)
    have g0 : q'.nd.routerTold = q.nd.routerTold := hq .ndRouterTold (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | routerPlaces =>
    have e0 : s'.nd.routers = s.nd.routers := ha .ndRouters (by decide)
    have g0 : q'.nd.routerPlaces = q.nd.routerPlaces := hq .ndRouterPlaces (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | routerNext =>
    have e0 : s'.nd.router_next = s.nd.router_next := ha .ndRouterNext (by decide)
    have g0 : q'.nd.routerNext = q.nd.routerNext := hq .ndRouterNext (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | destsNodup =>
    have e0 : s'.nd.dests = s.nd.dests := ha .ndDests (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0]
    exact h
  | destsNonmcast =>
    have e0 : s'.nd.dests = s.nd.dests := ha .ndDests (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0]
    exact h
  | destNextLt =>
    have e0 : s'.nd.dest_next = s.nd.dest_next := ha .ndDestNext (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0]
    exact h
  | destsEq =>
    have e0 : s'.nd.dests = s.nd.dests := ha .ndDests (by decide)
    have g0 : q'.nd.dest = q.nd.dest := hq .ndDest (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | varsEq =>
    have e0 : s'.nd.link_mtu = s.nd.link_mtu := ha .ndLinkMtu (by decide)
    have e1 : s'.nd.cur_hop_limit = s.nd.cur_hop_limit := ha .ndCurHopLimit (by decide)
    have e2 : s'.nd.base_reachable_ms = s.nd.base_reachable_ms := ha .ndBaseReachableMs (by decide)
    have e3 : s'.nd.reachable_ms = s.nd.reachable_ms := ha .ndReachableMs (by decide)
    have e4 : s'.nd.retrans_ms = s.nd.retrans_ms := ha .ndRetransMs (by decide)
    have g0 : q'.nd.vars = q.nd.vars := hq .ndVars (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1, e2, e3, e4, g0]
    exact h
  | mtuBounds =>
    have e0 : s'.nd.link_mtu = s.nd.link_mtu := ha .ndLinkMtu (by decide)
    have e1 : s'.device_mtu = s.device_mtu := ha .deviceMtu (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | retransBounds =>
    have e0 : s'.nd.retrans_ms = s.nd.retrans_ms := ha .ndRetransMs (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0]
    exact h
  | reachableBounds =>
    have e0 : s'.nd.reachable_ms = s.nd.reachable_ms := ha .ndReachableMs (by decide)
    have e1 : s'.nd.base_reachable_ms = s.nd.base_reachable_ms := ha .ndBaseReachableMs (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | enabledEq =>
    have e0 : s'.nd.enabled = s.nd.enabled := ha .ndEnabled (by decide)
    have e1 : s'.nd.enabled_at = s.nd.enabled_at := ha .ndEnabledAt (by decide)
    have g0 : q'.nd.enabled = q.nd.enabled := hq .ndEnabled (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h
  | enabledInv =>
    have e0 : s'.nd.enabled = s.nd.enabled := ha .ndEnabled (by decide)
    have e1 : s'.nd.solicitations = s.nd.solicitations := ha .ndSolicitations (by decide)
    have e2 : s'.nd.enabled_at = s.nd.enabled_at := ha .ndEnabledAt (by decide)
    have e3 : s'.nd.rs_delay = s.nd.rs_delay := ha .ndRsDelay (by decide)
    have e4 : s'.now = s.now := ha .now (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1, e2, e3, e4]
    exact h
  | rsLen =>
    have e0 : s'.nd.solicitations = s.nd.solicitations := ha .ndSolicitations (by decide)
    have e1 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.nd.rs = q.nd.rs := hq .ndRs (by decide)
    have g1 : q'.nd.ras = q.nd.ras := hq .ndRas (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1, g0, g1]
    exact h
  | rsLast =>
    have e0 : s'.nd.solicitations = s.nd.solicitations := ha .ndSolicitations (by decide)
    have e1 : s'.nd.last_rs = s.nd.last_rs := ha .ndLastRs (by decide)
    have e2 : s'.now = s.now := ha .now (by decide)
    have e3 : s'.nd.enabled_at = s.nd.enabled_at := ha .ndEnabledAt (by decide)
    have e4 : s'.nd.rs_delay = s.nd.rs_delay := ha .ndRsDelay (by decide)
    have g0 : q'.nd.rs = q.nd.rs := hq .ndRs (by decide)
    have g1 : q'.nd.ras = q.nd.ras := hq .ndRas (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1, e2, e3, e4, g0, g1]
    exact h
  | rsSolicitAt =>
    have e0 : s'.nd.solicit_at = s.nd.solicit_at := ha .ndSolicitAt (by decide)
    have e1 : s'.nd.enabled = s.nd.enabled := ha .ndEnabled (by decide)
    have e2 : s'.nd.enabled_at = s.nd.enabled_at := ha .ndEnabledAt (by decide)
    have g0 : q'.nd.rs = q.nd.rs := hq .ndRs (by decide)
    have g1 : q'.nd.ras = q.nd.ras := hq .ndRas (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1, e2, g0, g1]
    exact h
  | rsAsked =>
    have e0 : s'.nd.enabled = s.nd.enabled := ha .ndEnabled (by decide)
    have e1 : s'.nd.solicitations = s.nd.solicitations := ha .ndSolicitations (by decide)
    have e2 : s'.nd.solicit_at = s.nd.solicit_at := ha .ndSolicitAt (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0, e1, e2]
    exact h
  | dueBoundFld =>
    have e0 : s'.due = s.due := ha .due (by decide)
    have e1 : s'.nd.solicit_at = s.nd.solicit_at := ha .ndSolicitAt (by decide)
    have e2 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    have e3 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    have e4 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    have e5 : s'.nd.retrans_ms = s.nd.retrans_ms := ha .ndRetransMs (by decide)
    have e6 : s'.nd.routers = s.nd.routers := ha .ndRouters (by decide)
    simp only [NdFld.holds] at h ⊢
    unfold dueBound at h ⊢
    simp only [e0, e1, e2, e3, e4, e6, nsDueAt_congr e3 e2 e5]
    exact h
  | random =>
    have e0 : s'.nd.random = s.nd.random := ha .ndRandom (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0]
    exact h
  | nonces =>
    have e0 : s'.nd.nonces = s.nd.nonces := ha .ndNonces (by decide)
    simp only [NdFld.holds] at h ⊢
    simp only [e0]
    exact h

end LinkStateFrame
