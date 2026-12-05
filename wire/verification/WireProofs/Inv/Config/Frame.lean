module

public import WireProofs.Record.Config

@[expose] public section

/-! # Field-indexed frame lemmas for `CInv`

Preservation of `NetSetup.CInv` when only a listed subset of `ConfigPart`
fields changes. Each configuration-building step proves `CInv` through its
frame lemma without reconstructing unchanged fields.
-/

namespace WireInvConfig

open NetSetup NetLookupBuild WireRecord

/-- Frame for `CInv` when only `ports`, `links`, and `gateways` change and
the spec adds one link (leaving routes unchanged). -/
theorem frame_attach {a b : Config} {c c' : NetworkSpec.Config}
    (h : CInv a c) (hsame : ConfigSameExcept [.ports, .links, .gateways] a b)
    (hroutes : c'.routes = c.routes)
    (hports : b.ports.val = c'.links.length)
    (hlinks_len : c'.links.length ≤ b.links.val.length)
    (hlinks : (b.links.val.take c'.links.length).map specLink = c'.links)
    (hgw_len : c'.links.length ≤ b.gateways.val.length)
    (hgw : ∀ p, p ∈ c'.gateways ↔ p < c'.links.length ∧ b.gateways.val[p]? = some true) :
    CInv b c' := by
  have hr : a.routing = b.routing := hsame.routing (by decide)
  exact
    { ports := hports
      links_len := hlinks_len
      links := hlinks
      gw_len := hgw_len
      gateways := hgw
      routing := hr ▸ h.routing
      routes := by rw [← hr, hroutes]; exact h.routes
      v4 := by rw [← hr, hroutes]; exact h.v4
      v6 := by rw [← hr, hroutes]; exact h.v6 }

/-- Frame for `CInv` when only `routing` changes and only `c.routes` changes. -/
theorem frame_route {a b : Config} {c c' : NetworkSpec.Config}
    (h : CInv a c) (hsame : ConfigSameExcept [.routing] a b)
    (hlinks_spec : c'.links = c.links) (hgw_spec : c'.gateways = c.gateways)
    (hrouting : Answers b.routing)
    (hroutes : (addedOf b.routing).map specRoute = c'.routes)
    (hv4 : b.routing.v4_len.val ≤ 1 + 32 * routesOf false c'.routes)
    (hv6 : b.routing.v6_len.val ≤ 1 + 128 * routesOf true c'.routes) :
    CInv b c' := by
  have hp : a.ports = b.ports := hsame.ports (by decide)
  have hl : a.links = b.links := hsame.links (by decide)
  have hg : a.gateways = b.gateways := hsame.gateways (by decide)
  exact
    { ports := by rw [← hp, hlinks_spec]; exact h.ports
      links_len := by rw [← hl, hlinks_spec]; exact h.links_len
      links := by rw [← hl, hlinks_spec]; exact h.links
      gw_len := by rw [← hg, hlinks_spec]; exact h.gw_len
      gateways := by rw [← hg, hlinks_spec, hgw_spec]; exact h.gateways
      routing := hrouting
      routes := hroutes
      v4 := hv4
      v6 := hv6 }

/-- Frame for `CInv` when only `gateways` changes and only `c.gateways` changes. -/
theorem frame_mark_gateway {a b : Config} {c c' : NetworkSpec.Config}
    (h : CInv a c) (hsame : ConfigSameExcept [.gateways] a b)
    (hlinks_spec : c'.links = c.links) (hroutes_spec : c'.routes = c.routes)
    (hgw_len : c'.links.length ≤ b.gateways.val.length)
    (hgw : ∀ p, p ∈ c'.gateways ↔ p < c'.links.length ∧ b.gateways.val[p]? = some true) :
    CInv b c' := by
  have hp : a.ports = b.ports := hsame.ports (by decide)
  have hl : a.links = b.links := hsame.links (by decide)
  have hr : a.routing = b.routing := hsame.routing (by decide)
  exact
    { ports := by rw [← hp, hlinks_spec]; exact h.ports
      links_len := by rw [← hl, hlinks_spec]; exact h.links_len
      links := by rw [← hl, hlinks_spec]; exact h.links
      gw_len := hgw_len
      gateways := hgw
      routing := hr ▸ h.routing
      routes := by rw [← hr, hroutes_spec]; exact h.routes
      v4 := by rw [← hr, hroutes_spec]; exact h.v4
      v6 := by rw [← hr, hroutes_spec]; exact h.v6 }

end WireInvConfig
