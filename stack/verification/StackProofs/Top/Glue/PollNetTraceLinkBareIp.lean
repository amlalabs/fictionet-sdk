import StackProofs.Top.Glue.PollNetTraceReached
import LinkLayer.Top.Form.BareIpFlag

/-! # The Link settings of a reached state say "IP alone" exactly on the medium IP

The Link relation of a reached state is the one its medium picks (`configuredLinkLogRelForMedium`), and
each of the three fixes the flag (Link's Top, `BareIpFlag`). -/

open Aeneas Aeneas.Std Result fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- The flag of Link's settings at a state that public calls reach. -/
theorem PublicReached.bareIp {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    m.base.linkCfg.bareIp = (match m.base.medium with | .Ethernet => false | .Ip => true) := by
  obtain ⟨link, rel⟩ : ∃ link, m.base.link.Rel₁ link m.linkLog m.linkEvents :=
    reached.lower.lower.elim (fun staged => ⟨_, m.base.linkClock.at_target staged.link⟩) fun ingress => ⟨_, ingress.link⟩
  rw [m.base.linkRel] at rel
  generalize m.base.medium = medium at rel ⊢
  cases medium with
  | Ip =>
    obtain ⟨_, body⟩ := rel.1
    exact body.inv.bareIp_true
  | Ethernet =>
    by_cases ipv6 : 1280 ≤ m.base.mtu.val
    · rw [configuredLinkLogRelForMedium, ite_eq_left ipv6] at rel
      exact LinkConfigRel.bareIp_false rel.1
    · rw [configuredLinkLogRelForMedium, ite_eq_right ipv6] at rel
      exact DisabledV6EthConfigRel.bareIp_false rel.1

#print axioms PublicReached.bareIp

end StackGlue.Poll
