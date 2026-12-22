import StackProofs.Top.Glue.PollPublicPollJoinSince
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed

/-! The law the composition asks of IP, at the model's fields. -/

open Aeneas Aeneas.Std fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The clause the model names is the clause of the law. -/
theorem publicOwedOutputs_iff {m : PublicModel p} {ip : StackDriven.IpState p.R p.MB} {l : List IpNativeRoutedEv} :
    PublicOwedOutputs m ip l ↔ IpOwedAt m.owed ip l :=
  ⟨fun ⟨next, goes, at_⟩ => ⟨next, at_.layer, goes, at_.layer.symm ▸ at_.here, at_.sent⟩,
    fun ⟨next, layer, clause⟩ => ⟨next, clause.follows, layer, layer ▸ clause.here, clause.sent⟩⟩

/-- **IP's law for a public poll.** `calls` is the book over IP's native calls, and `fit` gives what an
arrival asks of a reached IP layer. -/
theorem public_ip_spec (p : PublicProfile) {Fit : StackDriven.IpState p.R p.MB → Prop} (calls : IpCallsKeep p.R p.MB Fit)
    (fit : ∀ (m : PublicModel p) {ip l h},
      IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart ip l h → Fit ip) : PublicIpSpec p := by
  intro m
  have same : PublicIpRel m = IpOwedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart m.owed := by
    funext ip l h
    exact propext (and_congr_right fun _ => publicOwedOutputs_iff)
  rw [same]
  exact ipOwed_admittedClockSpec m.base.ipMtu calls (fit m) m.owed

#print axioms public_ip_spec

end StackGlue.Poll
