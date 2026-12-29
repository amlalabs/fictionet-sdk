import LinkLayer.Lemmas.BareIp.Def
import LinkLayer.Lemmas.Progress.FirstSolicit
import LinkLayer.Step.DisabledV6Eth.ModelProjection
import LinkLayer.Top.Form.Agree

/-! # When the form has no first Router Solicitation due

RFC 4861 6.3.7, for the three kinds of link: one on Ethernet with IPv6 whose wake is
still to come, one without IPv6, and a bare IP link. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {cs : LinkConfigState} {t : Nat}

/-- Nothing is due after a log that leaves a state which owes no solicitation. -/
theorem linkConfig_not_due
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (silent : ¬ cs.state.SolicitationOwed t) : ¬ (linkConfigRfc c₀).Due l t :=
  fun ⟨_, runs', owed⟩ => silent ((linkConfigRuns_agree runs' runs).2.solicitationOwed owed)

/-- A link with IPv6 has nothing due at its time while `wake` names a later one. -/
theorem linkConfig_not_due_before_wake {c : _root_.Link.Calls.Config} {s : lm.State} {w : U64}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : StateInv c s cs.state) (sol : LinkLayerTop.SolicitAtInv s)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem s = ok w)
    (later : s.now.val < w.val) : ¬ (linkConfigRfc c₀).Due l s.now.val :=
  linkConfig_not_due runs (LinkLayerProgress.solicitation_not_owed inv sol run later)

/-- An Ethernet link without IPv6 never has it due. -/
theorem linkConfig_not_due_without_ipv6 {c : _root_.Link.Calls.Config} {s : lm.State}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : LinkLayerDisabledV6Eth.DisabledV6EthInv c s cs.state) : ¬ (linkConfigRfc c₀).Due l t :=
  linkConfig_not_due runs fun owed => by
    have on := owed.1
    rw [inv.q_ipv6_disabled] at on; cases on

/-- A bare IP link never has it due. -/
theorem linkConfig_not_due_bareIp {ahead : Prop} {c : _root_.Link.Calls.Config} {s : lm.State}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : LinkLayerBareIp.BareIpInv (ahead := ahead) c s cs.state) : ¬ (linkConfigRfc c₀).Due l t :=
  linkConfig_not_due runs fun ⟨_, ⟨_, on, _⟩, _⟩ => by
    rw [inv.nd_enabled_none] at on; cases on

end LinkLayerForm
