import LinkLayer.Lemmas.Nd.Heard
import LinkLayer.Top.Form.Rule

/-! # What holds of the link addresses that Link holds

What is true of each link address that a message of the log brought is true of all that Link holds (`linkConfigRuns_linked`). -/

open Machines LinkLayerNdRecv

set_option autoImplicit false

namespace LinkLayerForm

variable {c : _root_.Link.Calls.Config} {log : List LinkConfigEv} {q q' : LinkConfigState} {e : LinkConfigEv}
  {link : _root_.Link.Nd.Ip6 → _root_.Link.Eth.Mac → Prop}

/-- **Each link address that Link holds came in a message of the log.** -/
theorem linkConfigRuns_linked (bound : c.configuredMtuBound = true)
    (runs : Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log q)
    (brought : ∀ n, .normal n ∈ log → Took n → ∀ a mac, Brings a mac n → link a mac) :
    ∀ a mac, linkOf q.state.nd a = some mac → link a mac := by
  induction runs with
  | nil start => subst start; exact fun _ _ is => (by cases is)
  | @snoc _ q _ e _ step ih =>
    have was := ih fun n here => brought n (List.mem_append_left _ here)
    cases e with
    | normal n =>
      exact linked_step was (brought n List.mem_concat_self (took (c := effectiveConfig c q) bound step.1)) step.1
    | directAddress4 | directRequest6 => refine linked_step was ?_ step.1; simp [Brings]
    | directSetIpv4Broadcasts | directSetAddress => obtain rfl := step; exact was
    | directLearn4 => obtain ⟨-, rfl⟩ := step; exact was

end LinkLayerForm
