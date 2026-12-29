import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollReceivePrep
import IpLayer.Top.Rfc.IpRelCore

/-! IPv4 acquisition in the native poll and the IP host form. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack IpLayerHost IpLayerSend Machines.Calls
open FictionetSpec.Ip.Host

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The IP host enters acquisition only on Ethernet. The step and invariant
are for the IP state written by the translated stack setter. -/
theorem set_acquiring4_form
    {s after : stackOn! lm im} {active : Bool}
    {cfg : fictionet_layer_ip.Config} {v4 : List fictionet_layer_ip.Cidr4}
    {v6 : IpLayerHost.Addresses6} {g4 : List U32} {g6 : List U128}
    {hosts : Whole.Hosts} {log : List Whole.Ev} {q : Whole.State}
    (run : IpLayerRuns.Runs hosts ipChoices log q)
    (inv : IpInv (StackEffect.stackMem im) cfg v4 v6 g4 g6 s.ip q)
    (set : Stack.set_acquiring4 lm.mem im.mem s active = ok after) :
    let enabled := match s.link.medium with | .Ethernet => active | .Ip => false
    ∃ q', IpLayerRuns.Runs hosts ipChoices (log ++ [.setAcquiring4 enabled]) q' ∧
      SetAcquiring4Post (StackEffect.stackMem im) cfg v4 v6 g4 g6 s.ip q enabled after.ip q' := by
  intro enabled
  obtain ⟨ip, q', post⟩ := set_acquiring4_spec _ _ _ _ _ _ _ _ inv enabled
  have written : after = { s with ip } := by
    have step := post.set_eq
    unfold Stack.set_acquiring4 at set
    cases medium : s.link.medium <;>
      simp only [medium, enabled, Bool.and_true, Bool.and_false] at step set <;>
      rw [step, Std.bind_ok] at set <;>
      exact (Library.ok_inj set).symm
  rw [written]
  exact ⟨q', .snoc run (Whole.hostStepAnyIds4_of_hostStep post.step), post⟩

/-- The current IP relation keeps both static route tables empty. -/
theorem ip_join_routes_empty
    {hosts : Whole.Hosts} {cfg : fictionet_layer_ip.Config} {v4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : StackEffect.StackIp im} {log : List Whole.Ev} {calls : List IpLayerTop.IpEv}
    (rel : IpLayerTop.IpRelHosts (StackEffect.stackMem im) hosts cfg v4 g4 g6 ct s log calls) :
    s.host.routes4_len = 0#usize ∧ s.host.routes6_len = 0#usize := by
  obtain ⟨_, _, _, _, atState⟩ := rel
  exact ⟨atState.inv.routes4Empty, atState.inv.routes6Empty⟩

#print axioms set_acquiring4_form
#print axioms ip_join_routes_empty

end StackGlue.Poll
