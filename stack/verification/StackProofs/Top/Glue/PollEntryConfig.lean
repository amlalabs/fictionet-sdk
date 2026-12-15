import StackProofs.Top.Glue.PollReceivePrep
import IpLayer.Top.Rfc.IpRelCore

/-! IPv4 acquisition in the native poll and the IP host form. -/

open Aeneas Aeneas.Std Result
open fictionet_stack IpLayerHost IpLayerSend Machines.Calls
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The IP host enters acquisition only on Ethernet. The step and invariant
are for the IP state written by the translated stack setter. -/
theorem set_acquiring4_form
    {s after : Stack R MB} {active : Bool}
    {cfg : fictionet_layer_ip.Config} {v4 : List fictionet_layer_ip.Cidr4}
    {v6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128}
    {hosts : Whole.Hosts} {log : List Whole.Ev} {q : Whole.State}
    (run : IpLayerRuns.Runs hosts ipChoices log q)
    (inv : IpInv (StackEffect.stackMem R MB) cfg v4 v6 g4 g6 s.ip q)
    (set : Stack.set_acquiring4 s active = ok after) :
    let enabled := match s.link.medium with | .Ethernet => active | .Ip => false
    ∃ q', IpLayerRuns.Runs hosts ipChoices (log ++ [.setAcquiring4 enabled]) q' ∧
      SetAcquiring4Post (StackEffect.stackMem R MB) cfg v4 v6 g4 g6 s.ip q enabled after.ip q' := by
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
  exact ⟨q', .snoc run post.step, post⟩

private theorem ip_no_acquiring_request (before calls : List IpLayerTop.IpEv) (b : Bool) :
    Whole.FromTransport.setAcquiring4 b ∉ tookAbove RfcFormIpReading.ipReading before calls := by
  induction calls generalizing before with
  | nil => simp [tookAbove]
  | cons e calls ih =>
    intro mem
    simp only [tookAbove, List.mem_append] at mem
    rcases mem with first | later
    · cases e with
      | above w =>
        have eq := List.mem_singleton.mp first
        cases w with
        | unit | request => cases eq
        | call query => cases query <;> cases eq
        | refusal why =>
          rcases why with ((transport | error) | probe) | port <;> cases eq
      | released =>
        have eq : Whole.FromTransport.setAcquiring4 b = .releaseHeld :=
          List.mem_singleton.mp first
        cases eq
      | _ => cases first
    · exact ih _ later

/-- The current IP call reading has no acquisition request. A log
containing this host step cannot satisfy its input equality. -/
theorem ip_kept_excludes_acquiring
    {hosts : Whole.Hosts} {log : List Whole.Ev} {calls : List IpLayerTop.IpEv}
    (kept : Kept (Whole.whole hosts ipChoices) RfcFormIpReading.ipReading log calls)
    (b : Bool) : Whole.Ev.setAcquiring4 b ∉ log := by
  intro mem
  apply ip_no_acquiring_request [] calls b
  rw [← kept.above]
  exact List.mem_flatMap.mpr ⟨_, mem, List.mem_singleton_self _⟩

private theorem mode_kept {hosts : Whole.Hosts} {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.HostStep hosts ipChoices q e q')
    (other : ∀ b, e ≠ .setAcquiring4 b) : q'.acquiring4 = q.acquiring4 := by
  by_cases config : e.Reconfig
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, mode, _⟩ := step.reconfig_frame config
    exact mode
  replace step := (Whole.hostStep_iff config).mp step
  cases e
  case setAcquiring4 b => exact (other b rfl).elim
  all_goals
    simp only [Whole.Step, Whole.State.owe, Whole.Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

private theorem mode_of_run {hosts : Whole.Hosts} {log : List Whole.Ev} {q : Whole.State}
    (run : IpLayerRuns.Runs hosts ipChoices log q)
    (none : ∀ b, Whole.Ev.setAcquiring4 b ∉ log) : q.acquiring4 = false := by
  induction run with
  | nil start => exact start.1.fields.not_acquiring
  | snoc _ step ih =>
    rw [mode_kept step (fun b eq => none b (List.mem_append_right _ (List.mem_singleton.mpr eq.symm)))]
    exact ih (fun b mem => none b (List.mem_append_left _ mem))

/-- Every IP state covered by the current join relation has acquisition off
and both static route tables empty. -/
theorem ip_join_configuration
    {hosts : Whole.Hosts} {cfg : fictionet_layer_ip.Config} {v4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : StackEffect.StackIp R MB} {log : List Whole.Ev} {calls : List IpLayerTop.IpEv}
    (rel : IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) hosts cfg v4 g4 g6 ct s log calls) :
    s.host.acquiring4 = .No ∧ s.host.routes4_len = 0#usize ∧ s.host.routes6_len = 0#usize := by
  obtain ⟨_, _, _, q, atState⟩ := rel
  refine ⟨?_, atState.inv.routes4Empty, atState.inv.routes6Empty⟩
  have mode := mode_of_run atState.runsInit (ip_kept_excludes_acquiring atState.kept)
  rw [atState.inv.acquiring4] at mode
  cases h : s.host.acquiring4 with
  | No => rfl
  | OnLink => rw [h] at mode; cases mode

#print axioms set_acquiring4_form
#print axioms ip_kept_excludes_acquiring
#print axioms ip_join_configuration

end StackGlue.Poll
