import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Id4.HostIds

/-! # Ordered drops at the head of the ICMP queue -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

theorem IpLayerId4.IdsRun.queue_drops {cfg : HostConfig} {c : Config} {q left : Whole.State}
    {ids : Whole.Ids4} {t : Nat} {drops : List StackBoundary.Frame}
    (run : Machines.Rfc.Runs (· = q) (Whole.Step cfg ipChoices) (drops.map (Whole.Ev.outTooBig t)) left) :
    IdsRun cfg c q ids (drops.map (Whole.Ev.outTooBig t)) left ids :=
  .silent run (fun _ member => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl) (.refl _) (fun _ => rfl)

namespace IpLayerFrontFitting

/-- A run of such drops takes them off the head of the owed messages, each longer than its path
allows, and changes nothing else. -/
theorem outTooBig_runs {hc : HostConfig} {t : Nat} {q q' : Whole.State} {log : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q) (Whole.Step hc ipChoices) log q') :
    ∀ drops : List StackBoundary.Frame, log = drops.map (Whole.Ev.outTooBig t) →
      q.owed = drops ++ q'.owed ∧ (∀ f ∈ drops, outgrown (q.cfg6 hc) q.paths f = true) ∧
        q' = { q with owed := q'.owed } := by
  induction runs with
  | nil same =>
    subst same
    intro drops none_
    obtain rfl := List.map_eq_nil_iff.mp none_.symm
    exact ⟨rfl, (fun _ inside => by cases inside), rfl⟩
  | @snoc es mid last e _ step ih =>
    intro drops shape
    obtain ⟨before, one, rfl, first, final⟩ := List.append_eq_map_iff.mp shape
    obtain ⟨f, rfl, rfl⟩ := List.map_eq_singleton_iff.mp final
    obtain ⟨owed, long, same⟩ := ih before first.symm
    obtain ⟨rest, facts⟩ := step_out_too_big_facts step
    have lastOwed : last.owed = rest := by rw [facts.state_eq]
    have big : outgrown (mid.cfg6 hc) mid.paths f = true := by
      unfold outgrown
      rw [Bool.and_eq_true, decide_eq_true_eq (p := _ < _)]
      exact ⟨facts.is_ipv6, facts.too_big⟩
    rw [same] at big
    refine ⟨by rw [owed, facts.owed_head, lastOwed]; simp, fun g inside => ?_, ?_⟩
    · rcases List.mem_append.mp inside with old | new
      · exact long g old
      · obtain rfl := List.mem_singleton.mp new
        exact big
    · rw [facts.state_eq, same]

end IpLayerFrontFitting
