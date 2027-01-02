import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Id4.HostIds

/-! # Ordered drops at the head of the ICMP queue -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

theorem IpLayerId4.IdsRun.queue_drops {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig} {c : Config} {q left : Whole.State}
    {ids : Whole.Ids4} {t : Nat} {drops : List StackBoundary.Frame}
    (run : Machines.Rfc.Runs (· = q) (Whole.Step cfg ipChoices) (drops.map (Whole.Ev.outTooBig t)) left) :
    IdsRun mem cfg c q ids (drops.map (Whole.Ev.outTooBig t)) left ids :=
  .silent run (fun _ member => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl) (.refl _) (fun _ => rfl)

namespace IpLayerFrontFitting

/-- A run of such drops takes them off the head of the owed messages, each longer than its path
allows and with the rest of its datagram, and changes nothing else. -/
theorem outTooBig_runs {hc : HostConfig} {t : Nat} {q q' : Whole.State} {log : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q) (Whole.Step hc ipChoices) log q') :
    ∀ drops : List StackBoundary.Frame, log = drops.map (Whole.Ev.outTooBig t) →
      WholeDrops (outgrown (q.cfg6 hc) q.paths ·) q.owed drops q'.owed ∧ q' = { q with owed := q'.owed } := by
  induction runs with
  | nil same =>
    subst same
    intro drops none_
    obtain rfl := List.map_eq_nil_iff.mp none_.symm
    exact ⟨.nil, rfl⟩
  | @snoc es mid last e _ step ih =>
    intro drops shape
    obtain ⟨before, one, rfl, first, final⟩ := List.append_eq_map_iff.mp shape
    obtain ⟨f, rfl, rfl⟩ := List.map_eq_singleton_iff.mp final
    obtain ⟨went, same⟩ := ih before first.symm
    obtain ⟨rest, facts⟩ := step_out_too_big_facts step
    have big : outgrown (mid.cfg6 hc) mid.paths f = true := by
      unfold outgrown
      rw [Bool.and_eq_true, decide_eq_true_eq (p := _ < _)]
      exact ⟨facts.is_ipv6, facts.too_big⟩
    rw [same] at big
    rw [facts.owed_head] at went
    refine ⟨?_, by rw [facts.state_eq, same]⟩
    rw [facts.state_eq]
    exact went.snoc big

end IpLayerFrontFitting
