import IpLayer.Top.Routed.SettleOwed
import IpLayer.Lemmas.ReportPrefixInv

/-! # Queue drops on the routed record before an ICMP report -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerFrontFitting IpLayerId4 Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

private theorem report_drops (at_ : RoutedAt mem c₀ h s st) {t : Nat}
    {log : List Whole.Ev} {left : Whole.State}
    (raw : Rfc.Runs (· = st.q) (Whole.Step h.host ipChoices) log left) :
    ∀ drops : List StackBoundary.Frame, log = drops.map (Whole.Ev.outTooBig t) →
      left = { st.q with owed := left.owed } ∧
        Rfc.Runs (· = st) (ReasonedStep c₀)
          (drops.map fun f => .evolved (.normal (.outTooBig t f))) { st with q := left } := by
  induction raw with
  | nil same =>
    intro drops empty
    obtain rfl := List.map_eq_nil_iff.mp empty.symm
    cases same
    exact ⟨by cases st.q; rfl, .nil rfl⟩
  | @snoc es mid last e before step ih =>
    intro drops shape
    obtain ⟨prior, one, rfl, first, final⟩ := List.append_eq_map_iff.mp shape
    obtain ⟨f, rfl, rfl⟩ := List.map_eq_singleton_iff.mp final
    obtain ⟨mid_eq, run⟩ := ih prior first.symm
    obtain ⟨rest, facts⟩ := step_out_too_big_facts step
    have host_eq : ({ st with q := mid } : IpEvolvedState).hostConfig c₀ = h.host := by
      rw [mid_eq]
      exact at_.host
    rw [← host_eq] at step
    have next : ReasonedStep c₀ { st with q := mid } (.evolved (.normal (.outTooBig t f))) { st with q := last } := by
      refine ⟨⟨IpEvolvedStep.normal (st := { st with q := mid }) (by not_sets_host) _ id step,
        IpEvolvedEv.noEnd4 rfl⟩, trivial, fun _ _ _ more same => ?_⟩
      have lengths := congrArg List.length same
      rw [facts.owed_head] at lengths
      have := (List.dropWhile_suffix (l := rest) laterFragment).length_le
      simp only [facts.state_eq, List.length_cons, List.length_append] at lengths
      omega
    refine ⟨?_, ?_⟩
    · rw [facts.state_eq, mid_eq]
    · simpa only [List.map_append, List.map_singleton] using run.snoc next

/-- Queue drops do not draw from the IPv4 identification counters. -/
theorem RoutedAt.drops_run (at_ : RoutedAt mem c₀ h s st) {t : Nat} {left : Whole.State} {drops : List StackBoundary.Frame}
    (raw : Rfc.Runs (· = st.q) (Whole.Step h.host ipChoices) (drops.map (Whole.Ev.outTooBig t)) left) (i : Whole.Ids4) :
    ReasonedRun c₀ st i (drops.map fun f => .evolved (.normal (.outTooBig t f))) { st with q := left } i := by
  refine .still (report_drops at_ raw drops rfl).2 fun e member _ _ => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  exact IdsStep.still rfl

theorem RoutedAt.report_prefix (at_ : RoutedAt mem c₀ h s st)
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {t : Nat}
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State} {drops : List StackBoundary.Frame}
    (prefix_ : ReportPrefix mem h.host host st.q now t ring left drops) :
    ReasonedRun c₀ st (hostIds s.host) (drops.map fun f => .evolved (.normal (.outTooBig t f)))
      { st with q := left } (hostIds s.host) :=
  at_.drops_run prefix_.runs _

end IpLayerTop
