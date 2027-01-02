import IpLayer.Top.Rfc.IpRelCore

/-! # The messages a host lost are the requests its memory refused

Only the loss of a message adds a refusal to the state of the rules (`HostStep.refused`), so after a run the refusals are those
of its start and then those of the messages lost since (`DrawsRun.refused`). The invariant says that they are the memory's own, if it keeps a
record. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem _root_.FictionetSpec.Ip.Host.Whole.step_refused {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (step : Step cfg ch q e q') : q'.refused = q.refused := by
  cases e
  all_goals
    simp only [Step, State.owe] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step | (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

theorem _root_.FictionetSpec.Ip.Host.Whole.HostStep.refused {H : Hosts} {ch : Choices} {q q' : State} {e : Ev}
    (step : HostStep H ch q e q') : q'.refused = q.refused ++ e.refusal.toList := by
  by_cases sets : e.Reconfig
  · rw [show e.refusal = none by cases e <;> first | rfl | exact sets.elim, Option.toList_none, List.append_nil]
    cases e with
    | linkMtu | linkAddress =>
      rcases step with ⟨_, rfl⟩ | ⟨_, h⟩
      · rfl
      · obtain ⟨_, rfl⟩ := reconfigured_eq h
        rfl
    | setGateway4 => obtain ⟨_, _, -, -, rfl⟩ := step; rfl
    | _ => exact sets.elim
  · obtain step | ⟨_, _, rfl, loses⟩ := step.step_or_loses sets
    · have none_ : e.refusal = none := by cases e <;> first | rfl | exact step.elim
      rw [step_refused step, none_, Option.toList_none, List.append_nil]
    · rw [loses.frame]; rfl

theorem _root_.IpLayerId4.DrawsRun.refused {H : Hosts} {ct : State → Prop} {counter : BitVec 32 → BitVec 32 → Nat → Nat}
    {i : Ids4} {l : List Ev} {q : State} (run : DrawsRun H ct counter i l q) {start : List Machines.Storage.Refusal}
    (from_ : ∀ q₀, ct q₀ → q₀.refused = start) : q.refused = start ++ l.filterMap Ev.refusal := by
  have any := run.any
  clear run
  induction any with
  | nil first => simpa using from_ _ first.2
  | @snoc _ _ _ e _ step ih =>
    obtain ⟨_, step, rfl⟩ := step
    rw [List.filterMap_append, ← List.append_assoc, ← ih]
    cases kind : e.refusal <;> simpa [kind] using step.refused

/-- The state `q₀` of the rules that a run starts from has the refusals that the memory of `s₀` counts. -/
def StartRefused (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q₀ : State) : Prop :=
  q₀.refused = Ip.Calls.refused mem s₀.host.icmp.bytes

/-- **The host lost a message for each request that its memory refused since `s₀`, and no other.** -/
theorem IpRelHosts.losses {H : Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ct : State → Prop} (from_ : ∀ q₀, ct q₀ → StartRefused mem s₀ q₀) :
    Ip.Calls.LossesRefused mem s₀ (IpRelHosts mem H c₀ e4 g4 g6 ct) := by
  rintro recorded s l h ⟨_, _, _, q, related⟩
  exact (related.inv.icmpRoom.refused recorded).trans (DrawsRun.refused related.runs from_)

end IpLayerTop
