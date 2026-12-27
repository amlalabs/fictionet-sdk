import IpLayer.Lemmas.Id4.HostIds
import IpLayer.Lemmas.Runs

/-! # A run of the IP host with its record of IPv4 Identification draws

`DrawsRun H ct counter i l q`: the log `l` runs to `q` from a start of `whole` that `ct` holds of, by steps of
`StepDraws4` that meet the rule of the counters `counter` picks: the steps of `wholeExceptIds4`. The messages owed
agree with the waiting places of its record (`Places4`), and `i`, the counters of the host, owe the datagrams drawn
what `Ids4.Counted` says. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost IpLayerId4
set_option autoImplicit false

namespace IpLayerTop

/-- The rule of the counters `counter` picks, over a record of draws. -/
abbrev Counts (counter : BitVec 32 → BitVec 32 → Nat → Nat) (_ : Whole.State) (a : Whole.Draws4) : Prop :=
  Ipv4IdentificationCounted counter a.drawn a.sent

/-- A start of `whole` that `ct` holds of, having drawn nothing. -/
def DrawsStart (H : Whole.Hosts) (ct : Whole.State → Prop) (p : Whole.State × Whole.Draws4) : Prop :=
  Whole.StartDraws4 H p ∧ ct p.1

/-- The run with its record of draws, which meets the rule of the counters `counter` picks and leaves the host's
counters at `i`. -/
def DrawsRun (H : Whole.Hosts) (ct : Whole.State → Prop) (counter : BitVec 32 → BitVec 32 → Nat → Nat)
    (i : Whole.Ids4) (l : List Whole.Ev) (q : Whole.State) : Prop :=
  ∃ a, Machines.Rfc.Runs (DrawsStart H ct) (Whole.StepDraws4 (Counts counter) H ipChoices) l (q, a) ∧
    Whole.Places4 ipChoices q a ∧ i.Counted clockCap counter a

variable {H : Whole.Hosts} {ct : Whole.State → Prop} {counter : BitVec 32 → BitVec 32 → Nat → Nat}
  {i i' : Whole.Ids4} {l : List Whole.Ev} {q q' : Whole.State} {e : Whole.Ev}

/-- A start: nothing drawn, nothing owed, every counter as it was made. -/
theorem DrawsRun.start (start : IpLayerRuns.Start H q) (holds : ct q) (made : ∀ b, i.counters b = (0, 0)) :
    DrawsRun H ct counter i [] q := by
  refine ⟨{}, .nil ⟨⟨start.1, start.2, rfl⟩, holds⟩, ?_, .empty made⟩
  unfold Whole.Places4
  rw [start.1.2.1]
  exact List.Forall₂.nil

/-- One more step of `HostStepAnyIds4` extends the run and its record. -/
theorem DrawsRun.snoc (r : DrawsRun H ct counter i l q) (step : Whole.HostStepAnyIds4 H ipChoices q e q')
    (ids : i.Step clockCap counter ipChoices (q.owed ≠ []) (q'.sent4.drop q.sent4.length) e i') :
    DrawsRun H ct counter i' (l ++ [e]) q' := by
  obtain ⟨a, r, places, counted⟩ := r
  have next := counted.step places step ids
  have drew : Whole.StepDraws4 (Counts counter) H ipChoices (q, a) e (q', a.next H ipChoices q e q') :=
    ⟨step, rfl, fun _ => next.counted⟩
  exact ⟨_, .snoc r drew, Whole.places4_step places drew, next⟩

/-- The host's clock advances between two events. -/
theorem DrawsRun.idle (r : DrawsRun H ct counter i l q) (idle : i.Idle i') : DrawsRun H ct counter i' l q := by
  obtain ⟨a, r, places, counted⟩ := r
  exact ⟨a, r, places, by rw [Whole.Ids4.Counted, idle.counters, idle.left]; exact counted.advance idle.now⟩

/-- A run from a start `P` holds of is a run from any start `P` implies. -/
theorem runs_start_imp {Q E : Type} {P P' : Q → Prop} {step : Q → E → Q → Prop}
    (imp : ∀ q, P q → P' q) {l : List E} {q : Q} (r : Machines.Rfc.Runs P step l q) :
    Machines.Rfc.Runs P' step l q := by
  induction r with
  | nil h => exact .nil (imp _ h)
  | snoc _ st ih => exact .snoc ih st

/-- The run is one of `wholeExceptIds4`'s steps. -/
theorem DrawsRun.rfc (r : DrawsRun H ct counter i l q) :
    ∃ a, Machines.Rfc.Runs (Whole.StartDraws4 H) (Whole.StepDraws4 (Counts counter) H ipChoices) l (q, a) := by
  obtain ⟨a, r, -⟩ := r
  exact ⟨a, runs_start_imp (fun _ s => s.1) r⟩

/-- A run with its record is a run without it. -/
theorem runs_of_draws4 {keeps : Whole.State → Whole.Draws4 → Prop} {p : Whole.State × Whole.Draws4}
    {P : Whole.State × Whole.Draws4 → Prop} {P' : Whole.State → Prop} (imp : ∀ p, P p → P' p.1)
    (r : Machines.Rfc.Runs P (Whole.StepDraws4 keeps H ipChoices) l p) :
    Machines.Rfc.Runs P' (Whole.HostStepAnyIds4 H ipChoices) l p.1 := by
  induction r with
  | nil start => exact .nil (imp _ start)
  | @snoc log p p' e _ step ih =>
      obtain ⟨q, a⟩ := p
      obtain ⟨q', a'⟩ := p'
      exact .snoc ih step.1

/-- The run without its record. -/
theorem DrawsRun.any (r : DrawsRun H ct counter i l q) :
    Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ct q₀) (Whole.HostStepAnyIds4 H ipChoices) l q := by
  obtain ⟨a, r, -⟩ := r
  exact runs_of_draws4 (fun _ s => ⟨⟨s.1.1, s.1.2.1⟩, s.2⟩) r

/-- The run without its record or what held of its start. -/
theorem DrawsRun.runs (r : DrawsRun H ct counter i l q) : IpLayerRuns.Runs H ipChoices l q :=
  runs_start_imp (fun _ h => h.1) r.any

end IpLayerTop
