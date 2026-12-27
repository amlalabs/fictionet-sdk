import IpLayer.Lemmas.Id4.DrawnSent
import IpLayer.Lemmas.Runs
import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # A run of the IP host with its record of IPv4 Identification draws

`DrawsRun H ct l q`: the log `l` runs to `q` by steps of `HostStepAnyIds4`,
with the record of draws `Draws4.next` reads off each step, from a start of
`whole` that `ct` holds of; the datagrams sent agree with the record
(`SentAligned`) and the owed messages with its waiting places (`Places4`).
Every IPv4 message owed is atomic (`OwedAtomic`), so the draws from the
counters are those of the datagrams sent, in order (`DrawnSent`).
At the top this record is the one `wholeExceptIds4` reads its rule over. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost
set_option autoImplicit false

namespace IpLayerTop

/-- A start of `whole` that `ct` holds of, having drawn nothing. -/
def DrawsStart (H : Whole.Hosts) (ct : Whole.State → Prop) (p : Whole.State × Whole.Draws4) : Prop :=
  (IpLayerRuns.Start H p.1 ∧ ct p.1) ∧ p.2 = {}

/-- What the record `a` of the draws keeps true at the state `q` it reached. -/
structure DrawsAgree (q : Whole.State) (a : Whole.Draws4) : Prop where
  aligned : Whole.SentAligned a.drawn a.sent q.sent4
  places : Whole.Places4 ipChoices q a
  drawn : Whole.DrawnSent a.drawn q.sent4
  owed : Whole.OwedAtomic ipChoices q

/-- The run with its record of draws, the record agreeing with the datagrams
sent and the messages owed. -/
def DrawsRun (H : Whole.Hosts) (ct : Whole.State → Prop) (l : List Whole.Ev) (q : Whole.State) : Prop :=
  ∃ a, Machines.Rfc.Runs (DrawsStart H ct) (Whole.StepDraws4Any H ipChoices) l (q, a) ∧
    DrawsAgree q a

private theorem runs_any {H : Whole.Hosts} {ct : Whole.State → Prop} :
    ∀ {l : List Whole.Ev} {p : Whole.State × Whole.Draws4},
      Machines.Rfc.Runs (DrawsStart H ct) (Whole.StepDraws4Any H ipChoices) l p →
      Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ct q₀) (Whole.HostStepAnyIds4 H ipChoices) l p.1 := by
  intro l p r
  induction r with
  | nil start => exact .nil start.1
  | @snoc log p p' e _ step ih =>
      obtain ⟨q, a⟩ := p
      obtain ⟨q', a'⟩ := p'
      exact .snoc ih step.1

/-- The run without its record. -/
theorem DrawsRun.any {H : Whole.Hosts} {ct : Whole.State → Prop} {l : List Whole.Ev} {q : Whole.State}
    (r : DrawsRun H ct l q) :
    Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ct q₀) (Whole.HostStepAnyIds4 H ipChoices) l q := by
  obtain ⟨a, r, -⟩ := r
  exact runs_any r

/-- A start: nothing drawn, nothing sent, nothing owed. -/
theorem DrawsRun.start {H : Whole.Hosts} {ct : Whole.State → Prop} {q : Whole.State}
    (start : IpLayerRuns.Start H q) (holds : ct q) : DrawsRun H ct [] q := by
  have init := start.1
  refine ⟨{}, .nil ⟨⟨start, holds⟩, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [init.2.2.2.1]
    exact Whole.sentAligned_start
  · unfold Whole.Places4
    rw [init.2.1]
    exact List.Forall₂.nil
  · rw [init.2.2.2.1]
    rfl
  · intro f mf
    rw [init.2.1] at mf
    cases mf

/-- A step of `HostStepAnyIds4` keeps the record agreeing, when every IPv4
message owed after it is atomic. -/
theorem DrawsAgree.step {H : Whole.Hosts} {q q' : Whole.State} {a : Whole.Draws4} {e : Whole.Ev}
    (agree : DrawsAgree q a) (step : Whole.HostStepAnyIds4 H ipChoices q e q')
    (owed : Whole.OwedAtomic ipChoices q') : DrawsAgree q' (a.next H ipChoices q e q') := by
  have leaves : ∀ t f, e = .out t f → ∀ d, Whole.owedDatagram4 ipChoices f = some d → Ipv4Atomic d := by
    rintro t f rfl
    refine agree.owed f ?_
    obtain ⟨q₁, s, rfl⟩ := step
    simp only [Whole.HostStep, Whole.Step] at s
    obtain ⟨rest, _, ho, -⟩ := s
    have ho' : q.owed = f :: rest := ho
    rw [ho']
    exact List.mem_cons_self
  have aligned := Whole.sentAligned_step step agree.aligned agree.places leaves
  have places := Whole.places4_step (keeps := fun _ _ => True) agree.places
    ⟨step, rfl, fun _ => trivial⟩
  exact ⟨aligned, places,
    Whole.drawnSent_step step agree.drawn agree.aligned agree.places aligned places agree.owed owed,
    owed⟩

/-- One more step of `HostStepAnyIds4` extends the run and its record, when
every IPv4 message owed after it is atomic. -/
theorem DrawsRun.snoc {H : Whole.Hosts} {ct : Whole.State → Prop} {l : List Whole.Ev}
    {q q' : Whole.State} {e : Whole.Ev} (r : DrawsRun H ct l q)
    (step : Whole.HostStepAnyIds4 H ipChoices q e q') (owed : Whole.OwedAtomic ipChoices q') :
    DrawsRun H ct (l ++ [e]) q' := by
  obtain ⟨a, r, agree⟩ := r
  exact ⟨a.next H ipChoices q e q', .snoc r ⟨step, rfl⟩, agree.step step owed⟩

/-- A run from a start `P` holds of is a run from any start `P` implies. -/
theorem runs_start_imp {Q E : Type} {P P' : Q → Prop} {step : Q → E → Q → Prop}
    (imp : ∀ q, P q → P' q) {l : List E} {q : Q} (r : Machines.Rfc.Runs P step l q) :
    Machines.Rfc.Runs P' step l q := by
  induction r with
  | nil h => exact .nil (imp _ h)
  | snoc _ st ih => exact .snoc ih st

/-- The run without its record or what held of its start. -/
theorem DrawsRun.runs {H : Whole.Hosts} {ct : Whole.State → Prop} {l : List Whole.Ev} {q : Whole.State}
    (r : DrawsRun H ct l q) : IpLayerRuns.Runs H ipChoices l q :=
  runs_start_imp (fun _ h => h.1) r.any

end IpLayerTop
