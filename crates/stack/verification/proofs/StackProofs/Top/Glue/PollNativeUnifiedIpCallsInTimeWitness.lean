import IpLayer.Top.Runs.FinishWitness
import StackProofs.Top.Glue.PollNativeRoutedLiftRuns

/-! What `IpCalledInTime.onTime` asks, at a reassembly that is due at 60000 ms: the timeout set to
one second at that very time leaves the reassembly its deadline and the log in time. Refused are a
host that lets the deadline go by, and one that gives the open reassembly the new timeout. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerTop IpLayerTop.FinishWitness
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- `set_reassembly_timeout` of one second, taken. -/
def oneSecond : IpNativeRoutedEv := .evolved (.setting (.timeout 1000#u64 true))

def halfOneSecond : IpEvolvedState :=
  { half with timeout4 := 1000#u64, q := { half.q with timeout4 := 1000 } }

private abbrev rules := ipNativeRoutedRfc settings addresses [] [] noAddress6

theorem oneSecond_reached :
    RoutedDrawsRun settings addresses [] [] noAddress6 (fun _ => True) counters [arrival, oneSecond] halfOneSecond :=
  half_reached.snoc
    ⟨IpSettingStep.timeout_iff.mpr
      ⟨by simp [RfcFormIpReading.reassemblyTimeoutOk, U64.max, U64.numBits], rfl⟩, IpEvolvedEv.noEnd4 rfl⟩ ⟨le_rfl, rfl, rfl⟩

private theorem waiting_only {k : Key} {r : Reassembly} (inside : (k, r) ∈ half.q.reasm) : r = waiting := by
  cases List.mem_singleton.mp inside; rfl

/-- At the deadline itself the call is in time, and the log could be finished before it. -/
theorem oneSecond_onTime : rules.Recoverable [arrival] 60000 ∧ OnTime rules [arrival] [oneSecond] 60000 60000 := by
  refine ⟨ipNativeRouted_recoverable_of_not_overdue (by decide) half_reached half_onTime rfl
    .nil ⟨[], rfl, fun _ inside => by cases inside⟩ _ ?_, fun _ => ipNativeRouted_recoverable_of_not_overdue (by decide) oneSecond_reached
    (ipNativeRouted_onTimeLog_snoc half_onTime half_reached.runsAny fun _ no => by cases no) rfl
    .nil ⟨[], rfl, fun _ inside => by cases inside⟩ _ ?_⟩
  all_goals
    rintro ⟨_, _, inside, _, late⟩
    rw [waiting_only inside] at late
    exact absurd late (by decide)

/-- Wrong: the host lets the deadline go by with the call. -/
theorem oneSecond_late : ¬ OnTime rules [arrival] [oneSecond] 60001 60000 := fun late =>
  ipNativeRouted_overdue_not_recoverable oneSecond_reached.runsAny
    (fun _ _ inside _ => waiting_only inside ▸ waiting_sound)
    ⟨_, waiting, List.mem_singleton_self _, waiting_open, by decide⟩ (late oneSecond_onTime.1)

/-- Wrong: the open reassembly gets the new timeout. In every state the log leads to it is due at
60000. -/
theorem oneSecond_keeps_deadline {st : IpEvolvedState}
    (run : IpNativeRoutedRuns settings addresses [] [] noAddress6 [arrival, oneSecond] st) :
    st.q.reasm ≠ [(Host.key4 AuditR3Witnesses.frag4a, { waiting with deadline := 1000 })] := fun wrong => by
  have same := (ipNativeRoutedRuns_det run oneSecond_reached.runsAny).2.2.2.2.1
  rw [wrong] at same
  exact absurd (congrArg (fun rows => rows.map (·.2.deadline)) same) (by decide)

#print axioms oneSecond_onTime
#print axioms oneSecond_late
#print axioms oneSecond_keeps_deadline

end StackGlue.Poll
