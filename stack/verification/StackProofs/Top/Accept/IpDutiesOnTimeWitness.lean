import StackProofs.Top.Accept.IpDutiesOnTime
import StackProofs.Top.Glue.PollNativeUnifiedIpCallsInTimeWitness

/-! `onTime_withAsked` at a reassembly that is due at 60000 ms: the timeout set to one second at that very
time is in time under IP's duties. Refused are a host that lets the deadline go by, and the lemma without
its second premise: were the timer's end an event that somebody has to ask for, a host with an open
reassembly would keep its rules and miss its duties. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerTop IpLayerTop.FinishWitness
open FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

private abbrev rules := ipNativeRoutedRfc settings addresses [] [] noAddress6

/-- With that reassembly open and nothing owed, IP finishes the log itself. -/
private theorem itself {l : List IpNativeRoutedEv} {st : IpEvolvedState} {t : Nat}
    (run : IpNativeRoutedRuns settings addresses [] [] noAddress6 l st) (reasm : st.q.reasm = half.q.reasm)
    (held : st.q.held = none) (owed : st.q.owed = []) (can : rules.Recoverable l t) :
    ∃ ext, (∀ e ∈ ext, rules.Own e ∧ ipAsked e = false) ∧ rules.From t ext ∧ rules.Finished (l ++ ext) :=
  let ⟨ext, own, from_, finished⟩ := ipNativeRouted_finishes_of_recoverable run
    (fun _ _ inside _ => by rw [reasm] at inside; cases List.mem_singleton.mp inside; exact waiting_sound) held
    (fun _ inside => by rw [owed] at inside; cases inside) can
  ⟨ext, fun e inside => ⟨(own e inside).1, finishes_not_asked e (own e inside).2⟩, from_, finished⟩

theorem oneSecond_onTime_duties : (withAsked rules ipAsked).Recoverable [arrival] 60000 ∧
    OnTime (withAsked rules ipAsked) [arrival] [oneSecond] 60000 60000 :=
  ⟨(withAsked_recoverable rules ipAsked _ _).mpr (itself half_reached rfl rfl rfl oneSecond_onTime.1),
    onTime_withAsked oneSecond_onTime.2 (itself oneSecond_reached rfl rfl rfl)⟩

/-- Wrong: the host lets the deadline go by with the call. -/
theorem oneSecond_late_duties : ¬ OnTime (withAsked rules ipAsked) [arrival] [oneSecond] 60001 60000 := fun late =>
  let ⟨ext, own, from_, finished⟩ := (withAsked_recoverable rules ipAsked _ _).mp (late oneSecond_onTime_duties.1)
  oneSecond_late fun _ => ⟨ext, fun e inside => (own e inside).1, from_, finished⟩

/-- Wrong: `onTime_withAsked` without its second premise. With every event counted as asked, the arrival of
the fragment keeps the rules and not the duties. -/
theorem all_asked_refuted : OnTime rules [] [arrival] 60000 60000 ∧
    ¬ OnTime (withAsked rules fun _ => true) [] [arrival] 60000 60000 := by
  refine ⟨fun _ => oneSecond_onTime.1, fun kept => ?_⟩
  have empty : rules.Finished [] :=
    ⟨⟨start, start_reached, rfl, rfl, rfl⟩, fun pre e post _ _ is => by simp at is⟩
  obtain ⟨ext, own, _, finished⟩ := (withAsked_recoverable rules _ _ _).mp
    (kept ((withAsked_recoverable rules _ _ _).mpr
      ⟨[], List.forall_mem_nil _, List.forall_mem_nil _, empty⟩))
  cases ext with
  | nil => exact half_unfinished finished
  | cons e _ => cases (own e (.head _)).2

#print axioms oneSecond_onTime_duties
#print axioms oneSecond_late_duties
#print axioms all_asked_refuted

end StackAcceptJoin
