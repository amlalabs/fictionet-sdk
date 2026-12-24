import StackProofs.Top.Accept.WakeLeast

/-! # `WakesFor.link` of the whole-stack statement: a join that waits

NOT A PROVED CLAUSE. The two private theorems give the field `link` of `WakesFor` as the text types
it, for `poll_at` and `poll_delay` from a state that stands, from one fact about the link layer
alone that is not on this tree:

`L5`: the link's own wake comes before every deadline of the text's Link record, under the text's
`linkRules` and under its `linkDuties`. It is LINK_PROOF's (`link_wake`), and to be said of
`r.linkLog` it needs L3 (the text's form of the link's log), L2 (the start left out of the record)
and the start's settings (`s.link` is the link's configuration).

What the stack adds, proved here: the answer both calls give is read from a wake no later than the
link's (`selected_le_lower`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {g : Program} {r : Records}

/-- `WakesFor.link` for `poll_at`, from L5. -/
private theorem L5_wakeAt_link (stands : StandsAt o s n before g r)
    (L5 : ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake before.ifaceState.stack.link = ok w ∧
      ∀ t, Deadline (linkRules s) r.linkLog t ∨ Deadline (linkDuties s) r.linkLog t →
        w.val ≠ U64.max ∧ w.val < t)
    {asked : time.Instant} {due : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.tcp p.udp before.ifaceState asked before.sockets = ok (due, next))
    {step : Step} (shown : StepOf (PublicCall.pollAt (p := p) (before := before) asked due next ran) step) :
    ∀ t, Deadline (linkRules s) r.linkLog t ∨ Deadline (linkDuties s) r.linkLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t := by
  obtain ⟨m, reached, -, -, table⟩ := stands
  obtain ⟨w, linkRun, early⟩ := L5
  obtain ⟨ip, ipRun, -⟩ := reached.ip_wake_before
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due', _, atRun, -, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans atRun)
  intro t deadline
  rw [shown.clock_after, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead]
  exact before_under read (selected_le_lower selected linkRun ipRun).1 (early t deadline)

/-- `WakesFor.link` for `poll_delay`, from L5. -/
private theorem L5_wakeIn_link (stands : StandsAt o s n before g r)
    (L5 : ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake before.ifaceState.stack.link = ok w ∧
      ∀ t, Deadline (linkRules s) r.linkLog t ∨ Deadline (linkDuties s) r.linkLog t →
        w.val ≠ U64.max ∧ w.val < t)
    {asked : time.Instant} {wait : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.tcp p.udp before.ifaceState asked before.sockets = ok (wait, next))
    {step : Step} (shown : StepOf (PublicCall.pollDelay (p := p) (before := before) asked wait next ran) step) :
    ∀ t, Deadline (linkRules s) r.linkLog t ∨ Deadline (linkDuties s) r.linkLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) t := by
  obtain ⟨m, reached, -, -, table⟩ := stands
  obtain ⟨w, linkRun, early⟩ := L5
  obtain ⟨ip, ipRun, -⟩ := reached.ip_wake_before
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due, wait', -, delayRun, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans delayRun)
  intro t deadline
  rw [shown.clock_after, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead,
    delay_from read]
  exact before_under read (selected_le_lower selected linkRun ipRun).1 (early t deadline)

end StackAcceptJoin
