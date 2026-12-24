import StackProofs.Top.Accept.WakeLeast

/-! # The duties arm of `WakesFor.ip` of the whole-stack statement: a join that waits

NOT A PROVED CLAUSE. The two private theorems give the second arm of the field `ip` of `WakesFor`
(the deadlines under `ipDuties`) as the text types it, for `poll_at` and `poll_delay`, from one fact
about IP alone that is not on this tree:

`I8`: IP's own wake comes before every deadline of its log under its rules with the text's `ipAsked`
events counted as asked. It is WAKE's (`ipNativeUnifiedRel_wake_before_duties`).

The premise `settings` is the start's: the text's IP settings are the model's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {s : Settings} {n : Nat} {r : Records}

/-- A deadline of the text's IP duties is one of the model's log under the same duties. -/
theorem ip_duty_of_model (records : RecordsOf n m r) (settings : s.ip = m.base.ipCfg) {t : Nat}
    (deadline : Deadline (ipDuties s) r.ipLog t) :
    Deadline (withAsked (IpLayerTop.ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) ipAsked) m.ipLog t := by
  rw [records.ipLog] at deadline
  change Deadline (withAsked (IpLayerTop.ipNativeRoutedRfc s.ip [] [] [] publicInitialSix) ipAsked) m.ipLog t
    at deadline
  rw [settings] at deadline
  exact deadline

/-- The duties arm of `WakesFor.ip` for `poll_at`, from I8. -/
private theorem I8_wakeAt_ip_duties (reached : PublicReached p before m) (records : RecordsOf n m r)
    (table : TcpTableReady p.tcp before.sockets.tcp) (settings : s.ip = m.base.ipCfg)
    (I8 : ∃ w, (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.wake before.ifaceState.stack.ip = ok w ∧
      WakeBefore (withAsked (IpLayerTop.ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) ipAsked)
        m.ipLog w)
    {asked : time.Instant} {due : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.tcp p.udp before.ifaceState asked before.sockets = ok (due, next))
    {step : Step} (shown : StepOf (PublicCall.pollAt (p := p) (before := before) asked due next ran) step) :
    ∀ t, Deadline (ipDuties s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t := by
  obtain ⟨w, ipRun, early⟩ := I8
  obtain ⟨link, linkRun, -⟩ := reached.link_wake_before
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due', _, atRun, -, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans atRun)
  intro t deadline
  have duty := ip_duty_of_model records settings deadline
  rw [shown.clock_after, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead]
  exact before_under read (selected_le_lower selected linkRun ipRun).2 (early duty.1 t duty.2)

/-- The duties arm of `WakesFor.ip` for `poll_delay`, from I8. -/
private theorem I8_wakeIn_ip_duties (reached : PublicReached p before m) (records : RecordsOf n m r)
    (table : TcpTableReady p.tcp before.sockets.tcp) (settings : s.ip = m.base.ipCfg)
    (I8 : ∃ w, (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.wake before.ifaceState.stack.ip = ok w ∧
      WakeBefore (withAsked (IpLayerTop.ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) ipAsked)
        m.ipLog w)
    {asked : time.Instant} {wait : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.tcp p.udp before.ifaceState asked before.sockets = ok (wait, next))
    {step : Step} (shown : StepOf (PublicCall.pollDelay (p := p) (before := before) asked wait next ran) step) :
    ∀ t, Deadline (ipDuties s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) t := by
  obtain ⟨w, ipRun, early⟩ := I8
  obtain ⟨link, linkRun, -⟩ := reached.link_wake_before
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due, wait', -, delayRun, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans delayRun)
  intro t deadline
  have duty := ip_duty_of_model records settings deadline
  rw [shown.clock_after, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead,
    delay_from read]
  exact before_under read (selected_le_lower selected linkRun ipRun).2 (early duty.1 t duty.2)

end StackAcceptJoin
