import StackProofs.Top.Accept.WakeLeast

/-! # The duties arm of `WakesFor.ip` of the whole-stack statement, at one call

The second arm of the field `ip` of `WakesFor`: the answer of `poll_at` and of `poll_delay` is before
every deadline of IP's record under `ipDuties`, the rules with the settings of the program counted as
calls from above.

IP's own wake comes before each such deadline (`ipNativeUnifiedRel_wake_before_duties`), since no event
that finishes IP's log is a setting (`finishes_not_asked`). The stack answers from a wake no later than
IP's (`selected_le_lower`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

/-- No event by which IP finishes its log is a setting of the program. -/
theorem finishes_not_asked (e : IpLayerTop.IpNativeRoutedEv) (finishes : e.finishes = true) : ipAsked e = false := by
  unfold ipAsked
  split <;> first | rfl | (simp [IpLayerTop.IpNativeRoutedEv.finishes] at finishes)

section rules

variable {E B U W D : Type} (rules : Machines.Rfc E B U W D) (asked : E → Bool) (l : List E)

/-- The rules with the asked events counted as calls read the times of a log as the rules do. -/
theorem withAsked_latest : (withAsked rules asked).latest l = rules.latest l := by
  induction l with
  | nil => rfl
  | cons e l ih => exact congrArg (max ((rules.time e).getD 0)) ih

/-- A log can still be finished under the rules with the asked events counted as calls exactly when
it can by own events of the rules that are not asked. -/
theorem withAsked_recoverable (t : Nat) :
    (withAsked rules asked).Recoverable l t ↔
      ∃ ext, (∀ e ∈ ext, rules.Own e ∧ asked e = false) ∧ rules.From t ext ∧ rules.Finished (l ++ ext) := by
  constructor
  · rintro ⟨ext, own, from_, done⟩
    refine ⟨ext, fun e inside => ?_, from_, done⟩
    obtain ⟨below, above⟩ := own e inside
    change (if asked e then [none] else (rules.above e).map some) = [] at above
    cases is : asked e
    · rw [is] at above
      exact ⟨⟨below, List.map_eq_nil_iff.mp above⟩, rfl⟩
    · rw [is] at above
      cases above
  · rintro ⟨ext, own, from_, done⟩
    refine ⟨ext, fun e inside => ⟨(own e inside).1.1, ?_⟩, from_, done⟩
    change (if asked e then [none] else (rules.above e).map some) = []
    rw [(own e inside).2, (own e inside).1.2]
    rfl

variable {rules asked l}

/-- A wake before each deadline of what was not asked is before each deadline of the rules with the
asked events counted as calls. -/
theorem wakeBefore_withAsked {w : U64}
    (before : ∀ t, (∃ ext, (∀ e ∈ ext, rules.Own e ∧ asked e = false) ∧ rules.From (rules.latest l) ext ∧
        rules.Finished (l ++ ext)) →
      ¬ (∃ ext, (∀ e ∈ ext, rules.Own e ∧ asked e = false) ∧ rules.From t ext ∧ rules.Finished (l ++ ext)) →
      w.val ≠ U64.max ∧ w.val < t) :
    WakeBefore (withAsked rules asked) l w := by
  intro can t cannot
  rw [withAsked_latest] at can
  exact before t ((withAsked_recoverable rules asked l _).mp can)
    fun still => cannot ((withAsked_recoverable rules asked l t).mpr still)

end rules

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {s : Settings} {r : Records}

/-- IP's wake, before every deadline of its log under its duties. -/
theorem ip_duties_wake_before (reached : PublicReached p before m) :
    ∃ w, (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.wake before.ifaceState.stack.ip = ok w ∧
      WakeBefore (withAsked (IpLayerTop.ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) ipAsked)
        m.ipLog w := by
  rcases reached.lower.lower with staged | aligned
  · obtain ⟨w, run, early⟩ := ipNativeUnifiedRel_wake_before_duties ipAsked finishes_not_asked staged.ip
    exact ⟨w, run, wakeBefore_withAsked early⟩
  · obtain ⟨w, run, early⟩ := ipNativeUnifiedRel_wake_before_duties ipAsked finishes_not_asked aligned.ip
    exact ⟨w, run, wakeBefore_withAsked early⟩

/-- A deadline of the text's IP duties is one of the model's log under the same duties. -/
theorem ip_duty_of_model (logs : r.ipLog = m.ipLog) (settings : s.ip = m.base.ipCfg) {t : Nat}
    (deadline : Deadline (ipDuties s) r.ipLog t) :
    Deadline (withAsked (IpLayerTop.ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) ipAsked) m.ipLog t := by
  rw [logs] at deadline
  change Deadline (withAsked (IpLayerTop.ipNativeRoutedRfc s.ip [] [] [] publicInitialSix) ipAsked) m.ipLog t
    at deadline
  rw [settings] at deadline
  exact deadline

/-- The duties arm of `WakesFor.ip` for `poll_at`. -/
theorem wakeAt_ip_duties (reached : PublicReached p before m) (logs : r.ipLog = m.ipLog)
    (table : TcpTableReady p.tcp before.sockets.tcp) (settings : s.ip = m.base.ipCfg)
    {asked : time.Instant} {due : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.tcp p.udp before.ifaceState asked before.sockets = ok (due, next))
    {step : Step} (shown : StepOf (PublicCall.pollAt (p := p) (before := before) asked due next ran) step) :
    ∀ t, Deadline (ipDuties s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t := by
  obtain ⟨w, ipRun, early⟩ := ip_duties_wake_before reached
  obtain ⟨link, linkRun, -⟩ := reached.link_wake_before
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due', _, atRun, -, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans atRun)
  intro t deadline
  have duty := ip_duty_of_model logs settings deadline
  rw [shown.clock_after, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead]
  exact before_under read (selected_le_lower selected linkRun ipRun).2 (early duty.1 t duty.2)

/-- The duties arm of `WakesFor.ip` for `poll_delay`. -/
theorem wakeIn_ip_duties (reached : PublicReached p before m) (logs : r.ipLog = m.ipLog)
    (table : TcpTableReady p.tcp before.sockets.tcp) (settings : s.ip = m.base.ipCfg)
    {asked : time.Instant} {wait : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.tcp p.udp before.ifaceState asked before.sockets = ok (wait, next))
    {step : Step} (shown : StepOf (PublicCall.pollDelay (p := p) (before := before) asked wait next ran) step) :
    ∀ t, Deadline (ipDuties s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) t := by
  obtain ⟨w, ipRun, early⟩ := ip_duties_wake_before reached
  obtain ⟨link, linkRun, -⟩ := reached.link_wake_before
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due, wait', -, delayRun, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans delayRun)
  intro t deadline
  have duty := ip_duty_of_model logs settings deadline
  rw [shown.clock_after, countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead,
    delay_from read]
  exact before_under read (selected_le_lower selected linkRun ipRun).2 (early duty.1 t duty.2)

end StackAcceptJoin
