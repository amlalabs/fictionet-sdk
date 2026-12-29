import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.IpRulesOfCode
import StackProofs.Top.Glue.PollWakeInTime
import StackProofs.Top.Accept.StandsAt

/-! # What `poll_at` and `poll_delay` answer, against the deadlines (for `WakesFor` of the whole-stack statement)

For one `poll_at` or `poll_delay` from a reached state, with the step it shows: the answer, as
`PollSays` reads it (`countsFrom step.now asked`, and the answer in microseconds), is `Before`
every `Deadline` of Link's, IP's and TCP's logs of the model, and it is the time counted from
while UDP holds a datagram that is not deferred.

NOT the clause `WakesFor`. Of its six fields this file reaches `.tcp` and the first arm of `.ip`,
at the text's records, in two private joins that wait (`MadeAsAsked_wakesFor_tcp`,
`MadeAsAsked_wakesFor_ip_rules`): each takes as hypothesis what the start owes of `MadeAsAsked`, that
the text's settings are the model's. Neither is a proved clause. NOT PROVED here: `.link` (the model's Link log has other events and another form than
the text's `linkRules`), the duties (`linkDuties`, `ipDuties`), `.late`, `.now` beyond UDP's
datagram that is not deferred, and `.later`.

The premise `TcpTableReady` is the one `PublicReached.wake_in_time` has. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {last wake : U64} {asked : time.Instant} {due : Option time.Instant} {delay : Option time.Duration}

/-- The answer of `poll_at` read from a wake that comes before every deadline is before each. -/
theorem before_of_wake (read : PublicWakeAnswer last asked wake due delay) {E B U W D : Type}
    {rules : Rfc E B U W D} {log : List E} (before : WakeBefore rules log wake) (t : Nat)
    (deadline : Deadline rules log t) :
    Before (readMicros last asked) (due.map (·.micros.val)) t := by
  obtain ⟨some_, less⟩ := before deadline.1 t deadline.2
  have small : instantMicros wake ≤ (wake.val : Int) * 1000 := min_le_left _ _
  cases read with
  | never isMax => exact absurd (by rw [isMax]; simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl) some_
  | @dueNow at_ _ _ _ same _ => exact ⟨at_.micros.val, rfl, by split <;> omega⟩
  | @future at_ _ _ later same _ => exact ⟨at_.micros.val, rfl, by split <;> omega⟩

/-- The answer of `poll_delay`, added to the time counted from, is the answer of `poll_at`. -/
theorem delay_from (read : PublicWakeAnswer last asked wake due delay) :
    (delay.map fun d => readMicros last asked + (d.micros.val : Int)) = due.map (·.micros.val) := by
  cases read with
  | never _ => rfl
  | @dueNow at_ wait _ _ same zero =>
    have none : wait.micros.val = 0 := by rw [zero]; rfl
    show some (readMicros last asked + (wait.micros.val : Int)) = some at_.micros.val
    exact congrArg some (by omega)
  | @future at_ wait _ _ same length =>
    show some (readMicros last asked + (wait.micros.val : Int)) = some at_.micros.val
    exact congrArg some (by omega)

/-- The answer read from a wake of 0 is the time counted from. -/
theorem at_once (read : PublicWakeAnswer last asked wake due delay) (zero : wake.val = 0) :
    due.map (·.micros.val) = some (readMicros last asked) := by
  cases read with
  | never isMax =>
    have : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
    rw [isMax, this] at zero
    simp [U64.max, U64.numBits] at zero
  | @dueNow at_ _ _ _ same _ => exact congrArg some same
  | @future at_ _ _ later _ _ =>
    have small : instantMicros wake ≤ (wake.val : Int) * 1000 := min_le_left _ _
    have nonneg : 0 ≤ readMicros last asked := by
      unfold readMicros instantMicros
      rw [max_instant_micros_val]
      split <;> omega
    omega

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}

/-- What the answer in microseconds `due`, counted from `from_`, is in time for: every deadline of
the three logs of the model, and UDP's datagram that is not deferred. -/
structure InTimeForModel (p : PublicProfile) (before : p.State) (m : PublicModel p) (from_ : Int)
    (due : Option Int) : Prop where
  link : ∀ t, Deadline m.base.link.r₁ m.linkLog t → Before from_ due t
  ip : ∀ t, Deadline (IpLayerTop.ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) m.ipLog t →
    Before from_ due t
  tcp : ∀ t, Deadline (TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey
    m.base.cookieKey) m.tcpLog t → Before from_ due t
  udp : ∀ i sock, UdpLayerSim.BusyRow p.udp.fictionet_layer_udpmemoryMemoryInst before.sockets.udp.udp.rows
      m.udpRows i sock →
    sock.waiting.val < sock.tx.len.val → due = some from_

/-- Both answers at a reached state, read at the model. -/
theorem wake_reads (reached : PublicReached p before m) (table : TcpTableReady p.tcp before.sockets.tcp)
    (asked : time.Instant) :
    ∃ due delay, iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets =
        ok (due, before.ifaceState) ∧
      iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets =
        ok (delay, before.ifaceState) ∧
      InTimeForModel p before m (countsFrom before.ifaceState.now.micros.val asked.micros.val)
        (due.map (·.micros.val)) ∧
      (delay.map fun d => countsFrom before.ifaceState.now.micros.val asked.micros.val + (d.micros.val : Int)) =
        due.map (·.micros.val) := by
  obtain ⟨wake, -, reads, inTime⟩ := reached.wake_in_time table
  obtain ⟨due, delay, atRun, delayRun, read⟩ := (reads asked).reads
  rw [countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead]
  exact ⟨due, delay, atRun, delayRun,
    ⟨before_of_wake read inTime.link, before_of_wake read inTime.ip, before_of_wake read inTime.tcp,
      fun i sock busy free => at_once read (inTime.udp i sock busy free)⟩, delay_from read⟩

/-- **`poll_at`**, as `PollSays` reads its step. -/
theorem wakeAt_in_time (reached : PublicReached p before m) (table : TcpTableReady p.tcp before.sockets.tcp)
    {asked : time.Instant} {due : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok (due, next))
    {step : Step} (shown : StepOf (PublicCall.pollAt (p := p) (before := before) asked due next ran) step) :
    InTimeForModel p before m (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) := by
  obtain ⟨due', _, atRun, -, inTime, -⟩ := wake_reads reached table asked
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans atRun)
  rw [shown.clock_after]
  exact inTime

/-- **`poll_delay`**, as `PollSays` reads its step. -/
theorem wakeIn_in_time (reached : PublicReached p before m) (table : TcpTableReady p.tcp before.sockets.tcp)
    {asked : time.Instant} {wait : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok (wait, next))
    {step : Step} (shown : StepOf (PublicCall.pollDelay (p := p) (before := before) asked wait next ran) step) :
    InTimeForModel p before m (countsFrom step.now asked.micros.val)
      (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) := by
  obtain ⟨_, wait', -, delayRun, inTime, same⟩ := wake_reads reached table asked
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans delayRun)
  rw [shown.clock_after]
  rw [same]
  exact inTime

/-! ## At the text's records

`RecordsOf n m r` gives TCP's and IP's logs of the text as the model's. The rules are the text's
when the settings are the model's; these two premises are about the settings alone. -/

/-- The arm `WakesFor.tcp`, from the start's fact that TCP's rules at the settings are the form TCP is
proved against (`rules`). A join that waits. -/
private theorem MadeAsAsked_wakesFor_tcp {o : Offsets} {s : Settings} {r : Records} {from_ : Int} {due : Option Int}
    (records : RecordsOf n m r)
    (rules : tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey
      m.base.cookieKey)
    (inTime : InTimeForModel p before m from_ due) :
    ∀ t, Deadline (tcpRules o s) r.tcpLog t → Before from_ due t := by
  rw [rules, records.tcpLog]
  exact inTime.tcp

/-- The first arm of `WakesFor.ip` (IP's rules, not its duties), from the start's fact that IP's
settings are the model's (`settings`). A join that waits. -/
private theorem MadeAsAsked_wakesFor_ip_rules {s : Settings} {r : Records} {from_ : Int} {due : Option Int}
    (records : RecordsOf n m r) (settings : s.ip = m.base.ipCfg)
    (inTime : InTimeForModel p before m from_ due) :
    ∀ t, Deadline (ipRules s) r.ipLog t → Before from_ due t := by
  rw [records.ipLog, ipRules_code, settings]
  exact inTime.ip

/-- **`poll_at` from a state that stands**: its answer is in time for the model whose logs are the
records. -/
theorem wakeAt_stands {o : Offsets} {s : Settings} {g : Program} {r : Records}
    (stands : StandsAt o s n before g r) {asked : time.Instant} {due : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok (due, next))
    {step : Step} (shown : StepOf (PublicCall.pollAt (p := p) (before := before) asked due next ran) step) :
    ∃ m, RecordsOf n m r ∧
      InTimeForModel p before m (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) := by
  obtain ⟨m, reached, records, -, table⟩ := stands
  exact ⟨m, records, wakeAt_in_time reached table ran shown⟩

/-- **`poll_delay` from a state that stands.** -/
theorem wakeIn_stands {o : Offsets} {s : Settings} {g : Program} {r : Records}
    (stands : StandsAt o s n before g r) {asked : time.Instant} {wait : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok (wait, next))
    {step : Step} (shown : StepOf (PublicCall.pollDelay (p := p) (before := before) asked wait next ran) step) :
    ∃ m, RecordsOf n m r ∧
      InTimeForModel p before m (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) := by
  obtain ⟨m, reached, records, -, table⟩ := stands
  exact ⟨m, records, wakeIn_in_time reached table ran shown⟩

end StackAcceptJoin
