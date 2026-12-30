import StackProofs.Top.Accept.WakesForDeadlines

/-! # A stack at rest, and the two ways to it

`AtRest state t`: the wake the stack selects is never or past the millisecond `t`, and its clock is not
past `t`. A stack whose wake is never rests at every time from its clock on. It is what
two clauses of the whole-stack statement start from:

* `WakesFor.now`: `poll_at` and `poll_delay` answer the time they count from, or the stack is at rest at
  that time (`wakeAt_now_or_rest`, `wakeIn_now_or_rest`);
* `PollDoes.left` and `PollDoes.late` in a poll in which the device refused no frame: the stack is then at
  rest at the time of the poll, by `ProgramOf.settled` after it (`atRest_of_settled`).

NOT PROVED here: that nothing is left of a stack at rest. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- A time of the interface is one of the stack, and it is not never. -/
theorem time_of_ms (clock : Int) : ∃ t : U64, t.val = msOf clock ∧ t.val < U64.max := by
  have small : msOf clock < U64.max := by unfold msOf; scalar_tac
  exact ⟨U64.ofNatCore (msOf clock) (by scalar_tac), by simpa using small⟩

/-- The wake the stack selects is never or past `t` milliseconds, and the stack's clock is not past `t`. -/
structure AtRest (state : p.State) (t : Nat) : Prop where
  clock : state.ifaceState.stack.last_now.val ≤ t
  past : ∀ wake, PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake →
    wake.val = U64.max ∨ t < wake.val

/-- At rest, the wake of each layer is never or past `t`. -/
theorem AtRest.layers {state : p.State} {t : Nat} (rest : AtRest state t) {wake : U64}
    (selected : PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake) :
    ∃ lower tcp udp, Stack.lower_wake p.link.mem p.ip.mem state.ifaceState.stack = ok lower ∧ (lower.val = U64.max ∨ t < lower.val) ∧
      tcpHostWake p.tcp state.sockets = ok tcp ∧ (tcp.val = U64.max ∨ t < tcp.val) ∧
      udpLayerWake p.udp state.sockets = ok udp ∧ (udp.val = U64.max ∨ t < udp.val) := by
  have past := rest.past wake selected
  obtain ⟨lower, tcp, udp, _, lowerRun, tcpRun, udpRun, -, -, value⟩ := selected.layers
  have lowerTop : lower.val ≤ U64.max := by scalar_tac
  have tcpTop : tcp.val ≤ U64.max := by scalar_tac
  have udpTop : udp.val ≤ U64.max := by scalar_tac
  exact ⟨lower, tcp, udp, lowerRun, by omega, tcpRun, by omega, udpRun, by omega⟩

/-- The deadline that `lower_wake`, TCP and UDP give is one. -/
theorem wake_selected_one {state : p.State} {wake wake' : U64}
    (selected : PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake)
    (selected' : PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake') : wake.val = wake'.val := by
  obtain ⟨lower, tcp, udp, _, lowerRun, tcpRun, udpRun, -, -, value⟩ := selected.layers
  obtain ⟨lower', tcp', udp', _, lowerRun', tcpRun', udpRun', -, -, value'⟩ := selected'.layers
  rw [value, value', Library.ok_inj (lowerRun.symm.trans lowerRun'), Library.ok_inj (tcpRun.symm.trans tcpRun'),
    Library.ok_inj (udpRun.symm.trans udpRun')]

/-! ## From the answer of `poll_at` -/

/-- An answer is the time it is counted from, or its wake is past the millisecond of that time. -/
theorem now_or_past {last wake : U64} {asked : time.Instant} {due : Option time.Instant} {delay : Option time.Duration}
    (read : PublicWakeAnswer last asked wake due delay) (most : last ≤ facade.MAX_INSTANT_MS) :
    due.map (·.micros.val) = some (readMicros last asked) ∨
      (last.val ≤ msOf (readMicros last asked) ∧ msOf (readMicros last asked) < wake.val) := by
  have maxVal : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have lastLe : last.val ≤ 9223372036854775 := by
    have : last.val ≤ facade.MAX_INSTANT_MS.val := most
    rwa [max_instant_ms_val] at this
  have big : 9223372036854775 < U64.max - 1 := by simp [U64.max, U64.numBits]
  have clock : last.val ≤ msOf (readMicros last asked) := by
    unfold msOf readMicros instantMicros
    rw [max_instant_micros_val]
    split <;> omega
  have nonneg : 0 ≤ readMicros last asked := by
    unfold readMicros instantMicros
    rw [max_instant_micros_val]
    split <;> omega
  cases read with
  | never isMax =>
    refine .inr ⟨clock, ?_⟩
    rw [isMax, maxVal]
    unfold msOf
    omega
  | dueNow _ _ same _ => exact .inl (congrArg some same)
  | future _ later _ _ =>
    refine .inr ⟨clock, ?_⟩
    have small : instantMicros wake ≤ (wake.val : Int) * 1000 := min_le_left _ _
    unfold msOf
    omega

variable {before : p.State} {m : PublicModel p}

/-- `poll_at` answers the time it counts from, or the stack is at rest at that time. -/
theorem wakeAt_now_or_rest (reached : PublicReached p before m) (table : TcpTableReady p.tcp before.sockets.tcp)
    {asked : time.Instant} {due : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok (due, next))
    {step : Step} (shown : StepOf (PublicCall.pollAt (p := p) (before := before) asked due next ran) step) :
    due.map (·.micros.val) = some (countsFrom step.now asked.micros.val) ∨
      AtRest before (msOf (countsFrom step.now asked.micros.val)) := by
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due', _, atRun, -, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans atRun)
  rw [shown.clock_after, StackAcceptJoin.countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead]
  exact (now_or_past read reached.lower.maxTime).imp_right fun past =>
    ⟨past.1, fun other also => .inr (wake_selected_one also selected ▸ past.2)⟩

/-- `poll_delay` answers no wait, or the stack is at rest at the time it counts from. -/
theorem wakeIn_now_or_rest (reached : PublicReached p before m) (table : TcpTableReady p.tcp before.sockets.tcp)
    {asked : time.Instant} {wait : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState asked before.sockets = ok (wait, next))
    {step : Step} (shown : StepOf (PublicCall.pollDelay (p := p) (before := before) asked wait next ran) step) :
    (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) =
        some (countsFrom step.now asked.micros.val) ∨
      AtRest before (msOf (countsFrom step.now asked.micros.val)) := by
  obtain ⟨wake, selected, reads, -⟩ := reached.wake_in_time table
  obtain ⟨due, wait', -, delayRun, read⟩ := (reads asked).reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans delayRun)
  rw [shown.clock_after, StackAcceptJoin.countsFrom_eq_readMicros asked reached.lower.maxTime reached.lower.timeRead,
    StackAcceptJoin.delay_from read]
  exact (now_or_past read reached.lower.maxTime).imp_right fun past =>
    ⟨past.1, fun other also => .inr (wake_selected_one also selected ▸ past.2)⟩

/-! ## From a poll in which the device refused nothing -/

/-- After a poll that sends, in which the device refused no frame and less went inside the host than one poll has to send there, the
stack is at rest at the time of the poll, when the state after it holds what the program knows. -/
theorem atRest_of_settled {o : Offsets} {s : Settings} {after : p.State} {g : Program} {r more : Records}
    {step : Step} {tcpNow : Nat} (program : ProgramOf o s after (g.after o s step r more tcpNow) r)
    (reached : PublicReached p after m) (sent : sends step.call = true) (took : step.refused = [])
    (room : ¬ InsideFull more) : AtRest after (msOf step.now) := by
  have last : (g.after o s step r more tcpNow).settledAt = some step.now := by
    cases call : step.call <;> simp_all [Program.after, sends]
  obtain ⟨at_, past⟩ := program.settled step.now last
  have clock := StackAcceptJoin.last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead
  rw [at_, ← clock]
  exact ⟨Nat.le_refl _, fun wake selected => .inr (past wake selected)⟩

end StackAccept
