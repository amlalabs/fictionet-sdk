import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceIpEgress

/-! # One native run has one list of steps: the parts of a poll

Every constructor carries the literal native equation that decides for it, so two lists of the
same run are the same list. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

theorem EgressState.toTuple_inj {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {s t : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr} (same : s.toTuple = t.toTuple) : s = t := by
  cases s; cases t
  simpa only [EgressState.toTuple, Prod.mk.injEq, EgressState.mk.injEq] using same

theorem StepsWhen.one {R MB : Usize} {T : Type} {asked : Prop} {made : List (IpStepMade R MB T) → Prop}
    {a b : List (IpStepMade R MB T)} (x : StepsWhen asked made a) (y : StepsWhen asked made b)
    (whole : ∀ {a b}, made a → made b → a = b) : a = b := by
  by_cases h : asked
  · exact whole (x.1 h) (y.1 h)
  · rw [x.2 h, y.2 h]

theorem DrainCalls.one {R MB : Usize} {U : Type} {up : Upper U} {now : U64} {link : lm.State}
    {ip : StackEffect.StackIp R MB} {u : U} {a b : List (IpCallAt R MB)} (x : DrainCalls up now link ip u a)
    (y : DrainCalls up now link ip u b) : a = b := by
  induction x generalizing b with
  | stop pull =>
    cases y with
    | stop => rfl
    | taken pull' | notice pull' => cases (Library.ok_pair_inj (pull.symm.trans pull')).1
  | taken pull heard _ ih =>
    cases y with
    | stop pull' | notice pull' => cases (Library.ok_pair_inj (pull.symm.trans pull')).1
    | taken pull' heard' then_ =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (pull.symm.trans pull')
      obtain rfl := Library.ok_inj (heard.symm.trans heard')
      exact ih then_
  | notice pull arrive read hears heard _ ih =>
    cases y with
    | stop pull' | taken pull' => cases (Library.ok_pair_inj (pull.symm.trans pull')).1
    | notice pull' arrive' read' hears' heard' then_ =>
      obtain ⟨same, rfl⟩ := Library.ok_pair_inj (pull.symm.trans pull')
      cases same
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (arrive.symm.trans arrive')
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (read.symm.trans read')
      obtain rfl := Library.ok_inj (hears.symm.trans hears')
      obtain rfl := Library.ok_inj (heard.symm.trans heard')
      rw [ih then_]

theorem PullCalls.one {R MB : Usize} {U : Type} {up : Upper U} {s : stackOn! lm R MB} {u : U}
    {a b : List (IpCallAt R MB)} (x : PullCalls up s u a) (y : PullCalls up s u b) : a = b := by
  unfold PullCalls at x y
  by_cases due : ((s.link.owed_up_len > 0#usize) || (s.last_now >= s.link_due)) = true
  · rw [ite_eq_left due] at x y; exact x.one y
  · rw [ite_eq_right due] at x y; rw [x, y]

variable {p : PublicProfile}

theorem RoutesSteps.one {timed cfg : p.Iface} {a b : List (IpStepMade p.R p.MB p.TransportTurn)} (x : RoutesSteps p timed cfg a)
    (y : RoutesSteps p timed cfg b) : a = b := by
  unfold RoutesSteps at x y
  by_cases owed : timed.changed = true
  · rw [ite_eq_left owed] at x y
    obtain ⟨_, ran, rfl⟩ := x
    obtain ⟨_, ran', rfl⟩ := y
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (ran.symm.trans ran')
    rfl
  · rw [ite_eq_right owed] at x y; rw [x, y]

theorem PullSteps.one {s : stackOn! p.link p.R p.MB} {set : p.Sockets} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : PullSteps p s set a) (y : PullSteps p s set b) : a = b := by
  obtain ⟨_, x, rfl⟩ := x
  obtain ⟨_, y, rfl⟩ := y
  rw [x.one y]

theorem FrameSteps.one {isIp acquiring : Bool} {now : time.Instant} {s : p.State} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : FrameSteps p isIp acquiring now s a) (y : FrameSteps p isIp acquiring now s b) : a = b := by
  induction x generalizing b with
  | stop none_ =>
    cases y with
    | stop => rfl
    | frame taken => cases (Library.ok_pair_inj (none_.symm.trans taken)).1
  | frame taken made delivered release _ ih =>
    cases y with
    | stop none_ => cases (Library.ok_pair_inj (none_.symm.trans taken)).1
    | frame taken' made' delivered' release' then_ =>
      obtain ⟨same, rfl⟩ := Library.ok_pair_inj (taken.symm.trans taken')
      cases same
      obtain rfl := Library.ok_inj (made.symm.trans made')
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (delivered.symm.trans delivered')
      obtain rfl := Library.ok_inj (release.symm.trans release')
      rw [ih then_]

theorem LowerSteps.one {now : time.Instant} {s : p.State} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : LowerSteps p now s a) (y : LowerSteps p now s b) : a = b := by
  induction x generalizing b with
  | last ran ends made =>
    cases y with
    | last ran' _ made' =>
      cases Library.ok_inj (ran.symm.trans ran')
      rw [Library.ok_inj (made.symm.trans made')]
    | sent ran' => exact (ends (Library.ok_pair_inj (ran.symm.trans ran')).1).elim
  | sent ran made _ ih =>
    cases y with
    | last ran' ends => exact (ends (Library.ok_pair_inj (ran'.symm.trans ran)).1).elim
    | sent ran' made' then_ =>
      obtain ⟨_, same⟩ := Library.ok_pair_inj (ran.symm.trans ran')
      cases same
      rw [Library.ok_inj (made.symm.trans made'), ih then_]

variable {isIp : Bool}

/-- A step of TCP that ends its part of the turn is none that goes on. -/
private theorem tcp_turn_ends {now : time.Instant} {may : Bool} {s after after' : p.State} {went : iface.Went} {wake : U64}
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple))
    (ran' : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (.Sent, after'.toTuple))
    (ends : went ≠ .Sent ∨ may = true ∨ ∃ wake, fictionet_layer_tcp.Tcp.single_row_idle_wake
      p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host = ok wake ∧ wake ≠ 0#u64 ∧
        wake > after.sockets.tcp.now)
    (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake p.tcp.fictionet_layer_tcpmemoryMemoryInst
      after'.sockets.tcp.host = ok wake)
    (due : wake = 0#u64 ∨ ¬ wake > after'.sockets.tcp.now) (alone : may = false) : False := by
  obtain ⟨rfl, same⟩ := Library.ok_pair_inj (ran.symm.trans ran')
  obtain rfl := EgressState.toTuple_inj same
  rcases ends with ends | ends | ⟨_, idle', some_, later⟩
  · exact ends rfl
  · rw [alone] at ends; cases ends
  · obtain rfl := Library.ok_inj (idle.symm.trans idle')
    exact due.elim some_ (· later)

theorem TcpTurnSteps.one {now : time.Instant} {may : Bool} {s : p.State} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : TcpTurnSteps p isIp now may s a) (y : TcpTurnSteps p isIp now may s b) : a = b := by
  induction x generalizing b with
  | last ran made ends =>
    cases y with
    | last ran' made' =>
      obtain rfl := EgressState.toTuple_inj (Library.ok_pair_inj (ran.symm.trans ran')).2
      rw [Library.ok_inj (made.symm.trans made')]
    | sent ran' _ idle due alone => exact (tcp_turn_ends ran ran' ends idle due alone).elim
  | sent ran made idle due alone _ ih =>
    cases y with
    | last ran' _ ends => exact (tcp_turn_ends ran' ran ends idle due alone).elim
    | sent ran' made' idle' _ _ then_ =>
      obtain rfl := EgressState.toTuple_inj (Library.ok_pair_inj (ran.symm.trans ran')).2
      obtain rfl := Library.ok_inj (idle.symm.trans idle')
      rw [Library.ok_inj (made.symm.trans made'), ih then_]

theorem UdpTurnSteps.one {now : time.Instant} {due : Bool} {s : p.State} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : UdpTurnSteps p isIp now due s a) (y : UdpTurnSteps p isIp now due s b) : a = b := by
  induction x generalizing b with
  | last ran made ends =>
    cases y with
    | last ran' made' =>
      obtain rfl := EgressState.toTuple_inj (Library.ok_pair_inj (ran.symm.trans ran')).2
      rw [Library.ok_inj (made.symm.trans made')]
    | sent ran' _ alone =>
      exact (ends.elim (· (Library.ok_pair_inj (ran.symm.trans ran')).1) (by rw [alone]; exact nofun)).elim
  | sent ran made alone _ ih =>
    cases y with
    | last ran' _ ends =>
      exact (ends.elim (· (Library.ok_pair_inj (ran'.symm.trans ran)).1) (by rw [alone]; exact nofun)).elim
    | sent ran' made' _ then_ =>
      obtain rfl := EgressState.toTuple_inj (Library.ok_pair_inj (ran.symm.trans ran')).2
      rw [Library.ok_inj (made.symm.trans made'), ih then_]

/-- A result that names the parts of a state names the state. -/
private theorem state_inj {s t : p.State} {w w' : iface.Went} {m m' : Bool}
    (same : (w, s.ifaceState, s.dev, s.sockets, m) = (w', t.ifaceState, t.dev, t.sockets, m')) : w = w' ∧ s = t := by
  cases s; cases t; simp_all

theorem TurnSteps.one {now : time.Instant} {due may changed : Bool} {s : p.State} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : TurnSteps p isIp now due may changed s a) (y : TurnSteps p isIp now due may changed s b) : a = b := by
  cases x with
  | tcpFirst order ran tcp udp =>
    cases y with
    | tcpFirst _ ran' tcp' udp' =>
      obtain ⟨rfl, rfl⟩ := state_inj (Library.ok_inj (ran.symm.trans ran'))
      rw [tcp.one tcp' fun x y => x.one y, udp.one udp' fun x y => x.one y]
    | udpFirst order' => cases Library.ok_inj (order.symm.trans order')
  | udpFirst order ran udp tcp =>
    cases y with
    | tcpFirst order' => cases Library.ok_inj (order.symm.trans order')
    | udpFirst _ ran' udp' tcp' =>
      obtain ⟨rfl, rfl⟩ := state_inj (Library.ok_inj (ran.symm.trans ran'))
      rw [udp.one udp' fun x y => x.one y, tcp.one tcp' fun x y => x.one y]

variable {udpEmpty tcpIdle : Bool} {now : time.Instant}

theorem RoundDue.one {s : p.State} {due waits due' waits' : Bool} (x : RoundDue p udpEmpty tcpIdle s due waits)
    (y : RoundDue p udpEmpty tcpIdle s due' waits') : due = due' ∧ waits = waits' :=
  ⟨Library.ok_inj (x.1.symm.trans y.1), Library.ok_inj (x.2.symm.trans y.2)⟩

theorem RoundSteps.one {s : p.State} {before : Bool} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : RoundSteps p isIp udpEmpty tcpIdle now s before a) (y : RoundSteps p isIp udpEmpty tcpIdle now s before b) :
    a = b := by
  cases x with
  | idle due =>
    cases y with
    | idle => rfl
    | turn asks active => obtain ⟨rfl, rfl⟩ := due.one asks; cases active
  | turn asks active ran made waited =>
    cases y with
    | idle due => obtain ⟨rfl, rfl⟩ := due.one asks; cases active
    | turn asks' _ ran' made' waited' =>
      obtain ⟨rfl, rfl⟩ := asks.one asks'
      obtain ⟨rfl, rfl⟩ := state_inj (Library.ok_inj (ran.symm.trans ran'))
      rw [made.one made', waited.one waited' fun x y => x.one y]

theorem RoundsSteps.one {s : p.State} {before : Bool} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : RoundsSteps p isIp udpEmpty tcpIdle now s before a) (y : RoundsSteps p isIp udpEmpty tcpIdle now s before b) :
    a = b := by
  induction x generalizing b with
  | stop done made =>
    cases y with
    | stop _ made' => exact made.one made'
    | next advanced => cases Library.ok_inj (done.symm.trans advanced)
  | next advanced made _ ih =>
    cases y with
    | stop done => cases Library.ok_inj (done.symm.trans advanced)
    | next advanced' made' then_ =>
      cases Library.ok_inj (advanced.symm.trans advanced')
      rw [made.one made', ih then_]

/-- A lower drain has one end. -/
theorem drained_one {s : p.State} {before c c' ch ch' : Bool} {stack stack' : stackOn! p.link p.R p.MB} {dev dev' : p.D}
    (x : LowerDrain p.driver now s.ifaceState.stack s.dev before stack dev c ch)
    (y : LowerDrain p.driver now s.ifaceState.stack s.dev before stack' dev' c' ch') :
    c = c' ∧ stack = stack' ∧ dev = dev' ∧ ch = ch' := by
  have same := Library.ok_inj ((lower_drain_of_run x).symm.trans (lower_drain_of_run y))
  simp only [Prod.mk.injEq] at same
  exact ⟨same.1, congrArg (·.stack) same.2.1, same.2.2.1, same.2.2.2⟩

theorem UntilBlockedSteps.one {s : p.State} {before : Bool} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : UntilBlockedSteps p isIp udpEmpty tcpIdle now s before a)
    (y : UntilBlockedSteps p isIp udpEmpty tcpIdle now s before b) : a = b := by
  cases x with
  | full drained made ended =>
    cases y with
    | full drained' made' ended' =>
      obtain ⟨_, rfl, rfl, rfl⟩ := drained_one drained drained'
      cases Library.ok_inj (ended.symm.trans ended')
      rw [made.one made']
    | ready drained' => cases (drained_one drained drained').1
  | ready drained made then_ =>
    cases y with
    | full drained' => cases (drained_one drained drained').1
    | ready drained' made' then_' =>
      obtain ⟨_, rfl, rfl, rfl⟩ := drained_one drained drained'
      rw [made.one made', then_.one then_']

/-- The rounds have one end. -/
private theorem until_run_one {S : Type} {step : S → Bool → Result (EgressAdvance S)} {s out out' : S}
    {before changed changed' : Bool} {ended ended' : EgressEnd} (x : UntilRun step s before out changed ended)
    (y : UntilRun step s before out' changed' ended') : out = out' ∧ changed = changed' ∧ ended = ended' := by
  induction x with
  | stop done =>
    cases y with
    | stop done' => cases Library.ok_inj (done.symm.trans done'); exact ⟨rfl, rfl, rfl⟩
    | next advanced => cases Library.ok_inj (done.symm.trans advanced)
  | next advanced _ ih =>
    cases y with
    | stop done => cases Library.ok_inj (done.symm.trans advanced)
    | next advanced' rest => cases Library.ok_inj (advanced.symm.trans advanced'); exact ih rest

/-- The phase has one end. -/
theorem until_blocked_one {s out out' : p.State} {before changed changed' : Bool} {ended ended' : EgressEnd}
    (x : UntilBlockedRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle s before out changed ended)
    (y : UntilBlockedRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle s before out' changed' ended') :
    out = out' ∧ changed = changed' ∧ ended = ended' := by
  cases x with
  | full drained ran =>
    cases y with
    | full drained' ran' =>
      obtain ⟨_, rfl, rfl, rfl⟩ := drained_one drained drained'
      cases Library.ok_inj (ran.symm.trans ran'); exact ⟨rfl, rfl, rfl⟩
    | ready drained' => cases (drained_one drained drained').1
  | ready drained turns =>
    cases y with
    | full drained' => cases (drained_one drained drained').1
    | ready drained' turns' =>
      obtain ⟨_, rfl, rfl, rfl⟩ := drained_one drained drained'
      exact until_run_one turns turns'

theorem PhaseRun.one {s out out' : p.State} {before changed changed' resume resume' : Bool}
    (x : PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle s before out changed resume)
    (y : PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle s before out' changed' resume') :
    out = out' ∧ resume = resume' ∧ changed = changed' := by
  obtain ⟨same, state⟩ := Library.ok_pair_inj ((egress_phase_of_run x).symm.trans (egress_phase_of_run y))
  exact ⟨EgressState.toTuple_inj state, (Prod.mk.inj same).2, (Prod.mk.inj same).1⟩

/-- The loop leaves TCP out or not. -/
theorem EgressQueueChoice.one {s : p.State} {idle idle' : Bool} (x : EgressQueueChoice p.tcp s udpEmpty idle)
    (y : EgressQueueChoice p.tcp s udpEmpty idle') : idle = idle' := by
  unfold EgressQueueChoice at x y
  by_cases empty : udpEmpty = true
  · rw [ite_eq_left empty] at x y; rw [x, y]
  · rw [ite_eq_right empty] at x y
    obtain ⟨_, clock, due⟩ := x
    obtain ⟨_, clock', due'⟩ := y
    obtain rfl := Library.ok_inj (clock.symm.trans clock')
    simpa using Library.ok_inj (due.symm.trans due')

theorem PhaseSteps.one {s : p.State} {before : Bool} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : PhaseSteps p isIp udpEmpty tcpIdle now s before a) (y : PhaseSteps p isIp udpEmpty tcpIdle now s before b) :
    a = b := by
  obtain ⟨_, _, _, _, _, _, _, run, first, settled, calls, rfl⟩ := x
  obtain ⟨_, _, _, _, _, _, _, run', first', settled', calls', rfl⟩ := y
  obtain ⟨rfl, rfl, rfl⟩ := until_blocked_one run run'
  obtain rfl := (Library.ok_pair_inj (settled.symm.trans settled')).2
  rw [first.one first', Library.ok_inj (calls.symm.trans calls')]

theorem ResumeSteps.one {s : p.State} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : ResumeSteps p isIp now s a) (y : ResumeSteps p isIp now s b) : a = b := by
  induction x generalizing b with
  | stop pulled listed phase made =>
    cases y with
    | stop pulled' listed' _ made' =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      rw [listed.one listed', made.one made']
    | again pulled' _ phase' =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      cases (phase.one phase').2.1
  | again pulled listed phase made _ ih =>
    cases y with
    | stop pulled' _ phase' =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      cases (phase.one phase').2.1
    | again pulled' listed' phase' made' then_ =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      obtain ⟨rfl, -, -⟩ := phase.one phase'
      rw [listed.one listed', made.one made', ih then_]

theorem EgressSteps.one {s : p.State} {before : Bool} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : EgressSteps p isIp udpEmpty now s before a) (y : EgressSteps p isIp udpEmpty now s before b) : a = b := by
  obtain ⟨idle, _, _, _, _, _, choice, run, first, rest, rfl⟩ := x
  obtain ⟨idle', _, _, _, _, _, choice', run', first', rest', rfl⟩ := y
  obtain rfl := choice.one choice'
  obtain ⟨rfl, rfl, -⟩ := run.one run'
  rw [first.one first', rest.one rest' fun x y => x.one y]

#print axioms EgressSteps.one

end StackGlue.Poll
