import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Top.ReceiveOldest

/-! # What a RECEIVE may give, it may give later

`receive_allowed_iff`: `rfc/udp` lets a RECEIVE give exactly the datagrams that wait on its port. `receive_stays`: what
it lets a RECEIVE give after a log, it lets it give after the log has grown by events in which the application asked for
nothing but reports.

The rules' states are found again from the log: two runs of one log end with the same datagrams waiting on each port
(`runs_wait_alike`), and only a RECEIVE and the close of its port take one away (`waiting_grows`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {facts : Facts} {start : Cfg}

local notation "Ran" => Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts start)

/-- One step of `rfc/udp`'s host, as an event of the form. -/
abbrev hostEvent (event : Event Msg) (result : Udp.Host.Result Msg) : RetainedUdpEvent :=
  .configured (.pull (.base (.ordinary (.step event result))))

private theorem runs_none {log : List RetainedUdpEvent} {q : RunWithConfig} (run : Ran log q) (empty : log = []) :
    udpConfiguredInit facts q := by
  cases run with
  | nil init => exact init
  | snoc _ _ => simp at empty

private theorem runs_last {log : List RetainedUdpEvent} {e : RetainedUdpEvent} {q : RunWithConfig}
    (run : Ran (log ++ [e]) q) : ∃ mid, Ran log mid ∧ RetainedUdpEvent.step facts start mid e q := by
  generalize whole : log ++ [e] = all at run
  cases run with
  | nil _ => simp at whole
  | snoc before step =>
    obtain ⟨rfl, kept⟩ := List.append_inj' whole rfl
    obtain rfl := List.singleton_inj.mp kept
    exact ⟨_, before, step⟩

private theorem runs_first {log more : List RetainedUdpEvent} :
    ∀ {q : RunWithConfig}, Ran (log ++ more) q → ∃ mid, Ran log mid := by
  induction more using List.reverseRecOn with
  | nil => intro q run; exact ⟨q, by simpa using run⟩
  | append_singleton rest e ih =>
    intro q run
    rw [← List.append_assoc] at run
    obtain ⟨_, before, _⟩ := runs_last run
    exact ih before

/-- The sends that wait are the ones taken, at the end of every run. -/
theorem runs_agree {log : List RetainedUdpEvent} {q : RunWithConfig} (run : Ran log q) : q.res.agrees := by
  induction run with
  | nil init => rw [init.2]; rfl
  | @snoc _ _ _ e _ step ih =>
    rcases e with ((_ | _) | _ | _ | _) | _ | _ | _
    · exact step.2.2.1
    · obtain rfl : _ = _ := step; exact ih
    · obtain rfl : _ = _ := step; exact ih
    · obtain rfl : _ = _ := step; exact ih
    · obtain ⟨_, _, rfl⟩ := step; exact ih
    · obtain rfl : _ = _ := step; exact ih
    · exact step.2.2.1
    · exact step.2.2.1

/-- An event is a step of the host, or leaves every queue. A send that leaves is a step in which nothing arrives. -/
private theorem host_after {before after : RunWithConfig} {e : RetainedUdpEvent}
    (step : RetainedUdpEvent.step facts start before e after) :
    (∃ event result, e = hostEvent event result ∧
      Step before.res.udp.host event result after.res.udp.host) ∨
    ((∀ p, waitingOn after.res.udp.host p = waitingOn before.res.udp.host p) ∧
      ∀ event result, e ≠ hostEvent event result) := by
  have sent {event : Event Msg} {result : Udp.Host.Result Msg}
      (moved : Step before.res.udp.host event result after.res.udp.host)
      (other : (∀ q, event ≠ .close q) ∧ ∀ q cap, event ≠ .receive q cap) (none_ : ∀ p, arrivedOn p result = [])
      (p : ReceivePort) : waitingOn after.res.udp.host p = waitingOn before.res.udp.host p := by
    rcases waiting_after moved p other.2 with ⟨closed, _⟩ | ⟨_, kept⟩
    · exact (other.1 p closed).elim
    · rw [kept, none_, List.append_nil]
  rcases e with (((e | _ | _) | _) | _ | _ | _) | _ | _ | _
  · obtain ⟨_, _, _, _, ran, _⟩ := step
    cases e with
    | step event result => exact .inl ⟨event, result, rfl, (runStep_step_iff.1 ran).step⟩
    | take _ _ _ _ => exact .inr ⟨fun p => by rw [(runStep_take_iff.1 ran).host], fun _ _ is => nomatch is⟩
    | _ =>
      refine .inr ⟨?_, fun _ _ is => nomatch is⟩
      first
      | exact sent ran.2.1 ⟨nofun, nofun⟩ fun _ => rfl
      | (intro p; rw [ran.2.1])
      | (intro p; rw [show after.res.udp = before.res.udp from ran])
  · exact .inr ⟨fun p => by rw [step.2.2.2.1], fun _ _ is => nomatch is⟩
  · refine .inr ⟨fun p => ?_, fun _ _ is => nomatch is⟩
    obtain ⟨⟨_, _⟩, _⟩ := before
    obtain ⟨⟨_, _⟩, _⟩ := after
    obtain ⟨_, _, _, ⟨⟩⟩ := step
    rfl
  · obtain rfl : after = before := step; exact .inr ⟨fun _ => rfl, fun _ _ is => nomatch is⟩
  · obtain rfl : after = _ := step; exact .inr ⟨fun _ => rfl, fun _ _ is => nomatch is⟩
  · obtain rfl : after = _ := step; exact .inr ⟨fun _ => rfl, fun _ _ is => nomatch is⟩
  · obtain ⟨_, _, rfl⟩ := step; exact .inr ⟨fun _ => rfl, fun _ _ is => nomatch is⟩
  · obtain rfl : after = _ := step; exact .inr ⟨fun _ => rfl, fun _ _ is => nomatch is⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, moved⟩ := step
    exact .inr ⟨fun p => by simp [moved, waitingOn], fun _ _ is => nomatch is⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, moved⟩ := step
    exact .inr ⟨fun p => by simp [moved, waitingOn], fun _ _ is => nomatch is⟩

/-- One event of the host, from two states with the same datagrams waiting, leaves the same waiting: a RECEIVE names the
one it took. -/
private theorem step_waits_alike {host host' next next' : State} {event : Event Msg} {result : Udp.Host.Result Msg}
    (step : Step host event result next) (step' : Step host' event result next')
    (alike : ∀ p, (waitingOn host p).Perm (waitingOn host' p)) (p : ReceivePort) :
    (waitingOn next p).Perm (waitingOn next' p) := by
  by_cases receive : ∃ q cap, event = .receive q cap
  · obtain ⟨q, cap, rfl⟩ := receive
    cases result with
    | received given =>
      obtain ⟨_, takes, rfl⟩ := step
      obtain ⟨_, takes', rfl⟩ := step'
      cases given with
      | none =>
        obtain ⟨_, rfl⟩ := takes
        obtain ⟨_, rfl⟩ := takes'
        exact alike p
      | some d =>
        obtain ⟨_, _, was, _, rfl⟩ := takes
        obtain ⟨_, _, was', _, rfl⟩ := takes'
        have here := alike p
        simp only [waitingOn, was, was', List.filter_append, List.filter_cons] at here ⊢
        split at here
        · exact ((List.perm_middle.symm.trans here).trans List.perm_middle).cons_inv
        · exact here
    | receiveTooSmall _ =>
      cases cap with
      | none => exact step.elim
      | some _ =>
        obtain ⟨_, rfl⟩ := step
        obtain ⟨_, rfl⟩ := step'
        exact alike p
    | _ => cases cap <;> exact step.elim
  · have other : ∀ q cap, event ≠ .receive q cap := fun q cap is => receive ⟨q, cap, is⟩
    rcases waiting_after step p other with ⟨closed, left⟩ | ⟨open_, left⟩ <;>
      rcases waiting_after step' p other with ⟨closed', left'⟩ | ⟨open', left'⟩
    · simp [left, left']
    · exact absurd closed open'
    · exact absurd closed' open_
    · rw [left, left']; exact (alike p).append_right _

/-- Two runs of one log end with the same datagrams waiting on each port. -/
theorem runs_wait_alike {log : List RetainedUdpEvent} {q q' : RunWithConfig} (run : Ran log q) (run' : Ran log q') :
    ∀ p, (waitingOn q.res.udp.host p).Perm (waitingOn q'.res.udp.host p) := by
  induction log using List.reverseRecOn generalizing q q' with
  | nil => intro p; rw [(runs_none run rfl).2, (runs_none run' rfl).2]
  | append_singleton log e ih =>
    obtain ⟨_, before, step⟩ := runs_last run
    obtain ⟨_, before', step'⟩ := runs_last run'
    have alike := ih before before'
    rcases host_after step with ⟨_, _, rfl, moved⟩ | ⟨kept, other⟩ <;>
      rcases host_after step' with ⟨_, _, is, moved'⟩ | ⟨kept', other'⟩
    · cases is; exact step_waits_alike moved moved' alike
    · exact (other' _ _ rfl).elim
    · exact (other _ _ is).elim
    · intro p; rw [kept, kept']; exact alike p

/-- **What a RECEIVE may give**: any datagram that waits on its port, and no other. The buffer does not come into it:
the rules only say that a datagram longer than the buffer may be answered with its length instead. -/
theorem receive_allowed_iff {log : List RetainedUdpEvent} {q : RunWithConfig} (run : Ran log q) {port : ReceivePort}
    {cap : Option Nat} {d : Held} :
    (retainedUdpForm facts start).Allowed (log ++ [hostEvent (.receive port cap) (.received (some d))]) ↔
      d ∈ waitingOn q.res.udp.host port := by
  constructor
  · rintro ⟨_, run'⟩
    obtain ⟨_, before, _, _, _, _, ran, _⟩ := runs_last run'
    obtain ⟨_, ⟨_, _, was, on, _⟩, _⟩ := (runStep_step_iff.1 ran).step
    exact (runs_wait_alike before run port).mem_iff.mp (by simp [waitingOn, was, on])
  · intro there
    obtain ⟨held, on⟩ : d ∈ q.res.udp.host.held ∧ d.port = port := by simpa [waitingOn] using there
    obtain ⟨pre, post, was⟩ := List.append_of_mem held
    have noEnd : ∀ p, Event.receive (Message := Msg) port cap = .permitBootstrap p →
        Udp.Host.Result.received (Message := Msg) (some d) = .bootstrap .permitted → False := nofun
    exact ⟨{ q with res := { q.res with udp := { q.res.udp with
        host := { q.res.udp.host with held := pre ++ post } } } },
      run.snoc ⟨rfl, (runs_agree run :), (runs_agree run :), trivial, runStep_step_iff.mpr
        { send_error_room := nofun
          unreachable := nofun
          not_bound := nofun
          step := ⟨_, ⟨pre, post, was, on, rfl⟩, rfl⟩
          sending := (sending_after_eq_self noEnd _).symm
          errors := rfl
          ephemeral_binds := rfl
          sockets := rfl }, (pending_after_eq_self noEnd _).symm⟩⟩

/-- While the application asks for nothing but reports, the queues only grow; and they stay while nothing comes from
below. -/
theorem waiting_grows {log more : List RetainedUdpEvent} :
    ∀ {q : RunWithConfig}, Ran (log ++ more) q →
      (∀ call ∈ more.flatMap (RetainedUdpEvent.above facts start), call = .inr .report) →
      ∃ mid, Ran log mid ∧ ∀ p, ∃ arrived, waitingOn q.res.udp.host p = waitingOn mid.res.udp.host p ++ arrived ∧
        (more.flatMap (RetainedUdpEvent.below facts start) = [] → arrived = []) := by
  induction more using List.reverseRecOn with
  | nil => intro q run _; exact ⟨q, by simpa using run, fun _ => ⟨[], by simp, fun _ => rfl⟩⟩
  | append_singleton rest e ih =>
    intro q run asked
    rw [← List.append_assoc] at run
    simp only [List.flatMap_append, List.flatMap_singleton, List.mem_append, List.append_eq_nil_iff] at asked ⊢
    obtain ⟨before, runBefore, step⟩ := runs_last run
    obtain ⟨mid, first, grown⟩ := ih runBefore fun call here => asked call (.inl here)
    refine ⟨mid, first, fun p => ?_⟩
    obtain ⟨arrived, was, still⟩ := grown p
    rcases host_after step with ⟨event, result, rfl, moved⟩ | ⟨kept, _⟩
    · have uncalled : ∀ call, call ∉ Ev.above (.step event result) := fun call here =>
        nomatch asked (.inl call) (.inr (List.mem_map_of_mem here))
      rcases waiting_after moved p (by rintro _ _ rfl; exact uncalled _ (.head _)) with ⟨rfl, _⟩ | ⟨_, now⟩
      · exact (uncalled _ (.head _)).elim
      · refine ⟨arrived ++ arrivedOn p result, by rw [now, was, List.append_assoc], fun nothing => ?_⟩
        rw [still nothing.1, List.nil_append]
        cases event with
        | arrival | acquiredArrival => exact absurd nothing.2 (List.cons_ne_nil _ _)
        | receive => exact (uncalled _ (.head _)).elim
        | _ => cases result <;> first | rfl | exact (show False from moved).elim
    · exact ⟨arrived, by rw [kept, was], fun nothing => still nothing.1⟩

/-- The one event of a log that took a call. -/
private theorem one_asked {α β : Type} {f : α → List β} {b : β} :
    ∀ {log : List α}, log.flatMap f = [b] → ∃ first e rest, log = first ++ e :: rest ∧ first.flatMap f = [] ∧ f e = [b]
  | [], none_ => nomatch none_
  | e :: rest, one => by
    rw [List.flatMap_cons] at one
    cases took : f e with
    | nil =>
      rw [took, List.nil_append] at one
      obtain ⟨first, e', rest', rfl, before, took'⟩ := one_asked one
      exact ⟨e :: first, e', rest', rfl, by rw [List.flatMap_cons, took, before]; rfl, took'⟩
    | cons b' more =>
      rw [took, List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at one
      obtain ⟨rfl, rfl, _⟩ := one
      exact ⟨[], e, rest, rfl, rfl, took⟩

/-- **A datagram a RECEIVE may give stays one**, while the application asks for nothing but reports. -/
theorem receive_stays {past steps more : List RetainedUdpEvent} {port : ReceivePort} {cap : Option Nat} {d : Held}
    (may : (retainedUdpForm facts start).Allowed (past ++ steps))
    (asked : steps.flatMap (RetainedUdpEvent.above facts start) = [.inl (.receive port cap)])
    (given : steps.flatMap (RetainedUdpEvent.up facts start) = [.inl (.result (.received (some d)))])
    (silent : steps.flatMap (RetainedUdpEvent.below facts start) = [])
    (later : (retainedUdpForm facts start).Allowed (past ++ more))
    (reports : ∀ call ∈ more.flatMap (RetainedUdpEvent.above facts start), call = .inr .report) :
    (retainedUdpForm facts start).Allowed (past ++ more ++ [hostEvent (.receive port cap) (.received (some d))]) := by
  obtain ⟨first, e, rest, rfl, before, took⟩ := one_asked asked
  obtain ⟨_, run⟩ := may
  obtain ⟨_, run⟩ := runs_first (log := past ++ first ++ [e]) (more := rest) (by simpa using run)
  obtain ⟨asking, runFirst, step⟩ := runs_last run
  -- The event that took the call is the RECEIVE, and what it gave is the datagram.
  obtain ⟨result, rfl⟩ : ∃ result, e = hostEvent (.receive port cap) result := by
    rcases e with (((e | _ | _) | _) | _ | _ | _) | _ | _ | _
    · cases e with
      | step event result => cases event <;> cases took; exact ⟨result, rfl⟩
      | _ => cases took
    all_goals cases took
  obtain rfl : result = .received (some d) := by
    have gave : Sum.inl (Udp.Host.Up.result result) ∈
        (first ++ hostEvent (.receive port cap) result :: rest).flatMap (RetainedUdpEvent.up facts start) :=
      List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (.head _), .head _⟩
    rw [given] at gave
    simpa using gave
  have waits := (receive_allowed_iff runFirst).mp ⟨_, runFirst.snoc step⟩
  -- It waited at the end of `past`, and so it does after `more`.
  obtain ⟨_, runPast, grown⟩ := waiting_grows runFirst (by simp [before])
  obtain ⟨_, kept, still⟩ := grown port
  rw [List.flatMap_append, List.append_eq_nil_iff] at silent
  rw [kept, still silent.1, List.append_nil] at waits
  obtain ⟨now, runNow⟩ := later
  obtain ⟨_, runPast', grown'⟩ := waiting_grows runNow reports
  obtain ⟨_, kept', _⟩ := grown' port
  refine (receive_allowed_iff runNow).mpr ?_
  rw [kept']
  exact List.mem_append_left _ ((runs_wait_alike runPast runPast' port).mem_iff.mp waits)

#print axioms receive_allowed_iff
#print axioms receive_stays

end UdpLayerTop
