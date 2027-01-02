import TcpLayer.Effect.Output.TickWaiter

/-! # The timers of a row in SYN-RECEIVED

A tick that leaves a row in SYN-RECEIVED found it there, and its retransmission timer waits past the tick
(`tick_syn_received`). Only that timer gives a listener's connection up (`tick_to_listen`), so a second tick at the same time
does not. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row next : conn.Conn B E} {now : U64}

/-- What the retransmission timer goes by. -/
private def timerReads (row : conn.Conn B E) :
    conn.State × conn.Sending × U64 × fictionet_core.rtt.TcpConfig × fictionet_core.rtt.Tcp × conn.FirstHandoff × Bool :=
  (row.incarnation.state, row.incarnation.send, row.incarnation.timers.retransmit, row.incarnation.rtt_config,
    row.incarnation.rtt, row.incarnation.retrans.first_handoff, row.incarnation.ecn.timer_hold)

/-- The row listens, or its retransmission timer, which no echo of ECN holds, may take it back to LISTEN at `now`. -/
def MayListen (now : U64) (row : conn.Conn B E) : Prop :=
  row.incarnation.state = .Listen ∨ row.incarnation.state = .SynReceived ∧ tickWakeDue row now = true ∧
    seq.reached row.incarnation.timers.retransmit now = ok true ∧
    (row.incarnation.retrans.first_handoff = .Deferred ∨
      (row.incarnation.send.max = row.incarnation.send.una && row.incarnation.ecn.timer_hold) = false)

/-- What a tick at `now` leaves of the row `row` in SYN-RECEIVED. -/
structure TimersRan (now : U64) (row next : conn.Conn B E) : Prop where
  state : next.incarnation.state = row.incarnation.state
  una : next.incarnation.send.una = row.incarnation.send.una
  iss : next.incarnation.send.iss = row.incarnation.send.iss
  config : next.incarnation.rtt_config = row.incarnation.rtt_config
  rtt : next.incarnation.rtt = row.incarnation.rtt ∨
    ∃ syn, fictionet_core.rtt.Tcp.expire row.incarnation.rtt_config row.incarnation.rtt syn = ok next.incarnation.rtt
  later : 0 < next.incarnation.rtt.rto.val → seq.reached next.incarnation.timers.retransmit now = ok false

/-- The row is closed, or back in LISTEN from SYN-RECEIVED. -/
private def Over (row next : conn.Conn B E) : Prop :=
  next.incarnation.state = .Closed ∨ next.incarnation.state = .Listen ∧ row.incarnation.state = .SynReceived

theorem state_of_close_row (run : arrive.Conn.close_row iR iM eR eM row = ok next) : next.incarnation.state = .Closed := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  rfl

theorem state_of_back_to_listen (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok next) :
    next.incarnation.state = .Listen := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row next).mp run with
  | mk listen =>
    rw [listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> rfl

private theorem arm_idle_reads (run : alive.Conn.arm_idle iR iM eR eM row = ok next) : timerReads next = timerReads row := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  rfl

private theorem refresh_reads (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok next) :
    timerReads next = timerReads row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  rfl

private theorem idle_due_closed (run : alive.Conn.idle_due iR iM eR eM row now = ok (true, next)) :
    next.incarnation.state = .Closed := by
  have rearmed (rearm : IdleDueRearm iR iM eR eM row now (true, next)) : next.incarnation.state = .Closed := by
    cases rearm with
    | keepAliveClosed _ keep =>
      cases (keep_alive_due_effect iR iM eR eM row now _).mp keep with
      | abort _ _ _ delete =>
        obtain ⟨_, _, _, _, _, _, close⟩ := (delete_timed_out_effect iR iM eR eM _ _ _).mp delete
        exact state_of_close_row close
  cases (idle_due_effect iR iM eR eM row now _).mp run with
  | rearm _ _ _ _ rearm | answered _ _ _ _ rearm => exact rearmed rearm
  | close _ _ _ _ _ _ _ _ close => exact state_of_close_row close

private theorem idle_due_reads (run : alive.Conn.idle_due iR iM eR eM row now = ok (false, next)) :
    timerReads next = timerReads row := by
  have rearmed (rearm : IdleDueRearm iR iM eR eM row now (false, next)) : timerReads next = timerReads row := by
    cases rearm with
    | keepAlive _ keep arm =>
      refine (arm_idle_reads arm).trans ?_
      cases (keep_alive_due_effect iR iM eR eM row now _).mp keep <;> rfl
    | noKeepAlive _ arm => exact arm_idle_reads arm
  cases (idle_due_effect iR iM eR eM row now _).mp run with
  | quiet => rfl
  | rearm _ _ _ _ rearm | answered _ _ _ _ rearm => exact rearmed rearm

/-- A deadline one RTO from `now` is past it. -/
private theorem rto_later (rto : 0 < row.incarnation.rtt.rto.val)
    (timer : row.incarnation.timers.retransmit = core.num.U64.saturating_add now (rtoMs row)) :
    seq.reached row.incarnation.timers.retransmit now = ok false := by
  rw [timer]
  exact TcpLayerTier1.reached_false fun due => probeAgainAt_later row now rto due

/-- The row after a timeout that did not end it. -/
private theorem TimersRan.of_reads {before timed : conn.Conn B E} {syn : Bool} {rtt : fictionet_core.rtt.Tcp}
    (reads : timerReads next = timerReads before) (state : before.incarnation.state = row.incarnation.state)
    (una : before.incarnation.send.una = row.incarnation.send.una)
    (iss : before.incarnation.send.iss = row.incarnation.send.iss)
    (config : before.incarnation.rtt_config = row.incarnation.rtt_config) (new : before.incarnation.rtt = rtt)
    (expire : fictionet_core.rtt.Tcp.expire row.incarnation.rtt_config row.incarnation.rtt syn = ok rtt)
    (timer : before.incarnation.timers.retransmit = core.num.U64.saturating_add now (rtoMs timed))
    (same : timed.incarnation.rtt = rtt) : TimersRan now row next := by
  simp only [timerReads, Prod.mk.injEq] at reads
  obtain ⟨state', send, retransmit, config', rtt', -⟩ := reads
  refine ⟨state'.trans state, (congrArg (·.una) send).trans una, (congrArg (·.iss) send).trans iss,
    config'.trans config, .inr ⟨syn, expire.trans (congrArg ok (rtt'.trans new).symm)⟩, fun rto => ?_⟩
  rw [retransmit]
  exact rto_later (rtt' ▸ rto) (timer.trans (by unfold rtoMs; rw [same, new]))

private theorem backed_off {syn : Bool} (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok next) :
    TimersRan now row next := by
  have armed {t : fictionet_core.rtt.Tcp} {rto : U64} {out : conn.Conn B E}
      (expire : fictionet_core.rtt.Tcp.expire row.incarnation.rtt_config row.incarnation.rtt syn = ok t)
      (ms : conn.Conn.rto_ms iR iM eR eM (backoffPreRto row syn t) = ok rto)
      (reads : timerReads out = timerReads (backoffArmed row now syn t rto)) : TimersRan now row out := by
    rw [rto_ms_eq] at ms
    obtain rfl := Library.ok_inj ms
    exact .of_reads reads rfl rfl rfl rfl rfl expire rfl rfl
  cases (backoff_waiting_first_effect iR iM eR eM row now syn next).mp run with
  | idle_off expire ms => exact armed expire ms rfl
  | idle_quiet expire ms _ arm => exact armed expire ms (arm_idle_reads arm)
  | idle_keep_alive expire ms _ arm _ owe again =>
    refine armed expire ms ((arm_idle_reads again).trans (.trans ?_ (arm_idle_reads arm)))
    cases (owe_keep_alive_effect iR iM eR eM _ now _).mp owe <;> rfl

private theorem half_open_reads (rearm : TcpLayerRetransmitTimeout.HalfOpenRearm iR iM eR eM row next) :
    timerReads next = timerReads row := by
  cases rearm with
  | keep => rfl
  | arm _ arm => exact (arm_idle_reads arm).trans rfl

private theorem timed_out (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok next) :
    Over row next ∨ TimersRan now row next := by
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now next).mp run with
  | listen clear _ _ state _ listen =>
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    exact .inl (.inr ⟨state_of_back_to_listen listen, state⟩)
  | close _ _ _ _ _ _ _ _ close => exact .inl (.inl (state_of_close_row close))
  | waitingFirst clear _ _ _ backoff =>
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    have ran := backed_off backoff
    exact .inr ⟨ran.state, ran.una, ran.iss, ran.config, ran.rtt, ran.later⟩
  | @retransmit _ x _ _ _ _ _ _ _ _ _ _ _ _ clear _ _ _ _ _ _ refresh expire _ ms rearm =>
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    rw [rto_ms_eq] at ms
    obtain rfl := Library.ok_inj ms
    have reads := refresh_reads refresh
    simp only [timerReads, Prod.mk.injEq] at reads
    obtain ⟨state, send, -, config, rtt, -⟩ := reads
    rw [config, rtt] at expire
    have una : x.incarnation.send.una = row.incarnation.send.una := congrArg (·.una) send
    have iss : x.incarnation.send.iss = row.incarnation.send.iss := congrArg (·.iss) send
    exact .inr (.of_reads (half_open_reads rearm) state una iss config rfl expire rfl rfl)

private theorem TickRetransRun.over_or_ran (run : TickRetransRun iR iM eR eM row now next) :
    Over row next ∨ TimersRan now row next := by
  cases run with
  | not_due early => exact .inr ⟨rfl, rfl, rfl, rfl, .inl rfl, fun _ => early⟩
  | timeout _ _ run => exact timed_out run
  | ecn_hold_none _ _ _ _ refresh =>
    have reads := refresh_reads refresh
    simp only [timerReads, Prod.mk.injEq] at reads
    obtain ⟨state, send, timer, config, rtt, -⟩ := reads
    exact .inr ⟨state, congrArg (·.una) send, congrArg (·.iss) send, config, .inl rtt,
      fun _ => timer ▸ TcpLayerTier1.reached_far now⟩
  | ecn_hold_deferred_wait _ _ _ _ early refresh =>
    have reads := refresh_reads refresh
    simp only [timerReads, Prod.mk.injEq] at reads
    obtain ⟨state, send, timer, config, rtt, -⟩ := reads
    exact .inr ⟨state, congrArg (·.una) send, congrArg (·.iss) send, config, .inl rtt, fun _ => timer ▸ early⟩
  | ecn_hold_deferred_due _ _ _ _ _ _ refresh run =>
    have reads := refresh_reads refresh
    simp only [timerReads, Prod.mk.injEq] at reads
    obtain ⟨state, send, timer, config, rtt, -⟩ := reads
    refine (timed_out run).imp (.imp_right (.imp_right state.symm.trans)) fun ran => ?_
    exact ⟨ran.state.trans state, ran.una.trans (congrArg (·.una) send), ran.iss.trans (congrArg (·.iss) send),
      ran.config.trans config, by simpa only [config, rtt] using ran.rtt, ran.later⟩

private theorem TickRetransRun.to_listen (run : TickRetransRun iR iM eR eM row now next)
    (listens : next.incarnation.state = .Listen) : row.incarnation.state = .Listen ∨ row.incarnation.state = .SynReceived ∧
      seq.reached row.incarnation.timers.retransmit now = ok true ∧
      (row.incarnation.retrans.first_handoff = .Deferred ∨
        (row.incarnation.send.max = row.incarnation.send.una && row.incarnation.ecn.timer_hold) = false) := by
  rcases run.over_or_ran with (closed | ⟨-, was⟩) | ran
  · cases closed.symm.trans listens
  · cases run with
    | not_due => exact .inl listens
    | timeout due free => exact .inr ⟨was, due, .inr free⟩
    | ecn_hold_none _ _ _ _ refresh => cases (congrArg (·.1) (refresh_reads refresh)).symm.trans listens |>.symm.trans was
    | ecn_hold_deferred_wait due _ first | ecn_hold_deferred_due due _ first => exact .inr ⟨was, due, .inl first⟩
  · exact .inl (ran.state.symm.trans listens)

/-- The tail of a tick ends a row whose SYN is acknowledged, or leaves what the retransmission timer goes by. -/
private theorem TickTailRun.over_or_same (run : TickTailRun iR iM eR eM row now next) :
    Over row next ∧ row.incarnation.send.iss.val < row.incarnation.send.una.val ∨ timerReads next = timerReads row := by
  cases run with
  | not_due _ _ settle | persist_due _ _ _ _ settle =>
    rw [settle_eq] at settle
    obtain rfl := Library.ok_inj settle
    exact .inr rfl
  | probing _ _ probes tail =>
    cases tail with
    | early => exact .inr rfl
    | ended _ timeout =>
      rcases probe_timeout_cases probes timeout with ⟨-, -, counted⟩ | ⟨goesOn, -⟩
      · refine .inl ⟨?_, (probing_iff.mp probes).2.2.1⟩
        cases counted with
        | listen _ _ state _ listen => exact .inr ⟨state_of_back_to_listen listen, state⟩
        | close _ _ _ _ _ _ _ close => exact .inl (state_of_close_row close)
      · cases goesOn
    | owed _ timeout =>
      rcases probe_timeout_cases probes timeout with ⟨ended, -⟩ | ⟨-, -, rfl⟩
      · cases ended
      · exact .inr rfl

/-- **A tick that leaves a row in SYN-RECEIVED found it there** and its retransmission timer waits past the tick. -/
theorem tick_syn_received (run : output.Conn.tick iR iM eR eM row now = ok next) (due : tickWakeDue row now = true)
    (taken : next.incarnation.state = .SynReceived) : TimersRan now row next := by
  cases tick_to_run iR iM eR eM run with
  | quiet _ early => cases due.symm.trans early
  | time_wait_close _ _ close => cases (state_of_close_row close).symm.trans taken
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    cases (state_of_close_row delete).symm.trans taken
  | idle_closed _ _ _ idle => cases (idle_due_closed idle).symm.trans taken
  | timers _ _ _ idle retrans tail =>
    have kept := idle_due_reads idle
    simp only [timerReads, Prod.mk.injEq] at kept
    obtain ⟨state, send, timer, config, rtt, -⟩ := kept
    rcases tail.over_or_same with ⟨closed | ⟨listens, -⟩, -⟩ | same
    · cases closed.symm.trans taken
    · cases listens.symm.trans taken
    simp only [timerReads, Prod.mk.injEq] at same
    obtain ⟨state', send', timer', config', rtt', -⟩ := same
    rcases retrans.over_or_ran with (closed | ⟨listens, -⟩) | ran
    · cases (closed.symm.trans state'.symm).trans taken
    · cases (listens.symm.trans state'.symm).trans taken
    · refine ⟨state'.trans (ran.state.trans state), ?_, ?_, config'.trans (ran.config.trans config), ?_, ?_⟩
      · rw [send', ran.una, send]
      · rw [send', ran.iss, send]
      · rw [rtt', ← config, ← rtt]; exact ran.rtt
      · rw [rtt', timer']; exact ran.later

/-- **Only the retransmission timer takes a row from SYN-RECEIVED back to LISTEN**, while its SYN is not acknowledged. -/
theorem tick_to_listen (run : output.Conn.tick iR iM eR eM row now = ok next)
    (listens : next.incarnation.state = .Listen)
    (unacked : row.incarnation.state = .SynReceived → row.incarnation.send.una.val ≤ row.incarnation.send.iss.val) :
    MayListen now row := by
  cases tick_to_run iR iM eR eM run with
  | quiet => exact .inl listens
  | time_wait_close _ _ close => cases (state_of_close_row close).symm.trans listens
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    cases (state_of_close_row delete).symm.trans listens
  | idle_closed _ _ _ idle => cases (idle_due_closed idle).symm.trans listens
  | @timers mid _ _ _ wake _ idle retrans tail =>
    have kept := idle_due_reads idle
    simp only [timerReads, Prod.mk.injEq] at kept
    obtain ⟨state, send, timer, -, -, first, hold⟩ := kept
    unfold MayListen
    rw [← state, ← timer, ← first, ← hold, ← send]
    rcases tail.over_or_same with ⟨over, acked⟩ | same
    · obtain ⟨-, was⟩ := over.resolve_left fun closed => nomatch closed.symm.trans listens
      rcases retrans.over_or_ran with (closed | ⟨back, -⟩) | ran
      · cases closed.symm.trans was
      · cases back.symm.trans was
      · have unacked := unacked (state.symm.trans (ran.state.symm.trans was))
        rw [ran.una, ran.iss, send] at acked
        omega
    · exact (retrans.to_listen ((congrArg (·.1) same).symm.trans listens)).imp_right (.imp_right (.intro wake))

end TcpEffect
