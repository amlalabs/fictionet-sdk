import Http3EngineRefines.CancelRuns

/-! # Witness run: a server sends GOAWAY, drains, and closes gracefully

From the engine `new` returns, a server opens its control stream `3` and
takes the client's request stream `0` (`server_open_run`). It sends GOAWAY
with bound `0` (RFC 9114 sections 5.2 and 7.2.6): the GOAWAY frame goes out
on the control stream, and request `0`, at the bound, is rejected:
RESET_STREAM and STOP_SENDING with H3_REQUEST_REJECTED, one notice that it
may be retried, and a Stream Cancellation owed when the dynamic table is in
use (`goawaySent`). The provider and the application take every queued
command and notice (`goawayDrained`). With no request open, the server
closes with H3_NO_ERROR (`gracefulClose`, RFC 9114 sections 5.2 and 8).

Every event is taken by `handle` on the translated engine, each engine state
is related to the named spec state, and the run is the spec's `Run` from
`initial` (`goaway_run`). The GOAWAY step goes through the accepting branch
of `live_send_goaway` on a server with a request row at the bound, so both
the rejection loop of `prepare` (`rejection_cost`) and of `commit`
(`reject_from`) run over a populated row; the closure goes through the
accepting branch of `live_graceful`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- GOAWAY 0 queued on control stream `3`. -/
def goawayQueued (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.emitControl { serverOpened c n with sentGoaway := some 0 } (.goaway 0)

/-- Then request `0` rejected; `d`: the dynamic table is in use. -/
def goawaySent (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) : Http3Engine.Connection :=
  rejected (goawayQueued c n) 0 engineRequestRow d

/-- After the provider took the three commands and the application the
notice. -/
def goawayDrained (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) : Http3Engine.Connection :=
  { goawaySent c n d with lower := [], upper := [] }

theorem goaway_sent_eq {c : Http3Engine.Config} (server : c.role = .server) (n : Http3Engine.Negotiated) :
    Http3Engine.sendGoaway c (serverOpened c n) 0 = goawaySent c n (decide (Http3Engine.DecoderRequired c)) := by
  rw [sendGoaway_server server]
  have hids : (serverOpened c n).streamIds = [3, 0] := by
    simp [serverOpened, controlSent, controlOpened, Http3Engine.putStream]
  have e := congrArg (fun L => List.foldl (goawayStep c 0) (goawayQueued c n) L) hids
  refine e.trans ?_
  simp only [List.foldl_cons, List.foldl_nil]
  have h3 : (goawayQueued c n).streams 3 = some controlRow := by
    simp [goawayQueued, Http3Engine.emitControl, serverOpened, controlSent, controlOpened,
      Http3Engine.putStream, Http3Engine.emit]
  have step3 : goawayStep c 0 (goawayQueued c n) 3 = goawayQueued c n := by
    unfold goawayStep; rw [h3]; simp [controlRow]
  rw [step3]
  have h0 : (goawayQueued c n).streams 0 = some (row engineRequestRow) := by
    rw [engine_request_row]
    simp [goawayQueued, Http3Engine.emitControl, serverOpened, controlSent, controlOpened,
      Http3Engine.putStream, Http3Engine.emit]
  rw [goawayStep_row server h0]
  simp [engineRequestRow, kind, goawaySent]

/-- What the GOAWAY did: the frame on control stream `3`, then RESET_STREAM
and STOP_SENDING with H3_REQUEST_REJECTED for request `0`, one notice that
it may be retried, request `0` closed both ways, a Stream Cancellation owed
exactly when the table is in use, and the bound remembered. -/
theorem goaway_sent_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    (goawaySent c n d).lower = [.frame 3 (.goaway 0), .reset 0 .requestRejected, .stop 0 .requestRejected] ∧
    (goawaySent c n d).upper = [.cancelled 0 .requestRejected true] ∧
    (goawaySent c n d).streams 0 = some (row (rejectRow engineRequestRow d)) ∧
    (goawaySent c n d).streams 3 = some controlRow ∧
    (∀ id, id ≠ 0 → id ≠ 3 → (goawaySent c n d).streams id = none) ∧
    (goawaySent c n d).qpack.feedback = (if d then [(.streamCancel 0, 0)] else []) ∧
    (goawaySent c n d).sentGoaway = some 0 ∧
    (goawaySent c n d).closed = false ∧ (goawaySent c n d).restartPending = none := by
  cases d <;>
    simp (config := { contextual := true }) [goawaySent, goawayQueued, rejected, rejected4, rejected3,
      rejected2, oweFeedback, serverOpened, controlSent, controlOpened, Http3Engine.emitControl,
      Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit, engineRequestRow]

theorem goaway_sent_rest (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    Output.deferred (goawaySent c n d) = (if d then 1 else 0) ∧
    (goawaySent c n d).qpack.outstanding = [] ∧ (goawaySent c n d).pushes = fun _ => none := by
  cases d <;>
    simp [Output.deferred, goawaySent, goawayQueued, rejected, rejected4, rejected3, rejected2, oweFeedback,
      serverOpened, controlSent, controlOpened, Http3Engine.emitControl, Http3Engine.initial,
      Http3Engine.putStream, Http3Engine.emit, engineRequestRow]

theorem goaway_sent_control (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    (goawaySent c n d).localControl = some 3 := by
  cases d <;>
    simp [goawaySent, goawayQueued, rejected, rejected4, rejected3, rejected2, oweFeedback,
      serverOpened, controlSent, controlOpened, Http3Engine.emitControl, Http3Engine.initial,
      Http3Engine.putStream, Http3Engine.emit, engineRequestRow]

theorem goaway_sent_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (d : Bool)
    {cap : Output.Capacity} (floor : Output.Floor c cap) : Output.Bounded cap (goawaySent c n d) := by
  obtain ⟨hl, hu, -⟩ := goaway_sent_facts c n d
  obtain ⟨hd, ho, -⟩ := goaway_sent_rest c n d
  have m : Output.mandatoryCharge
      [Http3Engine.Lower.frame 3 (.goaway 0), .reset 0 .requestRejected, .stop 0 .requestRejected] = 4 := rfl
  have ap : Output.applicationCharge
      [Http3Engine.Lower.frame 3 (.goaway 0), .reset 0 .requestRejected, .stop 0 .requestRejected] = 0 := rfl
  have up : ([Http3Engine.Upper.cancelled 0 .requestRejected true].map Output.upper).sum = 1 := rfl
  have fl := floor.1
  have fu := floor.2
  unfold Output.startupCharge at fl
  unfold Output.receiveCharge at fu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl, ap]; exact Nat.zero_le _
  · rw [hl, m, hd]; split <;> omega
  · rw [hu, up]; omega
  · rw [ho]; simp [Http3Engine.outstandingStorage]

theorem goaway_drained_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (d : Bool)
    {cap : Output.Capacity} (floor : Output.Floor c cap) : Output.Bounded cap (goawayDrained c n d) := by
  obtain ⟨hd, ho, -⟩ := goaway_sent_rest c n d
  have fl := floor.1
  unfold Output.startupCharge at fl
  have hd' : Output.deferred (goawayDrained c n d) = Output.deferred (goawaySent c n d) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [goawayDrained, Output.applicationCharge, Admission.charge]
  · rw [hd', hd]
    simp only [goawayDrained, Output.mandatoryCharge, Admission.charge, List.filter_nil, List.map_nil,
      List.sum_nil, Nat.zero_add]
    split <;> omega
  · simp [goawayDrained]
  · show Http3Engine.outstandingStorage (goawaySent c n d).qpack.outstanding ≤ cap.outstanding
    rw [ho]; simp [Http3Engine.outstandingStorage]

/-- The drained state has no open request and the GOAWAY remembered. -/
theorem goaway_drained_drained (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    Http3Engine.Drained (goawayDrained c n d) := by
  obtain ⟨_, _, h0, h3, hnone, _⟩ := goaway_sent_facts c n d
  obtain ⟨_, _, hp⟩ := goaway_sent_rest c n d
  refine ⟨fun id r hs hk => ?_, fun push p hpush => ?_⟩
  · change (goawaySent c n d).streams id = some r at hs
    by_cases i0 : id = 0
    · subst i0; rw [h0] at hs; cases hs
      simp [row, rejectRow]
    · by_cases i3 : id = 3
      · subst i3; rw [h3] at hs; cases hs
        rcases hk with hk | ⟨_, hk⟩ <;> simp [controlRow] at hk
      · rw [hnone id i0 i3] at hs; cases hs
  · change (goawaySent c n d).pushes push = some p at hpush
    rw [hp] at hpush; cases hpush

theorem drain_goaway_step (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    Http3Engine.Step c (goawaySent c n d) (.drain 3 1) (goawayDrained c n d) := by
  obtain ⟨hl, hu, -, -, -, -, -, -, -⟩ := goaway_sent_facts c n d
  refine Or.inr ⟨3, 1, rfl, by rw [hl]; simp, by rw [hu]; simp, fun _ hlc => ?_, ?_⟩
  · rw [goaway_sent_control] at hlc; cases hlc
  · simp only [goawayDrained, hl, hu]; rfl

theorem drain_goaway_unique (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    ∀ a', Http3Engine.Step c (goawaySent c n d) (.drain 3 1) a' → a' = goawayDrained c n d := by
  obtain ⟨hl, hu, -, -, -, -, -, hcl, -⟩ := goaway_sent_facts c n d
  apply step_unique
  · intro m hm
    cases hm
    simp only [goawayDrained, hl, hu]; rfl
  · intro added produced
    have := congrArg List.length produced
    simp [goawayDrained, hl] at this
  · intro _ _ h; cases h
  · intro l u h
    cases h
    simp only [goawayDrained, hl, hu]; rfl
  · exact hcl

/-- A server with request `0` open sends GOAWAY 0, the provider and the
application drain the queues, and the server closes gracefully. Every event
is taken by `handle`; each engine state is related to the named spec state;
and the whole run is the spec's `Run` from `initial`. -/
theorem goaway_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s1 s2 s3 s4, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧ Rel c s1 (serverOpened c n) ∧
      Http3.handle s1 (.SendGoaway 0#u64) = ok (.Ok (), s2) ∧
      Rel c s2 (goawaySent c n (decide (Http3Engine.DecoderRequired c))) ∧
      Http3.handle s2 (.Drain 3#u64 1#u64) = ok (.Ok (), s3) ∧
      Rel c s3 (goawayDrained c n (decide (Http3Engine.DecoderRequired c))) ∧
      Http3.handle s3 .GracefulClose = ok (.Ok (), s4) ∧
      Rel c s4 (Http3Engine.connectionError (goawayDrained c n (decide (Http3Engine.DecoderRequired c))) .noError) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0, .sendGoaway 0,
          .drain 3 1, .gracefulClose]
        (Http3Engine.connectionError (goawayDrained c n (decide (Http3Engine.DecoderRequired c))) .noError) := by
  obtain ⟨so, t5, relo, run5⟩ := server_open_run hc n setup attempted accepted remembered server s started
  have qo : Quiet (serverOpened c n) := quiet_put (quiet_sent c n 3) 0 requestRow
  set d := decide (Http3Engine.DecoderRequired c) with hd
  -- GOAWAY 0
  have ready1 : Http3Engine.InputReady c (serverOpened c n) (.sendGoaway (0#u64).val) := by
    simp [Http3Engine.InputReady, qo.restart]
  have hl1 : (serverOpened c n).localControl = some 3 := by
    simp [serverOpened, controlSent, controlOpened, Http3Engine.putStream]
  have valid1 : Http3Engine.CanGoaway c (serverOpened c n) 0 := by
    rw [canGoaway_iff relo.toCore (by rw [hl1]; simp)]
    refine ⟨by simp [Http3Engine.VarInt], fun _ => rfl, fun old ho => ?_⟩
    rw [qo.sentGoaway] at ho; cases ho
  have st1 : Http3Engine.Step c (serverOpened c n) (.sendGoaway 0) (goawaySent c n d) := by
    rw [← goaway_sent_eq server]
    exact step_core relo.toCore qo.closed ready1 (.goaway _ 0 valid1)
      (Or.inl (by rw [goaway_sent_eq server]; exact (goaway_sent_facts c n d).2.2.2.2.2.2.2.1))
  obtain ⟨o1, ho1, hp1, hto1⟩ := live_send_goaway relo qo.closed 0#u64 ready1
  cases o1 with
  | none => exact absurd ⟨_, st1⟩ hp1
  | some p1 =>
  obtain ⟨_, chg1, cm1⟩ := hto1 p1 rfl
  simp only [show (0#u64 : U64).val = 0 from rfl] at chg1 cm1
  rw [goaway_sent_eq server] at chg1 cm1
  obtain ⟨s2, h2, rel2⟩ := handle_taken (ev := .SendGoaway 0#u64) (e := .sendGoaway (0#u64).val)
    (t := p1.1) (ch := p1.2) relo qo.closed rfl trivial ready1 ho1 chg1 cm1
    (goaway_sent_bounded n d relo.floor)
  -- the drain
  obtain ⟨s3, h3, rel3⟩ := take rel2 (ev := .Drain 3#u64 1#u64) rfl (drain_goaway_step c n d)
    (drain_goaway_unique c n d) (fun fl => goaway_drained_bounded n d fl)
  -- graceful closure
  obtain ⟨_, _, _, _, _, _, hsent, hcl, hrs⟩ := goaway_sent_facts c n d
  have ready3 : Http3Engine.InputReady c (goawayDrained c n d) .gracefulClose := by
    simp [Http3Engine.InputReady, goawayDrained, hrs]
  have closed3 : (goawayDrained c n d).closed = false := hcl
  have st3 : Http3Engine.Step c (goawayDrained c n d) .gracefulClose
      (Http3Engine.connectionError (goawayDrained c n d) .noError) :=
    step_core rel3.toCore closed3 ready3
      (.gracefulClose _ (by simp [goawayDrained, hsent]) (goaway_drained_drained c n d)) (Or.inr rfl)
  obtain ⟨o3, ho3, hp3, hto3⟩ := live_graceful rel3 closed3 ready3
  cases o3 with
  | none => exact absurd ⟨_, st3⟩ hp3
  | some p3 =>
  obtain ⟨_, chg3, cm3⟩ := hto3 p3 rfl
  have bd3 : Output.Bounded (capacity s3.config) (Http3Engine.connectionError (goawayDrained c n d) .noError) := by
    have fl := rel3.floor.1
    have fu := rel3.floor.2
    unfold Output.startupCharge at fl
    unfold Output.receiveCharge at fu
    obtain ⟨hd', ho, -⟩ := goaway_sent_rest c n d
    have e1 : Output.deferred (Http3Engine.connectionError (goawayDrained c n d) .noError) =
        Output.deferred (goawaySent c n d) := deferred_eq rfl rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Http3Engine.connectionError, Http3Engine.emit, goawayDrained, Output.applicationCharge,
        Admission.charge, Output.Mandatory]
    · have hlow : (Http3Engine.connectionError (goawayDrained c n d) .noError).lower = [.close .noError] := by
        simp [Http3Engine.connectionError, Http3Engine.emit, goawayDrained]
      have m1 : Output.mandatoryCharge [Http3Engine.Lower.close .noError] = 1 := rfl
      rw [e1, hd', hlow, m1]
      split <;> omega
    · simp [Http3Engine.connectionError, Http3Engine.emit, goawayDrained, Output.upper]
      omega
    · show Http3Engine.outstandingStorage (goawaySent c n d).qpack.outstanding ≤ _
      rw [ho]; simp [Http3Engine.outstandingStorage]
  obtain ⟨s4, h4, rel4⟩ := handle_taken (ev := .GracefulClose) (e := .gracefulClose)
    (t := p3.1) (ch := p3.2) rel3 closed3 rfl trivial ready3 ho3 chg3 cm3 bd3
  refine ⟨so, s2, s3, s4, t5, relo, h2, rel2, h3, rel3, h4, rel4, ?_⟩
  exact run_append run5 (.cons _ _ _ _ _ st1 (.cons _ _ _ _ _ (drain_goaway_step c n d)
    (.cons _ _ _ _ _ st3 (.nil _))))

/-! ## The example server -/

/-- The example server (110 rows, 27 commands, 16386 notices; no dynamic
table) sends GOAWAY 0, drains, and closes gracefully. -/
theorem example_goaway_run : ∃ (s s1 s2 s3 s4 : Engine 110#usize 27#usize 16386#usize),
    Http3.new 110#usize 27#usize 16386#usize exampleServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
    Http3.handle s1 (.SendGoaway 0#u64) = ok (.Ok (), s2) ∧
    Rel serverConfig s2 (goawaySent serverConfig Http3Engine.Examples.negotiated false) ∧
    Http3.handle s2 (.Drain 3#u64 1#u64) = ok (.Ok (), s3) ∧
    Http3.handle s3 .GracefulClose = ok (.Ok (), s4) ∧
    Rel serverConfig s4
      (Http3Engine.connectionError (goawayDrained serverConfig Http3Engine.Examples.negotiated false) .noError) := by
  obtain ⟨s, hs⟩ := example_server_new
  obtain ⟨s1, s2, s3, s4, t, _, h2, rel2, h3, _, h4, rel4, _⟩ := goaway_run exampleServerConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl s hs
  have hd : decide (Http3Engine.DecoderRequired serverConfig) = false := by decide
  rw [hd] at rel2 rel4
  exact ⟨s, s1, s2, s3, s4, hs, t, h2, rel2, h3, h4, rel4⟩

/-- The table server (a dynamic table of 34 octets) owes a Stream
Cancellation for the rejected request. -/
theorem example_table_goaway_run : ∃ (s s1 s2 s3 s4 : Engine 110#usize 27#usize 16386#usize),
    Http3.new 110#usize 27#usize 16386#usize exampleTableServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
    Http3.handle s1 (.SendGoaway 0#u64) = ok (.Ok (), s2) ∧
    Rel tableServerConfig s2 (goawaySent tableServerConfig Http3Engine.Examples.negotiated true) ∧
    (goawaySent tableServerConfig Http3Engine.Examples.negotiated true).qpack.feedback = [(.streamCancel 0, 0)] ∧
    Http3.handle s2 (.Drain 3#u64 1#u64) = ok (.Ok (), s3) ∧
    Http3.handle s3 .GracefulClose = ok (.Ok (), s4) ∧
    Rel tableServerConfig s4
      (Http3Engine.connectionError (goawayDrained tableServerConfig Http3Engine.Examples.negotiated true)
        .noError) := by
  obtain ⟨s, hs⟩ := example_table_server_new
  obtain ⟨s1, s2, s3, s4, t, _, h2, rel2, h3, _, h4, rel4, _⟩ := goaway_run exampleTableServerConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl s hs
  have hd : decide (Http3Engine.DecoderRequired tableServerConfig) = true := by decide
  rw [hd] at rel2 rel4
  exact ⟨s, s1, s2, s3, s4, hs, t, h2, rel2, (goaway_sent_facts _ _ true).2.2.2.2.2.1, h3, h4, rel4⟩

#print axioms goaway_run
#print axioms example_goaway_run
#print axioms example_table_goaway_run

end Http3EngineRefines
