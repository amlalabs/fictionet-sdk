import Http3EngineRefines.Supported

/-! # Witness runs: a server stops reading a request, then rejects it

From the engine `new` returns, a server opens its control stream, takes the
client's request stream `0`, stops reading it (`StopReading`, RFC 9114
section 4.1.1: STOP_SENDING with H3_NO_ERROR) and then rejects it
(`CancelRequest` with H3_REQUEST_REJECTED, RFC 9114 sections 4.1.1 and 8).
Every event is taken by `handle`, and the engine's run is the spec's `Run`
from `initial` (`cancel_run`). Both accepting branches of
`live_stop_reading` and `live_cancel_request` are therefore reached.

STOP_SENDING with H3_NO_ERROR has wire alternatives (a reserved code, RFC
9114 section 8.1), so the spec has more than one successor; the steps are
taken by `handle_taken` with the successor the step theorem names.

The run is shown for two servers: `serverConfig`, which advertises no
dynamic table, and `tableServerConfig`, which advertises one, so stopping
reading owes a Stream Cancellation on the decoder stream (RFC 9204 section
4.4.2) and the rejection owes no second one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- After the server stopped reading request `0`; `d`: the dynamic table is
in use, so a Stream Cancellation is owed. -/
def readStopped (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) : Http3Engine.Connection :=
  stopped (serverOpened c n) 0 engineRequestRow d

/-- Then after it rejected the request. -/
def requestRejected (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) : Http3Engine.Connection :=
  rejected (readStopped c n d) 0 (stopRow engineRequestRow d) false

theorem engine_request_row : row engineRequestRow = requestRow := by
  simp [row, kind, requestRow, engineRequestRow]

/-- What stopping reading did: one STOP_SENDING with H3_NO_ERROR, the
receiving half closed, a Stream Cancellation owed exactly when the table is
in use, and nothing for the application. -/
theorem read_stopped_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    (readStopped c n d).lower = [.stop 0 .noError] ∧ (readStopped c n d).upper = [] ∧
    (readStopped c n d).streams 0 = some (row (stopRow engineRequestRow d)) ∧
    (row (stopRow engineRequestRow d)).receivingOpen = false ∧
    (row (stopRow engineRequestRow d)).sendingOpen = true ∧
    (readStopped c n d).qpack.feedback = (if d then [(.streamCancel 0, 0)] else []) ∧
    (readStopped c n d).closed = false ∧ (readStopped c n d).restartPending = none := by
  cases d <;>
    simp [readStopped, stopped, stoppedMid, oweFeedback, serverOpened, controlSent, controlOpened,
      Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit, stopRow, engineRequestRow, row]

/-- What rejecting did: RESET_STREAM with H3_REQUEST_REJECTED for the
sending half only (no second STOP_SENDING), one notice that the request was
cancelled and may be retried, the row closed and marked rejected, and no
second Stream Cancellation. -/
theorem request_rejected_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    (requestRejected c n d).lower = [.stop 0 .noError, .reset 0 .requestRejected] ∧
    (requestRejected c n d).upper = [.cancelled 0 .requestRejected true] ∧
    (requestRejected c n d).streams 0 = some (row (rejectRow (stopRow engineRequestRow d) false)) ∧
    (row (rejectRow (stopRow engineRequestRow d) false)).receivingOpen = false ∧
    (row (rejectRow (stopRow engineRequestRow d) false)).sendingOpen = false ∧
    (row (rejectRow (stopRow engineRequestRow d) false)).peerAskedRejected = true ∧
    (row (rejectRow (stopRow engineRequestRow d) false)).cancellationNotified = true ∧
    (requestRejected c n d).qpack.feedback = (if d then [(.streamCancel 0, 0)] else []) := by
  cases d <;>
    simp [requestRejected, rejected, rejected4, rejected3, rejected2, readStopped, stopped, stoppedMid,
      oweFeedback, serverOpened, controlSent, controlOpened, Http3Engine.initial, Http3Engine.putStream,
      Http3Engine.emit, stopRow, rejectRow, engineRequestRow, row]

theorem read_stopped_rest (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    Output.deferred (readStopped c n d) = (if d then 1 else 0) ∧
    (readStopped c n d).qpack.outstanding = [] := by
  cases d <;>
    simp [Output.deferred, readStopped, stopped, stoppedMid, oweFeedback, serverOpened, controlSent,
      controlOpened, Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit]

theorem request_rejected_rest (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (d : Bool) :
    Output.deferred (requestRejected c n d) = (if d then 1 else 0) ∧
    (requestRejected c n d).qpack.outstanding = [] := by
  cases d <;>
    simp [Output.deferred, requestRejected, rejected, rejected4, rejected3, rejected2, readStopped, stopped,
      stoppedMid, oweFeedback, serverOpened, controlSent, controlOpened, Http3Engine.initial,
      Http3Engine.putStream, Http3Engine.emit, stopRow, rejectRow, engineRequestRow]

theorem read_stopped_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (d : Bool)
    {cap : Output.Capacity} (floor : Output.Floor c cap) : Output.Bounded cap (readStopped c n d) := by
  obtain ⟨hl, hu, -⟩ := read_stopped_facts c n d
  obtain ⟨hd, ho⟩ := read_stopped_rest c n d
  have m : Output.mandatoryCharge [Http3Engine.Lower.stop 0 .noError] = 1 := rfl
  have ap : Output.applicationCharge [Http3Engine.Lower.stop 0 .noError] = 0 := rfl
  have fl := floor.1
  unfold Output.startupCharge at fl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl, ap]; exact Nat.zero_le _
  · rw [hl, m, hd]; split <;> omega
  · rw [hu]; simp
  · rw [ho]; simp [Http3Engine.outstandingStorage]
  · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
  · rw [hu]; simp

theorem request_rejected_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (d : Bool)
    {cap : Output.Capacity} (floor : Output.Floor c cap) : Output.Bounded cap (requestRejected c n d) := by
  obtain ⟨hl, hu, -⟩ := request_rejected_facts c n d
  obtain ⟨hd, ho⟩ := request_rejected_rest c n d
  have m : Output.mandatoryCharge [Http3Engine.Lower.stop 0 .noError, .reset 0 .requestRejected] = 2 := rfl
  have ap : Output.applicationCharge [Http3Engine.Lower.stop 0 .noError, .reset 0 .requestRejected] = 0 := rfl
  have up : ([Http3Engine.Upper.cancelled 0 .requestRejected true].map Output.upper).sum = 1 := rfl
  have fl := floor.1
  have fu := floor.2.1
  have fi := floor.2.2.1
  unfold Output.startupCharge at fl
  unfold Output.receiveCharge at fu
  unfold Output.receiveItems at fi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl, ap]; exact Nat.zero_le _
  · rw [hl, m, hd]; split <;> omega
  · rw [hu, up]; omega
  · rw [ho]; simp [Http3Engine.outstandingStorage]
  · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
  · rw [hu]; simp; omega

/-- The server run up to the client's request stream `0`: `new`, the control
stream, and the request stream. Every event is taken by `handle`, the engine
is related to `serverOpened`, and the run is the spec's `Run`. -/
theorem server_open_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s1, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧ Rel c s1 (serverOpened c n) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0] (serverOpened c n) ∧
      100 ≤ c.maxBidirectional ∧ s1.config = cfg := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc n setup attempted accepted remembered
  rw [started] at ho
  simp only [ok.injEq] at ho
  subst ho
  obtain ⟨_, _, _, scalar⟩ := hs
  obtain ⟨_, s4, _, _, _, t4, cfg4, rel4, run4⟩ := control_run hc n setup attempted accepted remembered s started 3#u64
    (by simp [server]) (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
  have q4 := quiet_sent c n 3
  have qo : Quiet (serverOpened c n) := quiet_put q4 0 requestRow
  have credit0 : Http3Engine.PeerOpenCredit c (controlSent c n 3) 0 := by
    simp [Http3Engine.PeerOpenCredit, Http3Engine.peerRowCount, Http3Engine.localStreamId, controlSent,
      controlOpened, server]
    exact Nat.lt_of_lt_of_le (by decide) (scalar.2.2.1 server).1
  have sto : Http3Engine.Step c (controlSent c n 3) (.peerOpen 0) (serverOpened c n) := by
    rw [← server_request_eq n server]
    exact peer_step q4 (by rw [server_request_eq n server]; exact qo.closed) (Or.inl server)
      (by simp [Http3Engine.ProviderPeerStream, Http3Engine.ProviderStreamId, Http3Engine.VarInt,
        Http3Spec.varintMax, Wire.Varint.max, server])
      (by simp [controlSent, controlOpened]) credit0
  have uno : ∀ a', Http3Engine.Step c (controlSent c n 3) (.peerOpen 0) a' → a' = serverOpened c n := by
    rw [← server_request_eq n server]; exact peer_unique q4 (by rw [server_request_eq n server]; exact qo)
  obtain ⟨so, hso, relo⟩ := take rel4 (ev := .PeerOpen 0#u64) rfl sto uno (fun _ => quiet_bounded qo _)
  exact ⟨so, takes_append t4 (.cons _ _ _ _ _ hso (.nil _)), relo, run_append run4 (.cons _ _ _ _ _ sto (.nil _)),
    (scalar.2.2.1 server).1, by rw [handle_config rel4 (ev := .PeerOpen 0#u64) rfl hso, cfg4]⟩

/-- The server stops reading request `0`, then rejects it. Every event is
taken by `handle`; each engine state is related to the named spec state; and
the whole run is the spec's `Run` from `initial`. -/
theorem cancel_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s1 s2 s3, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧ Rel c s1 (serverOpened c n) ∧
      Http3.handle s1 (.StopReading 0#u64) = ok (.Ok (), s2) ∧
      Rel c s2 (readStopped c n (decide (Http3Engine.DecoderRequired c))) ∧
      Http3.handle s2 (.CancelRequest 0#u64 .RequestRejected) = ok (.Ok (), s3) ∧
      Rel c s3 (requestRejected c n (decide (Http3Engine.DecoderRequired c))) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0, .stopReading 0,
          .cancelRequest 0 .requestRejected] (requestRejected c n (decide (Http3Engine.DecoderRequired c))) := by
  obtain ⟨so, t5, relo, run5, _⟩ := server_open_run hc n setup attempted accepted remembered server s started
  have qo : Quiet (serverOpened c n) := quiet_put (quiet_sent c n 3) 0 requestRow
  -- the server stops reading it
  have hs0 : (serverOpened c n).streams (0#u64).val = some (row engineRequestRow) := by
    rw [engine_request_row]; simp [serverOpened, Http3Engine.putStream]
  have ready1 : Http3Engine.InputReady c (serverOpened c n) (.stopReading (0#u64).val) := by
    simp [Http3Engine.InputReady, qo.restart]
  obtain ⟨t1, ch1, hp1, st1, chg1, cm1⟩ :=
    stop_reading_some relo qo.closed server 0#u64 hs0 rfl rfl ready1
  have hab1 : (so.config.decoder_required && !engineRequestRow.decoding_abandoned) =
      decide (Http3Engine.DecoderRequired c) := by
    rw [relo.config.decoder]; simp [engineRequestRow]
  rw [hab1] at st1 chg1 cm1
  obtain ⟨s2, h2, rel2⟩ := handle_taken (ev := .StopReading 0#u64) (e := .stopReading (0#u64).val)
    relo qo.closed rfl trivial ready1 hp1 chg1 cm1
    (read_stopped_bounded n _ relo.floor)
  -- then rejects it
  obtain ⟨_, _, hs2, _, _, _, closed2, restart2⟩ := read_stopped_facts c n (decide (Http3Engine.DecoderRequired c))
  have ready2 : Http3Engine.InputReady c (readStopped c n (decide (Http3Engine.DecoderRequired c)))
      (.cancelRequest (0#u64).val (error .RequestRejected)) := by
    simp [Http3Engine.InputReady, restart2]
  obtain ⟨t2, ch2, hp2, st2, chg2, cm2⟩ :=
    cancel_request_some rel2 closed2 server 0#u64 .RequestRejected rfl hs2 (by simp [stopRow, engineRequestRow, kind])
      ready2
  have hab2 : (s2.config.decoder_required && !(stopRow engineRequestRow (decide (Http3Engine.DecoderRequired c))).decoding_abandoned) =
      false := by
    rw [rel2.config.decoder]; simp [stopRow, engineRequestRow]
  rw [hab2] at st2 chg2 cm2
  obtain ⟨s3, h3, rel3⟩ := handle_taken (ev := .CancelRequest 0#u64 .RequestRejected)
    (e := .cancelRequest (0#u64).val (error .RequestRejected)) rel2 closed2 rfl trivial ready2 hp2 chg2 cm2
    (request_rejected_bounded n _ rel2.floor)
  refine ⟨so, s2, s3, t5, relo, h2, rel2, h3, rel3, ?_⟩
  exact run_append run5 (.cons _ _ _ _ _ st1 (.cons _ _ _ _ _ st2 (.nil _)))

/-! ## Concrete engines -/

/-- The example server stops reading request `0` and rejects it. It
advertises no dynamic table, so nothing is owed on the decoder stream. -/
theorem example_cancel_run : ∃ (s s1 s2 s3 : Engine 110#usize 27#usize 16#usize),
    Http3.new 110#usize 27#usize 16#usize exampleServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
    Http3.handle s1 (.StopReading 0#u64) = ok (.Ok (), s2) ∧
    Rel serverConfig s2 (readStopped serverConfig Http3Engine.Examples.negotiated false) ∧
    Http3.handle s2 (.CancelRequest 0#u64 .RequestRejected) = ok (.Ok (), s3) ∧
    Rel serverConfig s3 (requestRejected serverConfig Http3Engine.Examples.negotiated false) := by
  obtain ⟨s, hs⟩ := example_server_new
  obtain ⟨s1, s2, s3, t, _, h2, rel2, h3, rel3, _⟩ := cancel_run exampleServerConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl s hs
  have hd : decide (Http3Engine.DecoderRequired serverConfig) = false := by decide
  rw [hd] at rel2 rel3
  exact ⟨s, s1, s2, s3, hs, t, h2, rel2, h3, rel3⟩

/-- An example server that advertises a dynamic table of 34 octets (RFC
9204 section 5: SETTINGS_QPACK_MAX_TABLE_CAPACITY, identifier 0x01). -/
def tableServerConfig : Http3Engine.Config :=
  { serverConfig with localSettings := [⟨1, 34⟩, ⟨6, 16384⟩] }

def exampleTableServerConfig : fictionet_engine_http3.Config :=
  { exampleServerConfig with decoder_required := true, table_capacity_bytes := 34#u64 }

theorem exampleTableServerConfig_rel : ConfigRel exampleTableServerConfig tableServerConfig where
  role := rfl
  decoder := by decide
  settings := rfl
  fieldMax := by decide
  maxBidirectional := rfl
  bidirectionalCredit := rfl
  maxUnidirectional := rfl
  unidirectionalCredit := rfl
  pushWait := rfl
  idleTimeout := rfl
  rememberedPushes := rfl
  unknownBytes := rfl
  localStreams := rfl
  idempotent := by
    simp [Http3Engine.Examples.config, tableServerConfig, serverConfig, exampleTableServerConfig,
      exampleServerConfig]
  table := by decide
  blocked := by decide

theorem example_table_server_new : ∃ s : Engine 110#usize 27#usize 16#usize,
    Http3.new 110#usize 27#usize 16#usize exampleTableServerConfig noSetup = ok (some s) := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := 110#usize) (LOWER := 27#usize) (UPPER := 16#usize)
    exampleTableServerConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered
  cases o with
  | some s => exact ⟨s, ho⟩
  | none =>
    exfalso
    apply hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ScalarValid, tableServerConfig, serverConfig, Http3Engine.Examples.config]
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨?_, ?_, ?_, by decide, by decide⟩
      · simp [Output.startupCharge, capacity, exampleTableServerConfig, exampleServerConfig, tableServerConfig]
      · simp only [Output.receiveCharge, capacity, exampleTableServerConfig, exampleServerConfig]
        decide
      · simp only [Output.receiveItems, capacity, exampleTableServerConfig, exampleServerConfig]
        decide
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩

/-- The table server stops reading request `0`: STOP_SENDING with
H3_NO_ERROR and a Stream Cancellation owed on the decoder stream (the
`abandon` branch, one more mandatory unit); then it rejects the request:
RESET_STREAM with H3_REQUEST_REJECTED, no second STOP_SENDING, one notice,
and no second Stream Cancellation. -/
theorem example_table_cancel_run : ∃ (s s1 s2 s3 : Engine 110#usize 27#usize 16#usize),
    Http3.new 110#usize 27#usize 16#usize exampleTableServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
    Http3.handle s1 (.StopReading 0#u64) = ok (.Ok (), s2) ∧
    Rel tableServerConfig s2 (readStopped tableServerConfig Http3Engine.Examples.negotiated true) ∧
    (readStopped tableServerConfig Http3Engine.Examples.negotiated true).qpack.feedback = [(.streamCancel 0, 0)] ∧
    Http3.handle s2 (.CancelRequest 0#u64 .RequestRejected) = ok (.Ok (), s3) ∧
    Rel tableServerConfig s3 (requestRejected tableServerConfig Http3Engine.Examples.negotiated true) := by
  obtain ⟨s, hs⟩ := example_table_server_new
  obtain ⟨s1, s2, s3, t, _, h2, rel2, h3, rel3, _⟩ := cancel_run exampleTableServerConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl s hs
  have hd : decide (Http3Engine.DecoderRequired tableServerConfig) = true := by decide
  rw [hd] at rel2 rel3
  exact ⟨s, s1, s2, s3, hs, t, h2, rel2, (read_stopped_facts _ _ true).2.2.2.2.2.1, h3, rel3⟩

#print axioms cancel_run
#print axioms example_cancel_run
#print axioms example_table_cancel_run

end Http3EngineRefines
