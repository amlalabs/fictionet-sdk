import Http3EngineRefines.CancelRuns
import Http3EngineRefines.DecoderRuns

/-! # Witness run: owed decoder feedback, one instruction at a time

`feedback_run`: a server that advertises a dynamic table (so stopping
reading owes a Stream Cancellation, RFC 9204 section 4.4.2) opens its
control stream and takes the client's request stream `0`
(`server_open_run`). It asks for its decoder stream (`OpenQpack Decoder`),
the provider takes the request, the stream opens as `7` and the provider
takes its type. The server then stops reading request `0`: the Stream
Cancellation for `0` is owed while the decoder stream is open. The
application sends it (`Feedback (StreamCancel 0)`, `feedbackOne`): the
owed list empties and the instruction is queued on stream `7` after the
STOP_SENDING. Sending it again is refused as `Invalid` with the engine
unchanged: nothing is owed any more. Every event is taken through `handle`
from `new`, each engine state is related to the named spec state, and the
run is the spec's `Run` from `initial`. `example_feedback_run` runs it on
the example table server. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- Draining the one queued command. -/
def dropOne (a : Http3Engine.Connection) : Http3Engine.Connection :=
  { a with lower := a.lower.drop 1, upper := a.upper.drop 0 }

theorem drop_one_step {c : Http3Engine.Config} {a : Http3Engine.Connection} {x : Http3Engine.Lower}
    (hl : a.lower = [x]) (ctl : a.localControl ≠ none) :
    Http3Engine.Step c a (.drain 1 0) (dropOne a) :=
  Or.inr ⟨1, 0, rfl, by rw [hl]; simp, by simp, fun _ hn => absurd hn ctl, rfl⟩

theorem drop_one_unique {c : Http3Engine.Config} {a : Http3Engine.Connection} {x : Http3Engine.Lower}
    (hl : a.lower = [x]) (closed : (dropOne a).closed = false) :
    ∀ a', Http3Engine.Step c a (.drain 1 0) a' → a' = dropOne a := by
  apply step_unique
  · intro m hm
    cases hm
    rfl
  · intro added produced
    have := congrArg List.length produced
    simp [dropOne, hl] at this
  · intro _ _ h; cases h
  · intro l u h
    cases h
    rfl
  · exact closed

/-- The server asked for its decoder stream. -/
def serverAsked (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.requestCritical (serverOpened c n) .decoder

/-- The decoder stream opened as `7`: its type is queued. -/
def serverDecoder (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.flushFeedback (Http3Engine.startup c (dropOne (serverAsked c n)) .decoder 7)

/-- The server stopped reading request `0`: a Stream Cancellation is owed. -/
def decoderStopped (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  stopped (dropOne (serverDecoder c n)) 0 engineRequestRow true

/-- The application sent it on the decoder stream. -/
def cancelSent (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  sentOne (decoderStopped c n) 7#u64 0#u64 [0#u64]

theorem asked_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (serverAsked c n).lower = [.requestOpen ⟨0, 2, .uni⟩] ∧ (serverAsked c n).closed = false ∧
    (serverAsked c n).localControl = some 3 ∧ (serverAsked c n).opening = some ⟨0, 2, .uni⟩ ∧
    (serverAsked c n).upper = [] := by
  simp [serverAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest, Http3Engine.Critical.ticket,
    serverOpened, controlSent, controlOpened, Http3Engine.initial, Http3Engine.putStream]

theorem decoder_open_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (serverDecoder c n).lower = [.prefix 7 3] ∧ (serverDecoder c n).closed = false ∧
    (serverDecoder c n).localControl = some 3 ∧ (serverDecoder c n).upper = [] ∧
    (serverDecoder c n).localDecoder = some 7 := by
  simp [serverDecoder, dropOne, serverAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest,
    Http3Engine.Critical.ticket, Http3Engine.startup, Http3Engine.flushFeedback, serverOpened, controlSent,
    controlOpened, Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit]

theorem decoder_stopped_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (decoderStopped c n).lower = [.stop 0 .noError] ∧ (decoderStopped c n).upper = [] ∧
    (decoderStopped c n).closed = false ∧ (decoderStopped c n).restartPending = none ∧
    (decoderStopped c n).localDecoder = some (7#u64 : U64).val ∧
    (decoderStopped c n).qpack.feedback = [0#u64].map owed ∧
    Output.deferred (decoderStopped c n) = 1 ∧ (decoderStopped c n).qpack.outstanding = [] := by
  simp [decoderStopped, stopped, stoppedMid, oweFeedback, serverDecoder, dropOne, serverAsked,
    Http3Engine.requestCritical, Http3Engine.criticalRequest, Http3Engine.Critical.ticket, Http3Engine.startup,
    Http3Engine.flushFeedback, serverOpened, controlSent, controlOpened, Http3Engine.initial,
    Http3Engine.putStream, Http3Engine.emit, Output.deferred, owed]

theorem cancel_sent_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (cancelSent c n).lower = [.stop 0 .noError, .decoder 7 (.streamCancel 0)] ∧ (cancelSent c n).upper = [] ∧
    (cancelSent c n).closed = false ∧ (cancelSent c n).restartPending = none ∧
    (cancelSent c n).localDecoder = some (7#u64 : U64).val ∧
    (cancelSent c n).qpack.feedback = ([] : List U64).map owed ∧
    Output.deferred (cancelSent c n) = 0 ∧ (cancelSent c n).qpack.outstanding = [] := by
  obtain ⟨hl, hu, hc, hr, hd, hf, -, ho⟩ := decoder_stopped_facts c n
  have hdc : (decoderStopped c n).deferredControl = [] := by
    simp [decoderStopped, stopped, stoppedMid, oweFeedback, serverDecoder, dropOne, serverAsked,
      Http3Engine.requestCritical, Http3Engine.startup, Http3Engine.flushFeedback, serverOpened, controlSent,
      controlOpened, Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit]
  simp [cancelSent, sentOne, Http3Engine.emit, hl, hu, hc, hr, hd, ho, Output.deferred, hdc]

/-! ## The steps -/

theorem asked_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    Http3Engine.Step c (serverOpened c n) (.openQpack .decoder) (serverAsked c n) := by
  refine Or.inl ⟨(quiet_put (quiet_sent c n 3) 0 requestRow).closed, ?_, _, _,
    .core _ (.openQpack _ _ ⟨by decide, ?_, ?_, ?_, ?_⟩), Or.inl rfl,
    (close_quiet (asked_facts c n).2.1).symm⟩ <;>
    simp [Http3Engine.InputReady, serverOpened, controlSent, controlOpened, Http3Engine.initial,
      Http3Engine.putStream, Http3Engine.missingCritical]

theorem asked_unique (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    ∀ a', Http3Engine.Step c (serverOpened c n) (.openQpack .decoder) a' → a' = serverAsked c n := by
  apply step_unique
  · intro m hm; cases hm; rfl
  · apply plain_of
    intro out hout
    rw [(asked_facts c n).1] at hout
    simp only [List.mem_singleton] at hout
    subst hout; trivial
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · exact (asked_facts c n).2.1

theorem asked_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (serverAsked c n) := by
  obtain ⟨hl, -, -, -, hu⟩ := asked_facts c n
  have fl := floor.1
  unfold Output.startupCharge at fl
  have hd : Output.deferred (serverAsked c n) = 0 := by
    simp [Output.deferred, serverAsked, Http3Engine.requestCritical, serverOpened, controlSent, controlOpened,
      Http3Engine.initial, Http3Engine.putStream]
  have ho : (serverAsked c n).qpack.outstanding = [] := by
    simp [serverAsked, Http3Engine.requestCritical, serverOpened, controlSent, controlOpened,
      Http3Engine.initial, Http3Engine.putStream]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; simp [Output.applicationCharge, Admission.charge, Output.Mandatory]
  · rw [hl, hd]; simp [Output.mandatoryCharge, Admission.charge, Output.Mandatory, Output.lower]; omega
  · rw [hu]; simp
  · rw [ho]; simp [Http3Engine.outstandingStorage]
  · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
  · rw [hu]; simp

theorem decoder_opened_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server) :
    Http3Engine.Step c (dropOne (serverAsked c n)) (.opened ⟨0, 2, .uni⟩ 7) (serverDecoder c n) := by
  refine Or.inl ⟨(asked_facts c n).2.1, ?_, _, _,
    .core _ (.opened _ _ .decoder 7 ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_⟩), Or.inl rfl,
    (close_quiet (decoder_open_facts c n).2.1).symm⟩ <;>
    simp [Http3Engine.InputReady, dropOne, serverAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest,
      Http3Engine.Critical.ticket, serverOpened, controlSent, controlOpened, Http3Engine.initial,
      Http3Engine.putStream, Http3Engine.missingCritical, Http3Engine.VarInt, Http3Spec.varintMax,
      Wire.Varint.max, server]

theorem decoder_opened_unique {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    ∀ a', Http3Engine.Step c (dropOne (serverAsked c n)) (.opened ⟨0, 2, .uni⟩ 7) a' → a' = serverDecoder c n := by
  apply step_unique
  · intro m hm
    cases hm with
    | allocated _ _ _ _ application => simp at application
    | opened _ kind _ _ correlated _ _ _ =>
      cases kind with
      | control =>
        simp [dropOne, serverAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest,
          Http3Engine.Critical.ticket, serverOpened, controlSent, controlOpened, Http3Engine.initial,
          Http3Engine.putStream] at correlated
      | encoder =>
        simp [dropOne, serverAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest,
          Http3Engine.Critical.ticket, serverOpened, controlSent, controlOpened, Http3Engine.initial,
          Http3Engine.putStream] at correlated
      | decoder => rfl
  · intro added produced
    have hl : (dropOne (serverAsked c n)).lower = [] := by simp [dropOne, (asked_facts c n).1]
    rw [(decoder_open_facts c n).1, hl, List.nil_append] at produced
    subst produced
    intro out hout
    simp only [List.mem_singleton] at hout
    subst hout; simp [Plain]
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · exact (decoder_open_facts c n).2.1

theorem decoder_open_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (serverDecoder c n) := by
  obtain ⟨hl, -, -, hu, -⟩ := decoder_open_facts c n
  have fl := floor.1
  unfold Output.startupCharge at fl
  have hd : Output.deferred (serverDecoder c n) = 0 := by
    simp [Output.deferred, serverDecoder, dropOne, serverAsked, Http3Engine.requestCritical,
      Http3Engine.startup, Http3Engine.flushFeedback, serverOpened, controlSent, controlOpened,
      Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit]
  have ho : (serverDecoder c n).qpack.outstanding = [] := by
    simp [serverDecoder, dropOne, serverAsked, Http3Engine.requestCritical, Http3Engine.startup,
      Http3Engine.flushFeedback, serverOpened, controlSent, controlOpened, Http3Engine.initial,
      Http3Engine.putStream, Http3Engine.emit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; simp [Output.applicationCharge, Admission.charge, Output.Mandatory]
  · rw [hl, hd]; simp [Output.mandatoryCharge, Admission.charge, Output.Mandatory, Output.lower]; omega
  · rw [hu]; simp
  · rw [ho]; simp [Http3Engine.outstandingStorage]
  · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
  · rw [hu]; simp

theorem dropped_bounded {a : Http3Engine.Connection} {x : Http3Engine.Lower} (hl : a.lower = [x])
    (hu : a.upper = []) (hd : Output.deferred a = 0) (ho : a.qpack.outstanding = []) (cap : Output.Capacity) :
    Output.Bounded cap (dropOne a) := by
  have hd' : Output.deferred (dropOne a) = 0 := hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dropOne, hl, Output.applicationCharge, Admission.charge]
  · rw [hd']; simp [dropOne, hl, Output.mandatoryCharge, Admission.charge]
  · simp [dropOne, hu]
  · simp [dropOne, ho, Http3Engine.outstandingStorage]
  · simp [dropOne, hl, Output.applicationItems]
  · simp [dropOne, hu]

theorem decoder_stopped_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (decoderStopped c n) := by
  obtain ⟨hl, hu, -, -, -, -, hd, ho⟩ := decoder_stopped_facts c n
  have fl := floor.1
  unfold Output.startupCharge at fl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; simp [Output.applicationCharge, Admission.charge, Output.Mandatory]
  · have m : Output.mandatoryCharge [Http3Engine.Lower.stop 0 .noError] = 1 := rfl
    rw [hl, hd, m]; omega
  · rw [hu]; simp
  · rw [ho]; simp [Http3Engine.outstandingStorage]
  · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
  · rw [hu]; simp

theorem cancel_sent_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (cancelSent c n) := by
  obtain ⟨hl, hu, -, -, -, -, hd, ho⟩ := cancel_sent_facts c n
  have fl := floor.1
  unfold Output.startupCharge at fl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; simp [Output.applicationCharge, Admission.charge, Output.Mandatory]
  · have m : Output.mandatoryCharge [Http3Engine.Lower.stop 0 .noError, .decoder 7 (.streamCancel 0)] = 2 := rfl
    rw [hl, hd, m]; omega
  · rw [hu]; simp
  · rw [ho]; simp [Http3Engine.outstandingStorage]
  · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
  · rw [hu]; simp

/-! ## The run -/

/-- The feedback run (see the module header). -/
theorem feedback_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server) (table : decide (Http3Engine.DecoderRequired c) = true)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s1 s5 s6, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
      Takes s1 [.OpenQpack .Decoder, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 2#u64, .Uni⟩ 7#u64,
        .Drain 1#u64 0#u64, .StopReading 0#u64] s5 ∧
      Rel c s5 (decoderStopped c n) ∧ (decoderStopped c n).qpack.feedback = [(.streamCancel 0, 0)] ∧
      Http3.handle s5 (.Feedback (.StreamCancel 0#u64)) = ok (.Ok (), s6) ∧ Rel c s6 (cancelSent c n) ∧
      (cancelSent c n).lower = [.stop 0 .noError, .decoder 7 (.streamCancel 0)] ∧
      (cancelSent c n).qpack.feedback = [] ∧
      Http3.handle s6 (.Feedback (.StreamCancel 0#u64)) = ok (.Err .Invalid, s6) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0, .openQpack .decoder,
          .drain 1 0, .opened ⟨0, 2, .uni⟩ 7, .drain 1 0, .stopReading 0, .feedback (.streamCancel 0)]
        (cancelSent c n) := by
  obtain ⟨s1, t1, rel1, run1, _⟩ := server_open_run hc n setup attempted accepted remembered server s started
  -- the decoder stream is asked for, opens, and its type leaves
  obtain ⟨al, ac, actl, -, au⟩ := asked_facts c n
  have st2 := asked_step (c := c) n
  obtain ⟨s2, h2, rel2⟩ := take rel1 (ev := .OpenQpack .Decoder) rfl st2 (asked_unique c n)
    (fun fl => asked_bounded n fl)
  have st3 := drop_one_step (c := c) al (by rw [actl]; simp)
  obtain ⟨s3, h3, rel3⟩ := take rel2 (ev := .Drain 1#u64 0#u64) rfl st3
    (drop_one_unique al (by simpa [dropOne] using ac))
    (fun _ => dropped_bounded al au (by
      simp [Output.deferred, serverAsked, Http3Engine.requestCritical, serverOpened, controlSent,
        controlOpened, Http3Engine.initial, Http3Engine.putStream])
      (by simp [serverAsked, Http3Engine.requestCritical, serverOpened, controlSent, controlOpened,
        Http3Engine.initial, Http3Engine.putStream]) _)
  obtain ⟨dl, dc, dctl, du, -⟩ := decoder_open_facts c n
  have st4 := decoder_opened_step (c := c) n server
  obtain ⟨s4, h4, rel4⟩ := take rel3 (ev := .Opened ⟨0#u64, 2#u64, .Uni⟩ 7#u64) rfl st4
    (decoder_opened_unique n) (fun fl => decoder_open_bounded n fl)
  have st5 := drop_one_step (c := c) dl (by rw [dctl]; simp)
  obtain ⟨s4', h4', rel4'⟩ := take rel4 (ev := .Drain 1#u64 0#u64) rfl st5
    (drop_one_unique dl (by simpa [dropOne] using dc))
    (fun _ => dropped_bounded dl du (by
      simp [Output.deferred, serverDecoder, dropOne, serverAsked, Http3Engine.requestCritical,
        Http3Engine.startup, Http3Engine.flushFeedback, serverOpened, controlSent, controlOpened,
        Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit])
      (by simp [serverDecoder, dropOne, serverAsked, Http3Engine.requestCritical, Http3Engine.startup,
        Http3Engine.flushFeedback, serverOpened, controlSent, controlOpened, Http3Engine.initial,
        Http3Engine.putStream, Http3Engine.emit]) _)
  -- the server stops reading request 0: a Stream Cancellation is owed
  have closed4 : (dropOne (serverDecoder c n)).closed = false := by simpa [dropOne] using dc
  have hs0 : (dropOne (serverDecoder c n)).streams (0#u64).val = some (row engineRequestRow) := by
    rw [engine_request_row]
    simp [dropOne, serverDecoder, serverAsked, Http3Engine.requestCritical, Http3Engine.startup,
      Http3Engine.flushFeedback, serverOpened, controlSent, controlOpened, Http3Engine.initial,
      Http3Engine.putStream, Http3Engine.emit]
  have ready4 : Http3Engine.InputReady c (dropOne (serverDecoder c n)) (.stopReading (0#u64).val) := by
    simp [Http3Engine.InputReady, dropOne, serverDecoder, serverAsked, Http3Engine.requestCritical,
      Http3Engine.startup, Http3Engine.flushFeedback, serverOpened, controlSent, controlOpened,
      Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit]
  obtain ⟨t5, ch5, hp5, st6, chg5, cm5⟩ :=
    stop_reading_some rel4' closed4 server 0#u64 hs0 rfl rfl ready4
  have hab : (s4'.config.decoder_required && !engineRequestRow.decoding_abandoned) = true := by
    rw [rel4'.config.decoder]; simpa [engineRequestRow] using table
  rw [hab] at st6 chg5 cm5
  obtain ⟨s5, h5, rel5⟩ := handle_taken (ev := .StopReading 0#u64) (e := .stopReading (0#u64).val)
    rel4' closed4 rfl trivial ready4 hp5 chg5 cm5 (decoder_stopped_bounded n rel4'.floor)
  -- the application sends the owed Stream Cancellation
  obtain ⟨-, -, sc, sr, sd, sf, -, -⟩ := decoder_stopped_facts c n
  have ready5 : Http3Engine.InputReady c (decoderStopped c n)
      (.feedback (decoderInstr (.StreamCancel 0#u64))) := by
    simp [Http3Engine.InputReady, sr]
  have he := feedback_one_cancel (a := decoderStopped c n) (d := 7#u64) (x := 0#u64) (ids := [0#u64]) sd sf
    (by simp)
  have st7 := step_core rel5.toCore sc ready5
    (Http3Engine.CoreStep.feedbackOne _ _ (decoderInstr (.StreamCancel 0#u64)) he)
    (Or.inl (cancel_sent_facts c n).2.2.1)
  obtain ⟨o, ho, hpre, hto⟩ := live_feedback rel5 sc (.StreamCancel 0#u64) ready5
  cases o with
  | none => exact absurd ⟨_, st7⟩ hpre
  | some p =>
    obtain ⟨t6, ch6⟩ := p
    obtain ⟨a', ha', _, charge6, commit6⟩ := hto _ rfl
    have ha'' : a' = cancelSent c n := by
      have := ha'.symm.trans he
      simpa [cancelSent] using this
    subst ha''
    obtain ⟨s6, h6, rel6⟩ := handle_taken (ev := .Feedback (.StreamCancel 0#u64))
      (e := .feedback (decoderInstr (.StreamCancel 0#u64))) rel5 sc rfl trivial ready5 ho charge6 commit6
      (cancel_sent_bounded n rel5.floor)
    -- sending it again is refused: nothing is owed
    obtain ⟨cl, -, -, -, cd, cf, -, -⟩ := cancel_sent_facts c n
    have none_ : ¬ ∃ a', Http3Engine.Step c (cancelSent c n) (.feedback (.streamCancel 0)) a' :=
      no_step (fun a' hc => by
        cases hc with
        | feedbackOne _ _ valid =>
          have ab : Http3Engine.feedbackOne (cancelSent c n) (.streamCancel 0) = none :=
            feedback_one_absent (d := 7#u64) (x := 0#u64) cd cf (by simp)
          rw [ab] at valid
          cases valid) (by simp) (by simp)
    have refused := refused_no_step rel6 (ev := .Feedback (.StreamCancel 0#u64))
      (e := .feedback (.streamCancel 0)) rfl none_
    have hw : Output.world (.feedback (.streamCancel 0)) = true := rfl
    simp only [hw, ↓reduceIte] at refused
    refine ⟨s1, s5, s6, t1,
      .cons _ _ _ _ _ h2 (.cons _ _ _ _ _ h3 (.cons _ _ _ _ _ h4 (.cons _ _ _ _ _ h4'
        (.cons _ _ _ _ _ h5 (.nil _))))),
      rel5, by rw [sf]; rfl, h6, rel6, cl, cf, refused, ?_⟩
    exact run_append run1 (.cons _ _ _ _ _ st2 (.cons _ _ _ _ _ st3 (.cons _ _ _ _ _ st4
      (.cons _ _ _ _ _ st5 (.cons _ _ _ _ _ st6 (.cons _ _ _ _ _ st7 (.nil _)))))))

/-- The feedback run on the example table server. -/
theorem example_feedback_run : ∃ (s s1 s5 s6 : Engine 110#usize 27#usize 16#usize),
    Http3.new 110#usize 27#usize 16#usize exampleTableServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s1 ∧
    Takes s1 [.OpenQpack .Decoder, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 2#u64, .Uni⟩ 7#u64,
      .Drain 1#u64 0#u64, .StopReading 0#u64] s5 ∧
    Rel tableServerConfig s5 (decoderStopped tableServerConfig Http3Engine.Examples.negotiated) ∧
    Http3.handle s5 (.Feedback (.StreamCancel 0#u64)) = ok (.Ok (), s6) ∧
    Rel tableServerConfig s6 (cancelSent tableServerConfig Http3Engine.Examples.negotiated) ∧
    Http3.handle s6 (.Feedback (.StreamCancel 0#u64)) = ok (.Err .Invalid, s6) := by
  obtain ⟨s, hs⟩ := example_table_server_new
  obtain ⟨s1, s5, s6, t1, t5, rel5, _, h6, rel6, _, _, refused, _⟩ := feedback_run
    exampleTableServerConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl
    (by decide) s hs
  exact ⟨s, s1, s5, s6, hs, t1, t5, rel5, h6, rel6, refused⟩

#print axioms feedback_run
#print axioms example_feedback_run

end Http3EngineRefines
