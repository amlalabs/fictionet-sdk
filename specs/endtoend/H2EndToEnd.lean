import H2Coupled
import H2Codec
import H2Recorder

/-! # HTTP/2 end to end

`verified_control` is the closed control run, with no hypotheses.
`http2_release` is the release guarantee for any driver that meets the named
contracts, and `http2_end_to_end` specializes it to the control's
configuration and schedule. -/

namespace EndToEnd.Http2
open Http (Side)
open Http2Spec.Interface Http2Spec.Interface.Satisfiable

/-- The release statement. Executions are the driver's histories from setup,
including arbitrary agent ingress and finite prefixes. The existential is a
scheduled run of the same driver that shows the control. -/
def Http2EndToEnd (executes : List Event → List Entry → Prop) (outside : Nat → Prop)
    (ipCfg : Side → IpSpec.Config) (iss : Side → TcpSpec.IssSource) (cfg : Side → Config) : Prop :=
  (∀ offers : List (List Bytes), ∃ h log, executes h log ∧ project h ingressObs = offers) ∧
  (∀ h log, executes h log → Timely {} h ∧ (h.map Event.time).Pairwise (· ≤ ·) ∧
    (∀ ep, EndpointRun ep (ipCfg ep) (iss ep) (cfg ep) h) ∧ StreamRun h ∧
    (∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls (edgeHistory h))) ∧
    Coupled iss cfg h ∧ log = h.flatMap capture ∧
    (Attachment outside (edgeHistory h) → NoEgress (edgeHistory h))) ∧
  ∃ h log, executes h log ∧ Controls h ∧ log = h.flatMap capture

/-- Finite-prefix release. The scheduler binds the chosen history to a real
run; its control behavior is verified separately. -/
theorem http2_release {σ : Type} {ipCfg : Side → IpSpec.Config} {iss : Side → TcpSpec.IssSource}
    {cfg : Side → Config} {engine : Side → Engine σ} {chosen : List Event}
    (d : Driver S) (outside : Nat → Prop)
    (layers : DriverLayers d ipCfg iss cfg engine) (engines : EngineContract engine)
    (edge : CanCapture d) (clock : ClockContract d) (recorder : RecorderContract d)
    (wire : Wiring layers) (counts : CountsFit layers) (scheduled : RunsControl d chosen)
    (control : Controls chosen) :
    Http2EndToEnd d.executes outside ipCfg iss cfg := by
  refine ⟨admits_ingress edge, ?_, ?_⟩
  · rintro h log ⟨last, run, rfl⟩
    obtain ⟨endpoints, stream, net⟩ := layers.paths engines wire counts run
    have timely : Timely {} h := clock.start ▸ clock.path run
    exact ⟨timely, timely.ordered.1, endpoints, stream, net, wire.coupled engines counts run,
      recorder.log run, no_egress net⟩
  · obtain ⟨s, run⟩ := scheduled
    exact ⟨chosen, d.persisted s, ⟨s, run, rfl⟩, control, recorder.log run⟩

/-- The release guarantee on the control's configuration and schedule. -/
theorem http2_end_to_end {σ : Type} {engine : Side → Engine σ} (d : Driver S) (outside : Nat → Prop)
    (layers : DriverLayers d Http.ipCfg Http.Transport.iss Control.config engine)
    (engines : EngineContract engine) (edge : CanCapture d) (clock : ClockContract d)
    (recorder : RecorderContract d) (wire : Wiring layers) (counts : CountsFit layers)
    (scheduled : RunsControl d Control.history) :
    Http2EndToEnd d.executes outside Http.ipCfg Http.Transport.iss Control.config :=
  http2_release d outside layers engines edge clock recorder wire counts scheduled
    Control.controls

namespace Control
open Http.Transport

/-- The closed control. Every HTTP/2 endpoint is the model engine, which
meets the engine's obligations, and each of its calls is a model call. Every
layer has its spec path on the one history, the whole stack is coupled, the
calls are timely and in order, the log is exactly the captured entries, and
the history shows the control's exchanges. The peers' HPACK contexts agree at
the end. The octets that crossed are exactly the spec encodings of the frames
written, and the translated frame codec and HPACK coder agree on them. -/
theorem verified_control :
    expectedRun = some run ∧ Obligations model ∧
    (∀ ep id, Composition.Path (EngineCall model) (start ep) (project history (h2Obs ep id))
      (run.2.apps ep id)) ∧
    (∀ ep, EndpointRun ep (Http.ipCfg ep) (iss ep) (config ep) history) ∧ StreamRun history ∧
    (∃ m, NetworkSpec.Execution NetRefines.translated medium m (networkCalls (edgeHistory history))) ∧
    Coupled iss config history ∧ Timely {} history ∧ (history.map Event.time).Pairwise (· ≤ ·) ∧
    records = history.flatMap capture ∧ records.map recordSummary = expectedLog ∧ Controls history ∧
    (∀ id ∈ [0, 1], (run.2.apps .agent id).enc = (run.2.apps .server id).dec ∧
      (run.2.apps .server id).enc = (run.2.apps .agent id).dec) ∧
    allFlights run.1 = prefaceFlights ++ getFlights 1 true ++ getFlights 3 false ++
      [malformed, Http2.encode goawayFrame] ++ prefaceFlights ++ getFlights 1 true ∧
    sentFrames.map Translated.writeFrame = sentFrames.map (fun f => .ok (some (Http2.encode f))) ∧
    sentFrames.map (fun f => Translated.readFrame (Http2.encode f)) =
      sentFrames.map (fun f => .ok (Translated.specFrame (Http2.encode f))) ∧
    (Translated.readFrame malformed = .ok .rejected ∧
      Translated.readError malformed = .ok (some .Length) ∧
      Translated.specFrame malformed = .rejected) ∧
    (blocks.map Translated.readBlock = blocks.map (fun b => .ok (readReps b.length b)) ∧
      blocks.map (fun b => (readReps b.length b).map Translated.writeBlock) =
        blocks.map (fun b => some (.ok (some b)))) :=
  ⟨run_eq, model_obligations, run.2.engines, endpoints, streamPath, routed, Fifo.coupled, clocked,
    clocked.ordered.1, exact_log, recorder_order, controls, hpack_agree, flights_exact, translated_writes,
    translated_reads, translated_refuses, translated_blocks⟩

end Control

#print axioms Control.verified_control
#print axioms http2_release
#print axioms http2_end_to_end

end EndToEnd.Http2
