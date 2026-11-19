import TlsFinished
import TlsTicketExample
import TlsEnvironmentExample

/-! # A server Finished meets `LabeledRun.finishedEventOk`

`ticketRun` (TlsTicketExample) is a PSK-only server: at step 3 it sends its
Finished under the handshake key. `finishedEnvironment` is the example
environment with the engine's hash functions and PSK knowledge
(`engineEnvironment`) and, as its server handshake traffic secret, the one
the server holds before that step. `LabeledRun.finishedEventOk` then gives a
Finished context bound to the log and checks the Finished against it.
-/

namespace TlsEngine

/-- A step asked to send a Finished logs it alone. -/
theorem StepL.finished_events {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {v : Bytes} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c (.send (.finished v)) d effects obs) :
    obsEvents obs = [messageEvent cfg.side (.finished v)] := by
  cases step with
  | send => exact committed_events _ _ _ _ _

namespace HandshakeExample

noncomputable section

/-- The example environment for `ticketRun`: the engine's hash functions and
PSK knowledge, and the server handshake traffic secret the server holds when
it sends its Finished (section 7.1 derives it; the protocol takes it as an
input). -/
def finishedEnvironment : Tls.HandshakeEnvironment :=
  { engineEnvironment ticketCodec crypto pskConfig ticketSupported.records exampleBase with
    keys := ⟨[], pskExtended.serverHandshakeSecret, fun _ => []⟩ }

theorem finishedEnvironment_agrees :
    EngineEnvironment ticketCodec crypto pskConfig finishedEnvironment :=
  ⟨rfl, rfl, rfl, rfl, engineEnvironment_clientPskHash (w := ticketCodec) (k := crypto)
    (services := ticketSupported.records) (base := exampleBase), rfl⟩

/-- The hypotheses of `LabeledRun.finishedEventOk` are met, and its
conclusion holds in `finishedEnvironment`: in a labeling of `ticketRun`, the
log after step 3 holds the server's own Finished, before the main handshake
is complete, and step 3 logged it. -/
theorem ticketRun_finishedEventOk :
    ∃ r : LabeledRun ticketCodec crypto pskConfig, r.toRun = ticketRun ∧
      ∃ i : Nat, (hist (r.trace 4))[i]? =
          some (⟨true, .finished finishedBytes⟩ : Tls.HandshakeEvent) ∧
        ¬ Tls.MainComplete ((hist (r.trace 4)).take i) ∧
        (hist (r.trace 3)).length ≤ i ∧ i < (hist (r.trace 4)).length ∧
        baseHandshakeKey finishedEnvironment.keys pskConfig.side =
          handshakeSecretOf (r.states 3) pskConfig.side ∧
        ∃ ctx, (Tls.HandshakeReceiver.finished ctx).Bound finishedEnvironment
            ((hist (r.trace 4)).take i) true ∧ Tls.FinishedOk ctx finishedBytes := by
  obtain ⟨r, hr⟩ := ticketRun.labeled
  have own : fromServerOf pskConfig = true := by
    simp [fromServerOf, pskConfig, serverConfig]
  have input : r.inputs 3 = .send (.finished finishedBytes) := congrArg (fun x => x.inputs 3) hr
  have states3 : r.states 3 = pskExtended := congrArg (fun x => x.states 3) hr
  have step := r.labeled 3
  rw [input] at step
  have events := step.finished_events
  have succ : hist (r.trace 4) = hist (r.trace 3) ++ obsEvents (r.labels 3) := by
    rw [r.trace_succ, hist_pushAll]
  have at_ : (hist (r.trace 4))[(hist (r.trace 3)).length]? =
      some ⟨fromServerOf pskConfig, .finished finishedBytes⟩ := by
    rw [succ, events, List.getElem?_append_right (Nat.le_refl _)]
    simp [messageEvent, fromServerOf]
  have take3 : (hist (r.trace 4)).take (hist (r.trace 3)).length = hist (r.trace 3) := by
    rw [succ, List.take_left' rfl]
  have main : ¬ Tls.MainComplete ((hist (r.trace 4)).take (hist (r.trace 3)).length) := by
    rw [take3]
    obtain ⟨failed, _, _, phase, _⟩ := pskExtendedIs
    have hh := r.historyProgress 3 (by rw [states3]; exact failed)
    intro done
    have conn := (stageOf_connected _).mp (hh.mainComplete_iff.mp done)
    rw [states3, phase] at conn
    cases conn
  have last : (hist (r.trace 3)).length < (hist (r.trace 4)).length := by
    rw [succ, events]
    simp
  have key : baseHandshakeKey finishedEnvironment.keys pskConfig.side =
      handshakeSecretOf (r.states 3) pskConfig.side := by
    rw [states3]
    simp [baseHandshakeKey, handshakeSecretOf, finishedEnvironment, pskConfig, serverConfig]
  obtain ⟨m, _, le, lt, all⟩ := r.finishedEventOk at_ main
  have m3 : m = 3 := r.logStep_unique le lt (Nat.le_refl _) last
  subst m3
  obtain ⟨ctx, bound, ok⟩ := all finishedEnvironment finishedEnvironment_agrees key
  rw [own] at at_ bound
  exact ⟨r, hr, _, at_, main, Nat.le_refl _, last, key, ctx, bound, ok⟩

#print axioms ticketRun_finishedEventOk

end

end HandshakeExample

end TlsEngine
