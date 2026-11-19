import TlsSentEvents
import TlsRetryExample

/-! # A client run that sends a KeyUpdate

The accepted client handshake of `HandshakeExample` reaches `connected` at
state 8. `keyUpdateRun` then sends KeyUpdate(update_not_requested) under
the client's application key (RFC 8446 section 4.6.3) and idles. It meets
the hypotheses of `LabeledRun.keyUpdateEventOk`.
-/

namespace TlsEngine

/-- A step asked to send a message logs that message alone. -/
theorem StepL.send_events {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {q : UInt8} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c (.send (.keyUpdate q)) d effects obs) :
    obsEvents obs = [messageEvent cfg.side (.keyUpdate q)] := by
  cases step with
  | send => exact committed_events _ _ _ _ _

namespace HandshakeExample

noncomputable section

/-- The client's KeyUpdate record: the first record under its application
key (the example's AEAD returns its input). -/
def keyUpdateWire : Bytes := recordBytes ⟨23, 0x0303, inner 22 (encode (.keyUpdate 0)) 0⟩

/-- The client after the record is written. -/
def keyUpdateBumped : State := bumpWrite config connected 22

/-- The client after its KeyUpdate. -/
def keyUpdated : State :=
  commitMessage codec crypto config keyUpdateBumped .client (.keyUpdate 0) .connected

def keyUpdateEffects : List Effect :=
  [.wire keyUpdateWire] ++ compatibilityEffects codec config connected [.keyUpdate 0] ++
    messageEffects codec crypto config connected .client (.keyUpdate 0)

theorem keyUpdateStep :
    Step codec crypto config connected (.send (.keyUpdate 0)) keyUpdated keyUpdateEffects := by
  have record : SendRecord codec crypto config connected 22 (encode (.keyUpdate 0))
      keyUpdateBumped keyUpdateWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk]
  have chunk : SendChunks codec crypto config connected (encode (.keyUpdate 0))
      keyUpdateBumped [.wire keyUpdateWire] := by
    simpa only [List.append_nil] using
      SendChunks.more connected keyUpdateBumped keyUpdateBumped (encode (.keyUpdate 0)) []
        keyUpdateWire [] (by decide +kernel) record (SendChunks.done keyUpdateBumped)
  exact Step.send connected keyUpdateBumped (.keyUpdate 0) .connected [.wire keyUpdateWire]
    (by rfl) (by rfl) (by rfl) (by rfl)
    (by simp +decide [handshakeChecks, messageChecks, Good])
    (by trivial) (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.keyUpdateG]) chunk chunk.one_record (by rfl) _ _ (Emit.all _ _)

theorem keyUpdatedTickets : keyUpdated.tickets = [] := by
  rw [keyUpdated,
    commitMessage_proj (fun s => s.tickets) (fun _ _ => rfl) (fun _ _ _ => rfl)]
  simp only [applyMessage]
  rfl

def keyUpdateStates : Nat → State
  | _ + 9 => keyUpdated
  | n => states n

def keyUpdateInputs : Nat → Input
  | 8 => .send (.keyUpdate 0)
  | n => inputs n

def keyUpdateEffectsAt : Nat → List Effect
  | 8 => keyUpdateEffects
  | n => effects n

/-- The accepted handshake, then a KeyUpdate. -/
def keyUpdateRun : Run codec crypto config where
  states := keyUpdateStates
  inputs := keyUpdateInputs
  effects := keyUpdateEffectsAt
  supported := supported
  initial := rfl
  step n := by
    match n with
    | 0 => exact acceptedRun.step 0
    | 1 => exact acceptedRun.step 1
    | 2 => exact acceptedRun.step 2
    | 3 => exact acceptedRun.step 3
    | 4 => exact acceptedRun.step 4
    | 5 => exact acceptedRun.step 5
    | 6 => exact acceptedRun.step 6
    | 7 => exact acceptedRun.step 7
    | 8 => exact keyUpdateStep
    | n + 9 =>
      have h := Step.tick (w := codec) (k := crypto) (cfg := config) keyUpdated 0
        (by set_option linter.unusedSimpArgs false in simp [keyUpdated, connected, afterFinished, afterVerify, afterCertificate, afterExtensions, afterServerHello, afterHello, shared, start, keyUpdateBumped, config, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, clockLimit])
      rwa [tick_idle keyUpdated _ keyUpdatedTickets] at h

#print axioms keyUpdateRun

/-- The hypotheses of `LabeledRun.keyUpdateEventOk` are met: in a labeling
of `keyUpdateRun`, the log after step 8 holds the client's own KeyUpdate. -/
theorem keyUpdateRun_keyUpdateEventOk :
    ∃ r : LabeledRun codec crypto config, r.toRun = keyUpdateRun ∧
      ∃ i : Nat, (hist (r.trace 9))[i]? =
          some (⟨fromServerOf config, .keyUpdate 0⟩ : Tls.HandshakeEvent) ∧
        ((0 : UInt8) = Tls.KeyUpdateRequest.updateNotRequested ∨
          (0 : UInt8) = Tls.KeyUpdateRequest.updateRequested) := by
  obtain ⟨r, hr⟩ := keyUpdateRun.labeled
  have input : r.inputs 8 = .send (.keyUpdate 0) := congrArg (fun x => x.inputs 8) hr
  have step := r.labeled 8
  rw [input] at step
  have events := step.send_events
  have at_ : (hist (r.trace 9))[(hist (r.trace 8)).length]? =
      some ⟨fromServerOf config, .keyUpdate 0⟩ := by
    rw [r.trace_succ, hist_pushAll, events, List.getElem?_append_right (Nat.le_refl _)]
    simp [messageEvent, fromServerOf, config]
  exact ⟨r, hr, _, at_, r.keyUpdateEventOk at_⟩

#print axioms keyUpdateRun_keyUpdateEventOk

end

end HandshakeExample

end TlsEngine
