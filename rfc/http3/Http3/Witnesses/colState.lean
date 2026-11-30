import Http3.Facts.Progress
import Http3.Witnesses.Fixtures
import HttpSemantics.Witnesses.Fixtures
import Qpack.Witnesses.Fixtures

section

namespace Http3Spec
/-! ## 10. Checks of the definitions against RFC text -/

/-- RFC 9114 Section 5.2 gives these maximum GOAWAY identifiers for the
two-stage shutdown example. The server value denotes a client bidirectional
stream, while the client value is the largest push ID. -/
example : maxGoawayId .server = 4611686018427387900 ∧
    maxGoawayId .client = 4611686018427387903 ∧
    isClientBidi (maxGoawayId .server) = true := by decide

/-- A response stream that ends cleanly before a final response requires
H3_MESSAGE_ERROR (§4.1, §4.1.2). -/
example : (messageFinish { role := .client } .response { phase := .header true } false
    .response []).must = [msgErr] := by decide +kernel

/-- A request stream at or above the server's own GOAWAY must be rejected (§5.2). -/
example : (step { role := .server, sentGoaway := some 8 } .fresh (.newBidi 8)).mustReject = true ∧
    (step { role := .server, sentGoaway := some 8 } .fresh (.newBidi 4)).mustReject = false := by
  decide +kernel

/-- A request whose DATA falls short of its Content-Length at the clean end requires
H3_MESSAGE_ERROR (§4.1.2). -/
example : (messageFinish { role := .server } .request
    { phase := .body, contentLength := some 10, clStrict := true, dataLen := 4 } false
    (fun m => .request 0 m false) []).must = [msgErr] := by decide +kernel

/-- A client receives, on a request stream, a PUSH_PROMISE whose push ID (5) is above its
MAX_PUSH_ID (0) and whose field list lacks :scheme and :path. H3_ID_ERROR is a required
connection error (§7.2.5), so resetting only the stream is not allowed (§8), while
closing the connection with either code is. -/
example :
    let v := step { role := .client, maxPushId := some 0 } (.response { phase := .body })
      (.frame ⟨0x05, [0x05]⟩ [(lit ":method", lit "GET")])
    v.must = [.conn .idError, msgErr] ∧ ¬ Allowed v (.streamError .messageError) ∧
      Allowed v (.connError .idError) ∧ Allowed v (.connError .messageError) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩ <;> simp (config := { decide := true }) [Allowed]
  exact Or.inr (Or.inl (Or.inl (by decide +kernel)))

/-- A header of size 76 exceeds the remembered advisory limit of 40; the new server
limit of 100 replaces that advice (§7.2.4.2, §4.2.2). -/
example :
    withinPeerFieldLimit
      ({ role := .client, zeroRttStored := some (some [⟨0x06, 40⟩]) } : SendState).peerSettings
      [(lit ":method", lit "GET"), (lit "a", lit "b")] = false ∧
    withinPeerFieldLimit
      ({ role := .client, zeroRttStored := some (some [⟨0x06, 40⟩]),
         peerSettingsReceived := some [⟨0x06, 100⟩] } : SendState).peerSettings
      [(lit ":method", lit "GET"), (lit "a", lit "b")] = true := by decide +kernel

/-- A general error can replace a critical-stream error, but cannot reduce its
connection scope (§8, §8.1). -/
example :
    let v := step { role := .client } (.control true) (.finish [])
    Allowed v (.connError .generalProtocolError) ∧
      ¬ Allowed v (.streamError .generalProtocolError) := by
  simp (config := { decide := true }) [Allowed, step, streamStep]

namespace Examples
example : InitialSendState fresh := by
  simp [InitialSendState, fresh]

example (final : SendState) : ¬ SendTransitions fresh missingSettingsRun final := by
  intro history
  cases history with
  | cons openedStep rest =>
    rcases openedStep with ⟨_, rfl⟩
    cases rest with
    | cons sent _ =>
      have firstSettings := sent.2.1.2.2.1 rfl
      cases firstSettings

/-- §7.2.4.2: a server whose current QPACK limits are below the remembered ones cannot
determine compatibility, and a SETTINGS frame that reduces one is a violation. -/
example : rememberedCompatible (some [⟨0x07, 4⟩]) {} = false ∧
    rememberedCompatible (some [⟨0x01, 64⟩]) { qpackMaxTableCapacity := 32 } = false ∧
    rememberedCompatible none {} = false ∧
    zeroRttSettingsViolation [⟨0x01, 64⟩] [⟨0x01, 32⟩] = true ∧
    zeroRttSettingsViolation [⟨0x07, 4⟩] [] = true := by decide

end Examples
end Http3Spec

end

section

set_option autoImplicit false
namespace Http3Spec.Properties.Progress
open Http3Spec
/-- The premises hold: the default client and the default server. -/
example : InitialSendState ({ role := .client } : SendState) ∧ Representable ({} : SettingsValues) ∧
    InitialSendState ({ role := .server } : SendState) := by
  refine ⟨Exchange.initial _, ⟨fun _ h => (by cases h), by decide, by decide⟩, Exchange.initial _⟩

end Http3Spec.Properties.Progress

end
