import TlsTrace.Decode

namespace TlsTrace
open Tls

abbrev Progress := HandshakeProgress

instance (s : Progress) : Decidable s.serverFinished := by
  unfold HandshakeProgress.serverFinished
  infer_instance

/-- Checked transition for the main handshake with a certificate or a PSK,
after at most one HelloRetryRequest, with server-requested client
certificates, tickets and key updates. Post-handshake client authentication
and early data are not covered. Returning a successor also supplies the
protocol transition evidence. -/
def advance (s : Progress) : (e : HandshakeEvent) → Option { t : Progress // s.Next e t }
  | ⟨false, .clientHello ch⟩ =>
    if h : s.stage = .clientHello then
      some ⟨_, .clientHello s ch (decide (HasExt ch.exts ExtType.postHandshakeAuth))
        h (by simp)⟩
    else none
  | ⟨true, .serverHello sh⟩ =>
    if h : s.stage = .serverHello ∧ sh.random ≠ helloRetryRequestRandom then
      some ⟨_, .serverHello s sh (decide (HasExt sh.exts ExtType.preSharedKey))
        h.1 h.2 (by simp)⟩
    else if h : s.stage = .serverHello ∧ s.retried = false ∧
        sh.random = helloRetryRequestRandom then
      some ⟨_, .retry s sh h.1 h.2.1 h.2.2⟩
    else none
  | ⟨true, .certificateRequest cr⟩ =>
    if h : s.stage = .certificateOrRequest then some ⟨_, .request s cr h⟩ else none
  | ⟨false, .certificate c⟩ =>
    if h : s.stage = .clientCertificate then some ⟨_, .clientCertificate s c h⟩ else none
  | ⟨false, .certificateVerify cv⟩ =>
    if h : s.stage = .clientVerify then some ⟨_, .clientVerify s cv h⟩ else none
  | ⟨true, .keyUpdate r⟩ =>
    if h : s.serverFinished then some ⟨_, .serverKeyUpdate s r h⟩ else none
  | ⟨false, .keyUpdate r⟩ =>
    match hp : s.post with
    | .idle outstanding =>
      if h : s.stage = .connected then some ⟨_, .clientKeyUpdate s r outstanding h hp⟩
      else none
    | _ => none
  | ⟨true, .encryptedExtensions es⟩ =>
    if h : s.stage = .encryptedExtensions then
      some ⟨_, .encryptedExtensions s es (decide (HasExt es ExtType.earlyData))
        h (by simp)⟩
    else none
  | ⟨true, .certificate cert⟩ =>
    if h : s.stage = .certificateOrRequest ∨ s.stage = .serverCertificate then
      some ⟨_, .serverCertificate s cert h⟩
    else none
  | ⟨true, .certificateVerify cert⟩ =>
    if h : s.stage = .serverVerify then some ⟨_, .serverVerify s cert h⟩ else none
  | ⟨true, .finished v⟩ =>
    if h : s.stage = .serverFinished then some ⟨_, .serverFinished s v h⟩ else none
  | ⟨false, .finished v⟩ =>
    if h : s.stage = .clientFinished then some ⟨_, .clientFinished s v h⟩ else none
  | ⟨true, .newSessionTicket t⟩ =>
    if h : s.stage = .connected ∨ (s.serverFinished ∧ s.certRequested = false) then
      some ⟨_, .ticket s t h⟩
    else none
  | _ => none

def replay (s : Progress) : List HandshakeEvent → Option Progress
  | [] => some s
  | e :: rest => (advance s e).bind fun t => replay t.val rest

theorem replay.sound {s t : Progress} {prior es : List HandshakeEvent}
    (valid : HandshakeHistory prior s) (h : replay s es = some t) :
    HandshakeHistory (prior ++ es) t := by
  induction es generalizing s prior with
  | nil =>
    simp [replay] at h
    simpa [h] using valid
  | cons e rest ih =>
    unfold replay at h
    cases step : advance s e with
    | none => simp [step] at h
    | some next =>
      have ext := HandshakeHistory.step prior s next.val e valid next.property
      have done := ih ext (by simpa [step] using h)
      simpa [List.append_assoc] using done

def HandshakeOk (es : List HandshakeEvent) : Prop :=
  ((replay {} es).map (·.stage)) = some .connected

instance (es : List HandshakeEvent) : Decidable (HandshakeOk es) := by
  unfold HandshakeOk
  infer_instance

theorem HandshakeOk.sound {es : List HandshakeEvent} (h : HandshakeOk es) :
    ∃ s, HandshakeHistory es s ∧ s.stage = .connected := by
  unfold HandshakeOk at h
  cases out : replay {} es with
  | none => simp [out] at h
  | some s =>
    exact ⟨s, by simpa using replay.sound .start out, by simpa [out] using h⟩

end TlsTrace
