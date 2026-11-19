import TlsInvariant
import TlsHandshakeFraming

/-! # TLS endpoint: transcript storage is bounded (spec done check 1)

The handshake transcript is the one piece of state that grows with every
handshake message. RFC 8446 section 4 fixes the message order, so before the
connection is established each phase is passed at most once, apart from one
HelloRetryRequest, which replaces ClientHello1 by its `message_hash`
(section 4.4.1). After the handshake no message is added to it (sections
4.6 and 4.4.1). Each message is under `4 + 2^24` octets (section 4, a
24-bit length). So the transcript is at most twelve messages and one digest,
whatever the peer sends. The saved transcript through client Finished
(`initialTranscript`) and a post-handshake authentication transcript
(section 4.6.2: that transcript, the CertificateRequest, the Certificate and
the CertificateVerify) are bounded the same way.

`Phase.rank` orders the phases. Every message added to the transcript
raises the rank by at least one; the retry, which lowers it, first replaces
the transcript by a digest. -/

namespace TlsEngine

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- RFC 8446 section 4: the position of a phase in the handshake order. -/
def Phase.rank : Phase → Nat
  | .start => 0 | .retryHello => 1 | .answerHello => 2 | .encryptedExtensions => 3
  | .serverAuth => 4 | .serverCertificate => 5 | .serverVerify => 6 | .serverFinished => 7
  | .clientStart => 8 | .clientCertificate => 9 | .clientVerify => 10 | .clientFinished => 11
  | .connected => 12

/-- Section 4: one handshake message takes fewer octets than this. -/
def messageLimit : Nat := 4 + 2 ^ 24

/-- Section 4.4.1: `message_hash` is a four-octet header and a digest of at
most 48 octets (SHA-384, the longest TLS 1.3 hash). -/
def digestLimit : Nat := 4 + 48

/-- What the transcripts of a connection hold, by handshake rank. -/
def TranscriptBound (c : State) : Prop :=
  c.transcript.length ≤ c.phase.rank * messageLimit + digestLimit ∧
  c.initialTranscript.length ≤ 12 * messageLimit + digestLimit ∧
  (∀ r ∈ c.requests, (Tls.Body.certificateRequest r).enc.length < 2 ^ 24) ∧
  ∀ r, c.response = some r →
    r.transcript.length + (if r.awaitingVerify then messageLimit else 0) ≤ 15 * messageLimit + digestLimit

theorem HashAlg.length_le (h : HashAlg) : h.length ≤ 48 := by
  cases h <;> decide

theorem encode_length_lt (w : Codec) {m : Body} (valid : m.enc.length < 2 ^ 24) :
    (w.encode m).length < messageLimit := by
  rw [Codec.encode_length]
  unfold messageLimit
  omega

/-! ## The state components one committed message changes -/

def resetsTranscript (w : Codec) : Body → Prop
  | .serverHello sh => sh.random = w.retryRandom
  | _ => False

def skipsTranscript : Body → Prop
  | .newSessionTicket _ | .keyUpdate _ => True
  | _ => False

theorem applyMessage_transcript (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (keeps : ¬ resetsTranscript w m) :
    (applyMessage w k cfg c s m).transcript = c.transcript := by
  cases m <;>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] <;>
    (repeat' split) <;> first | rfl | simp_all [resetsTranscript]

theorem applyMessage_retry_transcript (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (sh : ServerHello) (retry : sh.random = w.retryRandom) :
    (applyMessage w k cfg c s (.serverHello sh)).transcript =
      w.messageHash (k.hash (((k.suite sh.cipherSuite).map SuiteInfo.hash).getD c.hash)
        c.transcript) := by
  simp [applyMessage, retry]

theorem commitMessage_transcript (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (phase : Phase) :
    (commitMessage w k cfg c s m phase).transcript =
      if c.phase = .connected ∨ skipsTranscript m then (applyMessage w k cfg c s m).transcript
      else (applyMessage w k cfg c s m).transcript ++ w.encode m := by
  unfold commitMessage
  cases m <;> simp [skipsTranscript, append] <;> split <;> rfl


/-- Section 4.4.1: only client Finished, before the connection is
established, saves the transcript through itself. -/
theorem applyMessage_initialTranscript (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) :
    (applyMessage w k cfg c s m).initialTranscript = c.initialTranscript ∨
      (c.phase ≠ .connected ∧ ∃ v, m = .finished v ∧
        (applyMessage w k cfg c s m).initialTranscript = c.transcript ++ w.encode m) := by
  cases m <;>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] <;>
    (repeat' split) <;> simp_all

theorem applyMessage_requests (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) :
    (applyMessage w k cfg c s m).requests ⊆ c.requests ∨
      ∃ req, m = .certificateRequest req ∧
        (applyMessage w k cfg c s m).requests = c.requests ++ [req] := by
  cases m <;>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] <;>
    (repeat' split) <;> simp_all [List.filter_subset_self]

/-- Section 4.6.2: a response transcript starts from the saved transcript,
one saved request and the Certificate, and later gains only the
CertificateVerify. -/
theorem applyMessage_response (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (r : AuthResponse)
    (found : (applyMessage w k cfg c s m).response = some r) :
    c.response = some r ∨
      (∃ req ∈ c.requests, ∃ cert, m = .certificate cert ∧
        r.transcript = c.initialTranscript ++ w.encode (.certificateRequest req) ++ w.encode m) ∨
      (∃ old cv, c.phase = .connected ∧ c.response = some old ∧ m = .certificateVerify cv ∧
        r.transcript = old.transcript ++ w.encode m ∧ r.awaitingVerify = false) := by
  cases m <;>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] at found <;>
    (repeat' split at found) <;> simp_all
  all_goals first
    | (obtain ⟨a, ha, rfl⟩ := found; exact Or.inr ⟨a, ha, rfl, rfl⟩)
    | (subst found; exact Or.inr ⟨_, List.mem_of_find?_eq_some ‹_›, rfl⟩)

/-! ## The handshake order raises the rank -/

/-- Section 4: an accepted message never lowers the rank, except the
retry; a message added to the transcript before the connection is
established raises it. -/
theorem rank_of_order {w : Codec} {c : State} {s : Side} {m : Body} {phase : Phase}
    (order : nextPhase w c s m = some phase) (kept : ¬ resetsTranscript w m) :
    c.phase.rank ≤ phase.rank ∧
      (c.phase ≠ .connected → ¬ skipsTranscript m → c.phase.rank + 1 ≤ phase.rank) := by
  cases hp : c.phase <;> cases s <;> cases m <;> simp only [nextPhase, hp] at order <;>
    (repeat' split at order) <;> (try cases order) <;> simp_all [Phase.rank, resetsTranscript, skipsTranscript]

/-- Section 4.1.4: a HelloRetryRequest answers the first ClientHello. -/
theorem retry_of_order {w : Codec} {c : State} {s : Side} {m : Body} {phase : Phase}
    (order : nextPhase w c s m = some phase) (reset : resetsTranscript w m) :
    phase = .retryHello ∧ c.phase = .answerHello := by
  cases hp : c.phase <;> cases s <;> cases m <;> simp only [nextPhase, hp] at order <;>
    (repeat' split at order) <;> (try cases order) <;> simp_all [resetsTranscript]

/-- Section 4.6.2: a post-handshake CertificateVerify needs a response
waiting for it. -/
theorem verify_of_order {w : Codec} {c : State} {s : Side} {cv : CertificateVerify}
    {phase : Phase} (order : nextPhase w c s (.certificateVerify cv) = some phase)
    (connected : c.phase = .connected) :
    ∃ old, c.response = some old ∧ old.awaitingVerify = true := by
  cases s <;> simp only [nextPhase, connected] at order <;> (repeat' split at order) <;>
    simp_all

theorem rank_le_eleven {p : Phase} (open_ : p ≠ .connected) : p.rank ≤ 11 := by
  cases p <;> simp_all [Phase.rank]

theorem messageHash_length (w : Codec) (digest : Bytes) :
    (w.messageHash digest).length = 4 + digest.length := by
  simp [Codec.messageHash, Tls.messageHash, Tls.handshakeG, Tls.u8, Tls.be]
  omega

/-! ## Preservation -/

/-- One accepted message, sent or received, keeps the bound. `valid` is the
section 4 length of the message; `digests` is the hash contract of
`RecordServicesOk`. -/
theorem TranscriptBound.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {phase : Phase} (digests : ∀ h bytes, (k.hash h bytes).length = h.length)
    (bound : TranscriptBound c) (order : nextPhase w c s m = some phase)
    (valid : m.enc.length < 2 ^ 24) : TranscriptBound (commitMessage w k cfg c s m phase) := by
  obtain ⟨transcript, initial, requests, responses⟩ := bound
  have message := encode_length_lt w valid
  have proj {α : Sort _} (f : State → α)
      (t : ∀ (u : State) (bytes : Bytes), f { u with transcript := bytes } = f u)
      (p : ∀ (u : State) (q : Phase) (b : Bool),
        f { u with phase := q, firstServerMessage := b } = f u) :
      f (commitMessage w k cfg c s m phase) = f (applyMessage w k cfg c s m) :=
    commitMessage_proj f t p w k cfg c s m phase
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [commitMessage_transcript, commitMessage_phase]
    by_cases reset : resetsTranscript w m
    · obtain ⟨retry, answering⟩ := retry_of_order order reset
      cases m <;> simp only [resetsTranscript] at reset
      rename_i sh
      have notSkip : ¬ (c.phase = .connected ∨ skipsTranscript (.serverHello sh)) := by
        simp [answering, skipsTranscript]
      rw [ite_eq_right notSkip, applyMessage_retry_transcript _ _ _ _ _ _ reset, List.length_append,
        messageHash_length, digests, retry]
      have := HashAlg.length_le (((k.suite sh.cipherSuite).map SuiteInfo.hash).getD c.hash)
      simp only [Phase.rank, digestLimit] at *
      have : (4 : Nat) ≤ messageLimit := by unfold messageLimit; omega
      omega
    · rw [applyMessage_transcript _ _ _ _ _ _ reset]
      obtain ⟨monotone, raises⟩ := rank_of_order order reset
      have grows := Nat.mul_le_mul_right messageLimit monotone
      split
      · omega
      · rename_i appended
        simp only [not_or] at appended
        have step := Nat.mul_le_mul_right messageLimit (raises appended.1 appended.2)
        rw [List.length_append]
        rw [Nat.add_mul, Nat.one_mul] at step
        omega
  · rw [proj State.initialTranscript (fun _ _ => rfl) (fun _ _ _ => rfl)]
    rcases applyMessage_initialTranscript w k cfg c s m with same | ⟨open_, _, _, saved⟩
    · rw [same]
      exact initial
    · rw [saved, List.length_append]
      have rank := Nat.mul_le_mul_right messageLimit (rank_le_eleven open_)
      omega
  · rw [proj State.requests (fun _ _ => rfl) (fun _ _ _ => rfl)]
    rcases applyMessage_requests w k cfg c s m with kept | ⟨req, rfl, added⟩
    · exact fun r member => requests r (kept member)
    · rw [added]
      intro r member
      rcases List.mem_append.mp member with old | new
      · exact requests r old
      · rw [List.mem_singleton.mp new]
        exact valid
  · rw [proj State.response (fun _ _ => rfl) (fun _ _ _ => rfl)]
    intro r found
    rcases applyMessage_response w k cfg c s m r found with same | ⟨req, saved, cert, rfl, started⟩ |
        ⟨old, cv, connected, previous, rfl, extended, verified⟩
    · exact responses r same
    · have request := encode_length_lt w (requests req saved)
      rw [started, List.length_append, List.length_append]
      split <;> omega
    · obtain ⟨waiting, waits, ready⟩ := verify_of_order order connected
      have same : waiting = old := by
        rw [previous] at waits
        exact (Option.some.inj waits).symm
      subst same
      have before := responses waiting previous
      simp only [ready, ite_true] at before
      rw [extended, verified, List.length_append]
      simp only [Bool.false_eq_true, ite_false]
      omega

theorem TranscriptBound.start (now : Nat) : TranscriptBound ({ nowMs := now } : State) := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, by simp, by simp⟩

theorem TranscriptBound.erase (c : State) : TranscriptBound (erase c) :=
  ⟨Nat.zero_le _, Nat.zero_le _, by simp [TlsEngine.erase], by simp [TlsEngine.erase]⟩

theorem TranscriptBound.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : TranscriptBound d := by
  rw [abort.erased]
  exact TranscriptBound.erase c

theorem TranscriptBound.same {c d : State} (same : SameButWrite c d) (bound : TranscriptBound c) :
    TranscriptBound d := by
  rw [same]
  exact bound

theorem TranscriptBound.bumpRead {cfg : Config} {c : State} (bound : TranscriptBound c) :
    TranscriptBound (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact bound

theorem TranscriptBound.receiveHandshake {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {m : Body} {rest : Bytes} {effects : List Effect}
    (digests : ∀ h bytes, (k.hash h bytes).length = h.length) (valid : m.enc.length < 2 ^ 24)
    (bound : TranscriptBound c) (received : ReceiveHandshake w k cfg c m rest d effects) :
    TranscriptBound d := by
  cases received
  rename_i order _ _
  exact bound.commit digests order valid

/-- A received message is valid (section 4) because the decoder's contract
says so. -/
theorem TranscriptBound.consume {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} {work : Nat} (framing : CodecFraming w)
    (digests : ∀ h bytes, (k.hash h bytes).length = h.length) (bound : TranscriptBound c)
    (consumed : Consume w k cfg c bytes d effects work) : TranscriptBound d := by
  induction consumed with
  | empty => exact bound
  | «prefix» => exact bound
  | message _ _ _ _ frame _ m _ _ _ _ decoded received _ ih =>
    exact ih (bound.receiveHandshake digests (framing.1 frame m [] decoded).2.2 received)
  | malformed _ _ _ _ _ _ _ _ abort => exact TranscriptBound.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact TranscriptBound.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact TranscriptBound.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact TranscriptBound.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact TranscriptBound.abort abort

theorem TranscriptBound.deliver {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {kind : UInt8} {bytes : Bytes} {effects : List Effect} (framing : CodecFraming w)
    (digests : ∀ h bytes, (k.hash h bytes).length = h.length) (bound : TranscriptBound c)
    (delivered : Deliver w k cfg c kind bytes d effects) : TranscriptBound d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact bound.consume framing digests consumed
  case fatal => exact TranscriptBound.erase c
  case rejected => exact TranscriptBound.abort (by assumption)
  case canceledRejected => exact TranscriptBound.abort (by assumption)
  all_goals exact bound

theorem TranscriptBound.receiveRecord {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {r : TLSPlaintext} {effects : List Effect} (framing : CodecFraming w)
    (digests : ∀ h bytes, (k.hash h bytes).length = h.length) (bound : TranscriptBound c)
    (received : ReceiveRecord w k cfg c r d effects) : TranscriptBound d := by
  cases received
  case plain =>
    rename_i delivered
    exact bound.deliver framing digests delivered
  case encrypted =>
    rename_i delivered
    exact (TranscriptBound.bumpRead (c := { c with earlySkipEnded := true }) bound).deliver
      framing digests delivered
  case ccs => exact bound
  case skip => exact bound
  all_goals exact TranscriptBound.abort (by assumption)

theorem TranscriptBound.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (digests : ∀ h bytes, (k.hash h bytes).length = h.length) (bound : TranscriptBound c)
    (flight : LocalFlight w k cfg c messages d effects) : TranscriptBound d := by
  induction flight with
  | last _ _ _ order _ _ valid => exact bound.commit digests order valid.2
  | more _ _ _ _ _ _ _ order _ _ valid _ ih => exact ih (bound.commit digests order valid.2)

theorem TranscriptBound.step {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {input : Input} {effects : List Effect} (framing : CodecFraming w)
    (digests : ∀ h bytes, (k.hash h bytes).length = h.length) (bound : TranscriptBound c)
    (step : Step w k cfg c input d effects) : TranscriptBound d := by
  cases step
  case receive =>
    rename_i received
    exact bound.receiveRecord framing digests received
  case send =>
    rename_i sent _ _ _ _ order _ _ valid chunks _ _ emit
    have same := chunks.same
    exact emit.preserve _ (fun _ _ h => h)
      ((bound.same same).commit digests ((nextPhase_same same _ _).trans order) valid.2)
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ _ emit
    have after := bound.localFlight digests flight
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) (after.same same)
  case application =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    exact bound.same record.same
  case earlyApplication =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := bound.same record.same
    exact after
  case close =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := bound.same record.same
    exact after
  case cancelClose =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := bound.same record.same
    exact after
  case cancel =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := bound.same record.same
    exact after
  case truncatedEnd => exact TranscriptBound.erase c
  case transportFailure => exact TranscriptBound.erase c
  case ignored => exact bound
  case share => exact bound
  case ccs => exact bound
  case cleanEnd => exact bound
  case tick => exact bound
  case exporter => exact bound
  case earlyExporter => exact bound
  case flush => exact bound
  all_goals exact TranscriptBound.abort (by assumption)

/-- Spec done check 1, the transcripts: for every input sequence, from the
peer or the local user, the handshake transcript holds at most twelve
messages and one `message_hash`, and the saved and post-handshake
transcripts are bounded the same way. -/
theorem reachable_transcript_bound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e) :
    e.connection.transcript.length ≤ 12 * messageLimit + digestLimit ∧
    e.connection.initialTranscript.length ≤ 12 * messageLimit + digestLimit ∧
    ∀ r, e.connection.response = some r → r.transcript.length ≤ 15 * messageLimit + digestLimit := by
  have framing : CodecFraming w := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have digests := (supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).hashLength
  have bound : TranscriptBound e.connection := by
    induction reach with
    | initial => exact TranscriptBound.start _
    | step _ transition ih =>
      cases transition
      case input =>
        exact ih.step framing digests ‹Step _ _ _ _ _ _ _›
      all_goals exact ih
  obtain ⟨transcript, initial, _, responses⟩ := bound
  have ranked : e.connection.phase.rank ≤ 12 := by cases e.connection.phase <;> decide
  have scaled := Nat.mul_le_mul_right messageLimit ranked
  refine ⟨by omega, initial, fun r found => ?_⟩
  have := responses r found
  split at this <;> omega

#print axioms reachable_transcript_bound

end

end TlsEngine
