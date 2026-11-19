import TlsRuntime

/-! # Decisions 11 and 12: when an endpoint reads a record

RFC 8446 sections 4.2.10, 4.4.4, 5.3 and 6.2. `ReadsRecords` closes three
windows. A server that holds a ClientHello and has not sent its reply reads
nothing, since both early-data skip rules of section 4.2.10 are named by the
reply. No endpoint reads while a record it sealed is still held, since a peer
record can require a fatal alert (section 6.2) that must leave after the
records sealed before it (section 5.3). In each window the record has no step
at all: it stays in the transport. -/

namespace TlsEngine

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- Every step on a `.record` input of an endpoint that is reading admits the
record under `ReadsRecords`. -/
theorem Step.record_reads {c d : State} {wire : Bytes} {effects : List Effect}
    (step : Step w k cfg c (.record wire) d effects)
    (running : c.failed = false) (reading : c.readClosed = false) : ReadsRecords cfg c := by
  cases step with
  | receive => assumption
  | malformedRecord => assumption
  | ignored _ stopped =>
    rcases stopped with h | h
    · rw [running] at h; cases h
    · rw [reading] at h; cases h

theorem StepL.record_reads {c d : State} {wire : Bytes} {effects : List Effect}
    {obs : List Obs} (step : StepL w k cfg c (.record wire) d effects obs)
    (running : c.failed = false) (reading : c.readClosed = false) : ReadsRecords cfg c := by
  cases step with
  | receive => assumption
  | malformedRecord => assumption
  | ignored _ stopped =>
    rcases stopped with h | h
    · rw [running] at h; cases h
    · rw [reading] at h; cases h

/-- Decision 11, RFC 8446 section 4.2.10: a server that owes its hello reply
has no step on a record. The record waits in the transport for the reply,
which names the skip rule. -/
theorem answerHello_no_read {c d : State} {wire : Bytes} {effects : List Effect}
    (server : cfg.side = .server) (owes : c.phase = .answerHello)
    (running : c.failed = false) (reading : c.readClosed = false) :
    ¬ Step w k cfg c (.record wire) d effects :=
  fun step => (step.record_reads running reading).2.1 ⟨server, owes⟩

theorem answerHello_no_readL {c d : State} {wire : Bytes} {effects : List Effect}
    {obs : List Obs} (server : cfg.side = .server) (owes : c.phase = .answerHello)
    (running : c.failed = false) (reading : c.readClosed = false) :
    ¬ StepL w k cfg c (.record wire) d effects obs :=
  fun step => (step.record_reads running reading).2.1 ⟨server, owes⟩

/-- Decision 12, RFC 8446 sections 5.3 and 6.2: an endpoint that holds a
record it sealed has no step on a peer record. -/
theorem held_no_read {c d : State} {wire : Bytes} {effects : List Effect}
    (held : c.outgoing ≠ []) (running : c.failed = false) (reading : c.readClosed = false) :
    ¬ Step w k cfg c (.record wire) d effects :=
  fun step => held (step.record_reads running reading).2.2

theorem held_no_readL {c d : State} {wire : Bytes} {effects : List Effect} {obs : List Obs}
    (held : c.outgoing ≠ []) (running : c.failed = false) (reading : c.readClosed = false) :
    ¬ StepL w k cfg c (.record wire) d effects obs :=
  fun step => held (step.record_reads running reading).2.2

end TlsEngine
