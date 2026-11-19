import TlsRuntime

/-! # Decisions 11, 12, 18 and 19: when an endpoint reads a record

RFC 8446 sections 4.2.10, 4.4.4, 5.3 and 6.2. `ReadsRecords` closes two
windows. An endpoint that owes a flight it can still send reads nothing
(`OwesFlight`): a client between the server's Finished and its own, and a
server between a ClientHello and its EncryptedExtensions, which name how the
next record is read (sections 4.4.4 and 4.2.10); a closed write side ends
the wait (section 6.1). No endpoint reads while a record it sealed is still held, since a peer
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

/-- Decisions 11, 18 and 19, RFC 8446 sections 4.4.4 and 4.2.10: an
endpoint that owes a flight it can still send has no step on a record. The
record waits in the transport for the flight, which says how it is read. -/
theorem owesFlight_no_read {c d : State} {wire : Bytes} {effects : List Effect}
    (owes : OwesFlight cfg c) (running : c.failed = false) (reading : c.readClosed = false) :
    ¬ Step w k cfg c (.record wire) d effects :=
  fun step => (step.record_reads running reading).1 owes

theorem owesFlight_no_readL {c d : State} {wire : Bytes} {effects : List Effect}
    {obs : List Obs} (owes : OwesFlight cfg c) (running : c.failed = false)
    (reading : c.readClosed = false) :
    ¬ StepL w k cfg c (.record wire) d effects obs :=
  fun step => (step.record_reads running reading).1 owes

/-- Decision 12, RFC 8446 sections 5.3 and 6.2: an endpoint that holds a
record it sealed has no step on a peer record. -/
theorem held_no_read {c d : State} {wire : Bytes} {effects : List Effect}
    (held : c.outgoing ≠ []) (running : c.failed = false) (reading : c.readClosed = false) :
    ¬ Step w k cfg c (.record wire) d effects :=
  fun step => held (step.record_reads running reading).2

theorem held_no_readL {c d : State} {wire : Bytes} {effects : List Effect} {obs : List Obs}
    (held : c.outgoing ≠ []) (running : c.failed = false) (reading : c.readClosed = false) :
    ¬ StepL w k cfg c (.record wire) d effects obs :=
  fun step => held (step.record_reads running reading).2

/-- RFC 8446 section 4.2.10, the rule after a ServerHello: a skippable
record within the budget that the handshake read key does not open is
skipped, and nothing else happens to it. -/
theorem ReceiveRecord.skipped_of_trial {c d : State} {r : TLSPlaintext} {info : SuiteInfo}
    {effects : List Effect} (skippable : Skippable cfg c r) (short : r.fragment.length ≤ 16640)
    (suite : k.suite c.suite = some info) (keyed : c.read.epoch ≠ .plaintext)
    (inRange : c.read.sequence < 2 ^ 64)
    (fails : k.aeadOpen c.suite (keyBytes w k c c.read info) (nonce w k c c.read info)
      (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none)
    (fits : c.earlySkipped + r.fragment.length ≤ cfg.earlySkipLimit)
    (step : ReceiveRecord w k cfg c r d effects) :
    d = { c with earlySkipped := c.earlySkipped + r.fragment.length } ∧ effects = [] := by
  have traffic : readTraffic cfg c = c.read := by simp [readTraffic, skippable.2.2.1]
  have outer : r.ctype = 23 := skippable.2.2.2.2.2.1
  cases step with
  | ccs _ ccs _ => rw [outer] at ccs; cases ccs
  | plain _ _ _ _ _ plain _ => rw [traffic] at plain; exact absurd plain keyed
  | encrypted _ _ info' clear _ _ _ _ _ suite' _ _ opened =>
    rw [suite] at suite'
    cases suite'
    rw [traffic, fails] at opened
    cases opened
  | badHeader _ _ _ _ _ which _ =>
    rcases which with notSkip | long
    · exact absurd skippable notSkip
    · omega
  | badMac _ _ _ _ _ _ _ _ notSkip _ _ => exact absurd skippable notSkip
  | badInner _ _ info' clear _ _ _ _ suite' opened =>
    rw [suite] at suite'
    cases suite'
    rw [traffic, fails] at opened
    cases opened
  | skip => exact ⟨rfl, rfl⟩
  | skipExceeded _ _ _ _ _ _ over _ => omega
  | exhausted _ _ _ spent _ => rw [traffic] at spent; omega

end TlsEngine
