import TlsEngineSpec

/-! # Decisions 19 and 22: a closed write side reads, and aborts are functional

RFC 8446 section 6.1: closing the write side "does not have any effect on
its read side". An endpoint that has closed and holds nothing it sealed
reads records (`read_after_local_close`), whatever handshake send it owed:
it can no longer send it.

Section 6.1 again: after close_notify nothing more is sent, so an abort on a
closed write side is `Abort.closed` and nothing else. With that, `Abort` is
functional (`Abort.functional`): two aborts of one state with one alert end
in the same state, and in the same effects when the alert record is sealed
the same way (`Abort.functional_of_wire`).
-/

namespace TlsEngine

variable {w : Codec} {k : Crypto} {cfg : Config}
/-- Decision 19: a closed write side ends the wait of `OwesFlight`. -/
theorem read_after_local_close {c : State} (closed : c.writeClosed = true)
    (flushed : c.outgoing = []) : ReadsRecords cfg c := by
  refine ⟨fun owes => ?_, flushed⟩
  have open_ := owes.1
  rw [closed] at open_
  cases open_

/-- An alert record sealed under the alert key and a spent alert key never
both hold (RFC 8446 section 5.5). -/
theorem SendRecord.not_spent {c d : State} {bytes wire : Bytes}
    (sent : SendRecord w k cfg { c with outgoing := [] } 21 bytes d wire)
    (protected_ : (recordTraffic cfg c 21).epoch ≠ .plaintext)
    (spent : (recordTraffic cfg c 21).sequence ≥ 2 ^ 64 ∨
      ∀ info, k.suite (trafficSuite c (recordTraffic cfg c 21)) = some info →
        (recordTraffic cfg c 21).sequence ≥ info.recordLimit) : False := by
  cases sent
  · exact protected_ ‹_›
  · obtain ⟨info, found, small, room⟩ : ∃ info,
        k.suite (trafficSuite c (recordTraffic cfg c 21)) = some info ∧
        (recordTraffic cfg c 21).sequence < 2 ^ 64 ∧
        (recordTraffic cfg c 21).sequence + recordReserve 21 < info.recordLimit :=
      ⟨_, ‹_›, ‹_›, ‹_›⟩
    rcases spent with big | over
    · omega
    · have := over info found
      omega

/-- Decision 22: on any state, two aborts with the same alert end in the
same state, and either have the same effects or are both `Abort.alert`,
each with its record sealed under the alert key of that state. -/
theorem Abort.functional {c d d' : State} {a : UInt8} {effects effects' : List Effect}
    (one : Abort w k cfg c a d effects) (two : Abort w k cfg c a d' effects') :
    d = d' ∧ (effects = effects' ∨
      ∃ s s' wire wire',
        SendRecord w k cfg { c with outgoing := [] } 21 (Tls.alertG.enc ⟨2, a⟩) s wire ∧
        SendRecord w k cfg { c with outgoing := [] } 21 (Tls.alertG.enc ⟨2, a⟩) s' wire' ∧
        effects = [.wire wire, .log a, .failed a, .closeWrite] ∧
        effects' = [.wire wire', .log a, .failed a, .closeWrite]) := by
  refine ⟨by cases one <;> cases two <;> rfl, ?_⟩
  cases one <;> cases two <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, _, _, _, ‹_›, ‹_›, rfl, rfl⟩
    | exact (SendRecord.not_spent ‹_› ‹_› ‹_›).elim
    | simp_all

/-- Decision 22, RFC 8446 section 6.1: on a closed write side the abort is
`Abort.closed`, with no record. -/
theorem Abort.of_closed {c d : State} {a : UInt8} {effects : List Effect}
    (abort : Abort w k cfg c a d effects) (closed : c.writeClosed = true) :
    d = erase c ∧ effects = [.log a, .failed a] := by
  cases abort <;> first | exact ⟨rfl, rfl⟩ | simp_all

/-- Decision 22: when sealing the alert record of a state gives one wire,
two aborts of that state with one alert have the same end state and the
same effects. -/
theorem Abort.functional_of_wire {c d d' : State} {a : UInt8} {effects effects' : List Effect}
    (sameWire : ∀ s s' wire wire',
      SendRecord w k cfg { c with outgoing := [] } 21 (Tls.alertG.enc ⟨2, a⟩) s wire →
      SendRecord w k cfg { c with outgoing := [] } 21 (Tls.alertG.enc ⟨2, a⟩) s' wire' →
      wire = wire')
    (one : Abort w k cfg c a d effects) (two : Abort w k cfg c a d' effects') :
    d = d' ∧ effects = effects' := by
  obtain ⟨same, effects_⟩ := Abort.functional one two
  refine ⟨same, ?_⟩
  rcases effects_ with equal | ⟨s, s', wire, wire', sent, sent', rfl, rfl⟩
  · exact equal
  · rw [sameWire s s' wire wire' sent sent']

#print axioms read_after_local_close
#print axioms Abort.functional
#print axioms Abort.functional_of_wire

end TlsEngine
