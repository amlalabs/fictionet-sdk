import TlsEngineFacts

/-! # A protected record is opened under `readTraffic` or not delivered

With the Appendix A.1 handshake-key fallback gone from the server
(Fable's decision, option (c), crm/ideas/tls-a1-alerts-tick-decision-fable-20261118.md),
the engine delivers a protected record only after opening it under
`readTraffic`, the key the protocol's `ServerReadKey` and `ClientReadKey`
name. While a server reads accepted early data, a record the early key does
not open ends the connection with bad_record_mac (RFC 8446 sections 4.2.10
and 5.2, Appendix A.2). These are the guards the receive frames rely on. -/

namespace TlsEngine

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- Every protected record the engine delivers was opened under
`readTraffic`. No constructor opens under another key and delivers. -/
theorem ReceiveRecord.opened {c d : State} {r : TLSPlaintext} {effects : List Effect}
    (step : ReceiveRecord w k cfg c r d effects) (protected_ : (readTraffic cfg c).epoch ≠ .plaintext)
    (outer : r.ctype = 23) :
    (∃ info clear kind content, k.suite c.suite = some info ∧
      k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info) (nonce w k c (readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = some clear ∧
      splitInner clear = some (kind, content) ∧
      Deliver w k cfg (bumpRead cfg { c with earlySkipEnded := true }) kind content d effects) ∨
    (Skippable cfg c r ∧ effects = [] ∧ d = { c with earlySkipped := c.earlySkipped + r.fragment.length }) ∨
    ∃ a, Abort w k cfg c a d effects := by
  cases step with
  | ccs _ ccs _ => rw [outer] at ccs; cases ccs
  | plain _ _ _ _ _ plain _ => exact absurd plain protected_
  | encrypted _ _ info clear content kind _ _ _ suite _ _ opened _ split delivered =>
    exact Or.inl ⟨info, clear, kind, content, suite, opened, split, delivered⟩
  | badHeader _ _ a _ _ _ abort => exact Or.inr (Or.inr ⟨a, abort⟩)
  | badMac _ _ _ _ _ _ _ _ _ _ abort => exact Or.inr (Or.inr ⟨20, abort⟩)
  | badInner _ _ _ _ a _ _ _ _ _ _ abort => exact Or.inr (Or.inr ⟨a, abort⟩)
  | skip _ skippable _ _ _ => exact Or.inr (Or.inl ⟨skippable, rfl, rfl⟩)
  | skipExceeded _ _ _ _ _ _ _ abort => exact Or.inr (Or.inr ⟨10, abort⟩)
  | exhausted _ _ _ _ abort => exact Or.inr (Or.inr ⟨80, abort⟩)

/-- RFC 8446 section 4.2.10 and Appendix A.2: while a server reads accepted
early data, a record the early key does not open ends the connection with
bad_record_mac. Stated without the planned `server` and `earlyEnded = false`
premises, which the proof does not need (a stronger statement): in that
window `readTraffic` is the early key, and once early data is accepted no
record is `Skippable`, so no constructor but `badMac` takes a record
`readTraffic` does not open. -/
theorem ReceiveRecord.early_bad_mac {c d : State} {r : TLSPlaintext} {info : SuiteInfo}
    {effects : List Effect} (accepted : c.earlyAccepted = true)
    (checks : Good (recordChecks cfg c r)) (outer : r.ctype = 23)
    (suite : k.suite c.suite = some info) (keyed : (readTraffic cfg c).epoch ≠ .plaintext)
    (inRange : (readTraffic cfg c).sequence < 2 ^ 64)
    (fails : k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
      (nonce w k c (readTraffic cfg c) info)
      (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none)
    (step : ReceiveRecord w k cfg c r d effects) : Abort w k cfg c 20 d effects := by
  have notSkippable : ¬ Skippable cfg c r := fun s => by
    have := s.2.2.1
    rw [accepted] at this
    cases this
  cases step with
  | ccs _ ccs _ => rw [outer] at ccs; cases ccs
  | plain _ _ _ _ _ plain _ => exact absurd plain keyed
  | encrypted _ _ info' clear _ _ _ _ _ suite' _ _ opened =>
    rw [suite] at suite'
    cases suite'
    rw [fails] at opened
    cases opened
  | badHeader _ _ a _ bad _ _ =>
    rw [(fault_eq_none _).mpr checks] at bad
    cases bad
  | badMac _ _ _ _ _ _ _ _ _ _ abort => exact abort
  | badInner _ _ info' clear _ _ _ _ suite' opened =>
    rw [suite] at suite'
    cases suite'
    rw [fails] at opened
    cases opened
  | skip _ skippable => exact absurd skippable notSkippable
  | skipExceeded _ _ _ skippable => exact absurd skippable notSkippable
  | exhausted _ _ _ spent => exact absurd spent (by omega)

#print axioms ReceiveRecord.opened
#print axioms ReceiveRecord.early_bad_mac

end TlsEngine
