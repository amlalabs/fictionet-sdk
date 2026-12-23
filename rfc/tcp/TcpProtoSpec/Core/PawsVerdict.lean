import TcpProtoSpec.Core.RecvReply

/-! # What PAWS decides on a connection that uses it

RFC 7323 §5.3 R1 and §5.5, read off `RecvOk`: a segment with a TSval older than a TS.Recent that still
counts is refused and not processed, and nothing else is refused by PAWS. -/

namespace TcpProtoSpec

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx} {c : TsConn}

/-- An old TSval is refused while TS.Recent was recorded in the last 24 days. -/
theorem RecvOk.old_tsval_refused (recv : RecvOk net cfg a p x) (used : a.pawsEnabled = true)
    (seen : (peerSyn p).isSome = true) (ok : tsOkNow a p = true) (state : tsState a p = some c)
    (valid : c.st.tsRecentValid = true) (reset : x.seg.header.flags.rst = false) {v : UInt32}
    (value : x.d.tsVal = some v) (old : lt32 v c.st.tsRecent = true)
    (recent : x.t ≤ c.lastRecordMs + tsIdleLimitMs) :
    x.d.verdict = .rejectSendAck ∧ x.d.action ≠ .process := by
  obtain ⟨_, _, chosen, verdict, invalidate, _, _, action, _⟩ := recv
  have kept : x.d.invalidate = false := by
    cases h : x.d.invalidate with
    | false => rfl
    | true =>
      simp only [InvalidateOk, state, used, ok, reset, Bool.not_false, Bool.and_self,
        ↓reduceIte] at invalidate
      have := invalidate.2 h
      omega
  have present : x.seg.tsValues.isEmpty = false := by
    cases h : x.seg.tsValues with
    | nil => simp [h, value, ok, PawsTsInput, OptionChoice] at chosen
    | cons _ _ => rfl
  have some_syn : (peerSyn p).isNone = false := by
    cases h : peerSyn p <;> simp_all
  have refused : x.d.verdict = .rejectSendAck := by
    rcases verdict with h | ⟨_, h⟩
    · simpa [rxEffect, some_syn, state, ok, used, kept, paws, reset, value, valid, old] using h
    · simp [missingTs, present] at h
  refine ⟨refused, fun processed => ?_⟩
  have phase_cases : phase a p = .synReceived ∨ phase a p = .synchronized := by
    unfold phase
    simp only [seen]
    split <;> simp
  split at action
  · rw [processed] at action
    cases action
  · unfold ActionOk at action
    rcases phase_cases with h | h <;>
      · simp only [h, reset, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, refused,
          processed, twReopenOk] at action
        rcases action with ⟨_, _, _, action⟩ | action
        · rcases action with ⟨action, _⟩ | ⟨_, action⟩
          · exact action rfl
          · split at action <;> cases action
        · split at action <;> cases action

/-- PAWS refuses only an old TSval, and not once the connection was idle for more than 24 days. -/
theorem RecvOk.refused_old_tsval (recv : RecvOk net cfg a p x)
    (refused : x.d.verdict = .rejectSendAck) :
    ∃ c v, (peerSyn p).isSome = true ∧ tsOkNow a p = true ∧ tsState a p = some c ∧
      c.st.tsRecentValid = true ∧ x.seg.header.flags.rst = false ∧ x.d.tsVal = some v ∧
      lt32 v c.st.tsRecent = true ∧ x.t ≤ c.lastSegmentMs + tsIdleLimitMs := by
  obtain ⟨_, _, _, verdict, invalidate, _⟩ := recv
  rcases verdict with verdict | ⟨missing, _⟩
  · rw [refused] at verdict
    cases syn : peerSyn p with
    | none =>
      simp only [rxEffect, syn, Option.isNone_none, ↓reduceIte] at verdict
      split at verdict <;> cases verdict
    | some _ =>
      cases state : tsState a p with
      | none =>
        simp only [rxEffect, syn, state, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at verdict
        split at verdict <;> cases verdict
      | some c =>
        cases ok : tsOkNow a p <;> cases used : a.pawsEnabled <;>
          cases reset : x.seg.header.flags.rst <;> cases value : x.d.tsVal <;>
          simp only [rxEffect, syn, state, ok, used, paws, reset, value, Option.isNone_some,
            Bool.false_eq_true, ↓reduceIte] at verdict
        all_goals try (split at verdict <;> cases verdict; done)
        next v =>
          cases gone : x.d.invalidate with
          | true =>
            simp only [gone, ↓reduceIte, Bool.false_and, Bool.false_eq_true] at verdict
            repeat' split at verdict
            all_goals cases verdict
          | false =>
            simp only [gone, Bool.false_eq_true, ↓reduceIte] at verdict
            split at verdict
            · next old =>
              obtain ⟨valid, old⟩ := Bool.and_eq_true_iff.mp old
              refine ⟨c, v, rfl, rfl, rfl, valid, rfl, rfl, old, ?_⟩
              simp only [InvalidateOk, state, used, ok, reset, Bool.not_false, Bool.and_self,
                ↓reduceIte] at invalidate
              rcases Nat.lt_or_ge tsIdleLimitMs (x.t - c.lastSegmentMs) with idle | busy
              · have := invalidate.1 ⟨idle, v, value, old⟩
                rw [gone] at this
                cases this
              · omega
            · repeat' split at verdict
              all_goals cases verdict
  · rw [refused] at missing
    cases missing

end TcpProtoSpec
