import Http3EngineSpec

/-!
QPACK's blocked-stream refusal is an admission decision. The section which
crosses SETTINGS_QPACK_BLOCKED_STREAMS is not retained after queuing the
required connection error (RFC 9204 section 2.2.1).
-/

namespace Http3Engine

theorem BlockedLimitExceeded.mono {maximum : Nat} {before after : Nat → Prop}
    (subset : ∀ id, after id → before id)
    (exceeded : BlockedLimitExceeded maximum after) :
    BlockedLimitExceeded maximum before := by
  obtain ⟨ids, distinct, many, blocked⟩ := exceeded
  exact ⟨ids, distinct, many, fun id member => subset id (blocked id member)⟩

/-- Even the terminal result stays within the advertised blocked-stream
limit. The rejected metadata remains with the input provider. -/
theorem receiveSectionRequired_blocked_bound (c : Config) (s : Connection)
    (id : Nat) (push : Option Nat) (encoded : Nat)
    (within : ¬ BlockedLimitExceeded (settingsValues c.localSettings).blocked (Blocked s)) :
    ¬ BlockedLimitExceeded (settingsValues c.localSettings).blocked
      (Blocked (receiveSectionRequired c s id push encoded)) := by
  classical
  cases push <;> simp only [receiveSectionRequired]
  all_goals
    split
    · exact within
    · split
      · exact within
      · split
        · exact within
        · split
          · exact within
          · split
            · exact within
            · assumption

/-- A valid prefix that would create one excess blocked stream closes with
QPACK_DECOMPRESSION_FAILED and preserves all previously admitted rows. -/
theorem receiveSectionRequired_excess {c : Config} {s : Connection} {id encoded required : Nat}
    {push : Option Nat} {row : Stream}
    (found : s.streams id = some row)
    (live : row.receivingOpen = true) (known : row.kind ≠ .ignored)
    (placement : placementError c s row
      (match push with
       | none => Frame.headers ⟨0, 0, 0, false, 0, []⟩
       | some p => Frame.pushPromise p ⟨0, 0, 0, false, 0, []⟩) = none)
    (reconstructed : reconstructRequired (settingsValues c.localSettings).table
      s.qpack.decoding.insertCount encoded = some required)
    (excess : BlockedLimitExceeded (settingsValues c.localSettings).blocked
      (Blocked (putStream s id { row with pending :=
        [.required ⟨encoded, required, s.qpack.decoding.insertCount, push⟩] }))) :
    receiveSectionRequired c s id push encoded = connectionError s .decompression := by
  classical
  simp only [live] at excess
  cases push <;> simp only [receiveSectionRequired, found, live, known,
    Bool.not_true, beq_iff_eq, Bool.false_or, ite_false, placement, reconstructed,
    ite_eq_left excess]

#print axioms receiveSectionRequired_blocked_bound
#print axioms receiveSectionRequired_excess

end Http3Engine
