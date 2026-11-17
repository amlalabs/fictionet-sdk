import Http3EngineSpec

namespace Http3Engine

/-- RFC 9114 section 10.5: the input that crosses the abuse threshold queues
the connection error immediately. No later service opportunity is required. -/
theorem receiveUnknown_excess {c : Config} {s : Connection} {count : Nat}
    (excess : c.maximumUnknownBytes < s.unknownBytes + count) :
    receiveUnknown c s count = connectionError s .excessiveLoad := by
  simp [receiveUnknown, Nat.not_le.mpr excess]

/-- The exact threshold is accepted; this policy adds no refusal below the
configured unknown-input threshold. -/
theorem receiveUnknown_fits {c : Config} {s : Connection} {count : Nat}
    (fits : s.unknownBytes + count ≤ c.maximumUnknownBytes) :
    receiveUnknown c s count = { s with unknownBytes := s.unknownBytes + count } := by
  simp [receiveUnknown, fits]

/-- The counter remains bounded even for a single arbitrarily large input.
The crossing input closes without storing its oversized count. -/
theorem receiveUnknown_bound {c : Config} {s : Connection} (count : Nat)
    (within : s.unknownBytes ≤ c.maximumUnknownBytes) :
    (receiveUnknown c s count).unknownBytes ≤ c.maximumUnknownBytes := by
  unfold receiveUnknown
  split
  · assumption
  · exact within

/-- The abuse refusal retains existing output and queues its actual lower
close and upper notification. `Step` adds the live-row closure notifications. -/
theorem receiveUnknown_error_queued {c : Config} {s : Connection} {count : Nat}
    (excess : c.maximumUnknownBytes < s.unknownBytes + count) :
    (receiveUnknown c s count).closed = true ∧
    (receiveUnknown c s count).lower = s.lower ++ [.close .excessiveLoad] ∧
    (receiveUnknown c s count).upper = s.upper ++ [.closed (.application Error.excessiveLoad.code)] := by
  rw [receiveUnknown_excess excess]
  exact ⟨rfl, rfl, rfl⟩

example : (receiveUnknown { Examples.config with maximumUnknownBytes := 3 }
    Examples.fresh 3).unknownBytes = 3 := by decide

example : (receiveUnknown { Examples.config with maximumUnknownBytes := 3 }
    Examples.fresh 3).closed = false := by decide

example : (receiveUnknown { Examples.config with maximumUnknownBytes := 3 }
    { Examples.fresh with unknownBytes := 3 } 1).closed = true := by decide

example : (receiveUnknown { Examples.config with maximumUnknownBytes := 3 }
    { Examples.fresh with unknownBytes := 3 } 1).unknownBytes = 3 := by decide

#print axioms receiveUnknown_fits
#print axioms receiveUnknown_excess
#print axioms receiveUnknown_bound
#print axioms receiveUnknown_error_queued

end Http3Engine
