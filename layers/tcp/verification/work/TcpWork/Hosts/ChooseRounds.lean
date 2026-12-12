/-! # Rounds left in a turn over the rows

The scan walks to its active limit. If that limit is above the starting
row, the remaining work also includes the rows before the starting row. -/

namespace fictionet_layer_tcp.Counted

/-- Rows left from the cursor through the initial span and any wrapped span. -/
def chooseRounds (limit start cursor : Nat) : Nat :=
  limit - cursor + if start < limit then start else 0

theorem chooseRounds_le {limit start cursor : Nat} (hstart : start ≤ cursor) :
    chooseRounds limit start cursor ≤ limit := by
  unfold chooseRounds
  split <;> omega

theorem chooseRounds_pos {limit start cursor : Nat} (hcursor : cursor < limit) :
    1 ≤ chooseRounds limit start cursor := by
  unfold chooseRounds
  omega

/-- Crossing the first limit leaves the rows before the starting row. -/
theorem chooseRounds_wrap {limit start cursor : Nat}
    (hstart : start < limit) (hwrap : cursor + 1 = limit) :
    chooseRounds start start 0 + 1 = chooseRounds limit start cursor := by
  simp [chooseRounds, hstart]
  omega

/-- Advancing inside the active span removes one remaining row. -/
theorem chooseRounds_next {limit start cursor : Nat} (hcursor : cursor < limit) :
    chooseRounds limit start (cursor + 1) + 1 = chooseRounds limit start cursor := by
  unfold chooseRounds
  omega

end fictionet_layer_tcp.Counted
