/-! # Rounds left in a turn over the rows

`Tcp.choose_len_loop0` and `Tcp.choose_len_loop1` start at row `start` and
walk the rows in a ring, `at` to `at + 1`, `count - 1` back to `0`, until they
come back to `start`. From row `at` that is `chooseRounds count start at`
rounds: all `count` of them from `start` itself, fewer from any other row. -/

namespace fictionet_layer_tcp.Counted

/-- The rounds a ring walk over `count` rows has left from row `at`, to come
back to row `start`. -/
def chooseRounds (count start «at» : Nat) : Nat :=
  if start ≤ «at» then count - («at» - start) else start - «at»

theorem chooseRounds_le {count start «at» : Nat} (hat : «at» < count) (hstart : start < count) :
    chooseRounds count start «at» ≤ count := by
  unfold chooseRounds; split <;> omega

theorem chooseRounds_pos {count start «at» : Nat} (hat : «at» < count) :
    1 ≤ chooseRounds count start «at» := by
  unfold chooseRounds; split <;> omega

theorem chooseRounds_start {count start : Nat} : chooseRounds count start start = count := by
  unfold chooseRounds; simp

/-- From the last row the walk goes on at row `0`, one round fewer. -/
theorem chooseRounds_wrap {count start «at» : Nat} (hstart : start < count)
    (hlast : «at» + 1 = count) (hne : start ≠ 0) :
    chooseRounds count start 0 + 1 = chooseRounds count start «at» := by
  unfold chooseRounds; split <;> split <;> omega

/-- From any other row the walk goes on at `at + 1`, one round fewer. -/
theorem chooseRounds_next {count start «at» : Nat} (hlast : «at» + 1 ≠ count)
    (hne : «at» + 1 ≠ start) (hat : «at» < count) :
    chooseRounds count start («at» + 1) + 1 = chooseRounds count start «at» := by
  unfold chooseRounds; split <;> split <;> omega

end fictionet_layer_tcp.Counted
