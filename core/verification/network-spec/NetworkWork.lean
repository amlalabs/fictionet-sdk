module

public import NetworkMemory

@[expose] public section

/-! List-cell/scalar-operation work of the network evaluator. Packet bytes
are shared, not copied when a state record changes. Destination inspection,
route/link/window scans, occupancy and insertion scans are all charged.
`advance` still uses append; its quadratic row work is included explicitly.
The fixed counter domain `Limit` already bounds retained rows; it is not a
new admission rule. Configuration has no additional restriction.
-/

namespace NetworkSpec.Work

def bytes (packets : List Bytes) : Nat := (packets.map List.length).sum

def budget (c : Config) : Nat :=
  100 * (c.routes.length + c.links.length + c.windows.length + Limit + 1)

def arrival (s : State) (packet : Bytes) : Nat :=
  (packet.length + 1) *
    (100 * (s.config.routes.length + s.config.links.length + s.config.windows.length + s.held.length + 1))

def loop (s : State) (source : Port) : List Bytes → Nat
  | [] => 0
  | packet :: rest =>
      if s.taken + 1 < Limit then arrival s packet + loop (arrive s source packet).1 source rest
      else 1 + loop s source rest

theorem rows_below {c : Config} {s : State} (good : Good c s) (below : s.taken < Limit) :
    s.held.length ≤ Limit := by
  have := good.counted
  unfold Accounted at this
  omega

theorem arrival_bound {c : Config} {s : State} (good : Good c s) (below : s.taken < Limit)
    (packet : Bytes) : arrival s packet ≤ (packet.length + 1) * budget c := by
  have rows := rows_below good below
  unfold arrival budget
  rw [good.config]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  omega

theorem loop_bound {c : Config} (s : State) (good : Good c s) (below : s.taken < Limit)
    (source : Port) (packets : List Bytes) :
    loop s source packets ≤ (bytes packets + packets.length) * budget c := by
  induction packets generalizing s with
  | nil => simp [loop, bytes]
  | cons packet rest ih =>
    have positive : 1 ≤ budget c := by unfold budget; omega
    have one : 1 ≤ (packet.length + 1) * budget c :=
      Nat.le_trans positive (Nat.le_mul_of_pos_left _ (by omega))
    simp only [loop]
    split
    · rename_i room
      have next : (arrive s source packet).1.taken < Limit := by
        rw [(arrive_spec s source packet).2.2.2.1]
        exact room
      have tail := ih _ (arrive_good good source packet) next
      have head := arrival_bound good below packet
      simp only [bytes, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
      rw [show packet.length + (List.map List.length rest).sum + (rest.length + 1) =
        (packet.length + 1) + ((List.map List.length rest).sum + rest.length) by omega,
        Nat.add_mul]
      omega
    · have tail := ih s good below
      simp only [bytes, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
      rw [show packet.length + (List.map List.length rest).sum + (rest.length + 1) =
        (packet.length + 1) + ((List.map List.length rest).sum + rest.length) by omega,
        Nat.add_mul]
      omega

/-- Reversals at entry/exit of `take` visit at most the initial notes twice
and one output cell per packet; the extra packet pass also pays for the fold
and each singleton `Option.toList`. No growing output list is rescanned. -/
def take (s : State) (source : Port) (packets : List Bytes) (notes : List DropNote) : Nat :=
  loop s source packets + 2 * notes.length + 4 * packets.length + 2

theorem take_bound {c : Config} (s : State) (good : Good c s) (below : s.taken < Limit)
    (source : Port) (packets : List Bytes) (notes : List DropNote) :
    take s source packets notes ≤
      (bytes packets + packets.length) * budget c + 2 * notes.length + 4 * packets.length + 2 := by
  have := loop_bound s good below source packets
  unfold take
  omega

/-- Advance's row appends and the final wake scan are bounded independently
of packet history. Windows and row storage are charged even on empty input. -/
def overhead (c : Config) : Nat :=
  10 * Limit * (Limit + c.windows.length + 1) +
    Limit * (4 * c.windows.length + 10) + c.links.length + 2 * Limit + 10

def advance (s : State) : Nat :=
  10 * s.held.length * (s.held.length + s.config.windows.length + 1) +
    s.config.links.length + 2 * s.held.length + 10

def wake (s : State) : Nat := s.held.length * (4 * s.config.windows.length + 10)

def cost (s : State) : Action → Nat
  | .next _ => 10 * s.held.length + s.config.links.length + 10
  | .step now source packets =>
      advance s + wake (NetworkSpec.step s now source packets).1 +
        loop (NetworkSpec.advance s now).1 source packets + 4 * packets.length + 2

theorem maintenance_bound {c : Config} {s final : State} (good : Good c s)
    (below : s.taken < Limit) (finalGood : Good c final) (finalBelow : final.taken < Limit) :
    advance s + wake final ≤ overhead c := by
  have rows := rows_below good below
  have finalRows := rows_below finalGood finalBelow
  have appendWork : 10 * s.held.length * (s.held.length + c.windows.length + 1) ≤
      10 * Limit * (Limit + c.windows.length + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 10 rows) (by omega)
  have wakeWork := Nat.mul_le_mul_right (4 * c.windows.length + 10) finalRows
  simp only [advance, wake, overhead, good.config, finalGood.config]
  omega

def bound (c : Config) : Action → Nat
  | .next _ => 10 * Limit + c.links.length + 10
  | .step _ _ packets =>
      overhead c + (bytes packets + packets.length) * budget c + 4 * packets.length + 2

/-- Every reachable transition, including malformed input, refusal and
empty ticks, has input-linear work with constants from config and the fixed
counter width. This is a bound on the model, not translated Rust. -/
theorem reachable_transition_bound {c : Config} {history : List Entry} {s : State}
    (reachable : Run c (initial c) history s) (action : Action) :
    cost s action ≤ bound c action := by
  have good := run_good reachable
  have below := run_taken_below reachable
  cases action with
  | next port =>
    have rows := rows_below good below
    simp only [cost, bound, good.config]
    omega
  | step now source packets =>
    have moved := advance_good good now
    have movedBelow : (NetworkSpec.advance s now).1.taken < Limit := by
      rw [(advance_spec s now).2.2.1]
      exact below
    have finalGood := evaluate_good good (.step now source packets)
    have finalBelow := evaluate_below s (.step now source packets) below
    have maintenance := maintenance_bound good below finalGood finalBelow
    change advance s + wake (NetworkSpec.step s now source packets).1 ≤ overhead c at maintenance
    have work := loop_bound _ moved movedBelow source packets
    simp only [cost, bound]
    omega

theorem transition_with_work {c : Config} {history : List Entry} {s : State}
    (reachable : Run c (initial c) history s) (action : Action) :
    ∃ output after, Transition s action output after ∧ cost s action ≤ bound c action :=
  ⟨(evaluate s action).2, (evaluate s action).1, rfl, reachable_transition_bound reachable action⟩

#print axioms reachable_transition_bound
#print axioms transition_with_work

end NetworkSpec.Work
