module

public import NetworkRuns

@[expose] public section

set_option autoImplicit false

/-! List-cell/scalar-operation work of the network evaluator. Packet bytes
are shared, not copied when a state record changes. Destination inspection,
route and link scans, occupancy and insertion scans are all charged. The sum
of configured link capacities bounds retained rows. Configuration has no
additional restriction.
-/

namespace NetworkSpec.Work

def bytes (packets : List Bytes) : Nat := (packets.map List.length).sum

def rowCapacity (c : Config) : Nat := (c.links.map Link.holds).sum

theorem assigned_rows_bound (links : List Link) (rows : List Held) (base : Nat)
    (assigned : ∀ h ∈ rows, base ≤ h.target ∧ h.target < base + links.length)
    (quota : ∀ index link, links[index]? = some link →
      (rows.filter (fun h => h.target == base + index)).length ≤ link.holds) :
    rows.length ≤ (links.map Link.holds).sum := by
  induction links generalizing rows base with
  | nil =>
    have empty : rows = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro h member
      have lower := (assigned h member).1
      have upper := (assigned h member).2
      change h.target < base at upper
      exact Nat.not_lt_of_ge lower upper
    simp [empty]
  | cons link links ih =>
    let rest := rows.filter (fun h => !(h.target == base))
    have head : (rows.filter (fun h => h.target == base)).length ≤ link.holds := by
      simpa using quota 0 link rfl
    have tailAssigned : ∀ h ∈ rest, base + 1 ≤ h.target ∧
        h.target < base + 1 + links.length := by
      intro h member
      have original := (List.mem_filter.mp member).1
      have different : h.target ≠ base := by
        intro same
        have kept := (List.mem_filter.mp member).2
        simp [same] at kept
      have range := assigned h original
      simp only [List.length_cons] at range
      have lower := range.1
      have upper := range.2
      exact ⟨Nat.lt_of_le_of_ne lower (Ne.symm different),
        by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using upper⟩
    have tailQuota : ∀ index child, links[index]? = some child →
        (rest.filter (fun h => h.target == base + 1 + index)).length ≤ child.holds := by
      intro index child configured
      have original := quota (index + 1) child (by simpa using configured)
      have sub : (rest.filter (fun h => h.target == base + 1 + index)).Sublist
          (rows.filter (fun h => h.target == base + 1 + index)) :=
        List.Sublist.filter _ List.filter_sublist
      have count := sub.length_le
      have same : base + (index + 1) = base + 1 + index := by omega
      rw [same] at original
      omega
    have tail := ih rest (base + 1) tailAssigned tailQuota
    have partition := List.length_eq_countP_add_countP (fun h : Held => h.target == base) (l := rows)
    simp only [List.countP_eq_length_filter] at partition
    change rows.length = (rows.filter (fun h => h.target == base)).length + rest.length at partition
    simp only [List.map_cons, List.sum_cons]
    omega

theorem rows_capacity {c : Config} {s : State} (good : Good c s) :
    s.held.length ≤ rowCapacity c := by
  unfold rowCapacity
  apply assigned_rows_bound c.links s.held 0
  · intro h member
    have assigned := good.bounded.1 h member
    rw [good.config] at assigned
    exact ⟨Nat.zero_le _, by simpa using assigned⟩
  · intro index link configured
    have bounded := good.bounded.2
    rw [good.config] at bounded
    simpa [occupancy] using bounded index link configured

def budget (c : Config) : Nat :=
  100 * (c.routes.length + c.links.length + rowCapacity c + 1)

def arrival (s : State) (packet : Bytes) : Nat :=
  (packet.length + 1) *
    (100 * (s.config.routes.length + s.config.links.length + s.held.length + 1))

def loop (s : State) (source : Port) : List Bytes → Nat
  | [] => 0
  | packet :: rest =>
      if s.taken + 1 < Limit then arrival s packet + loop (arrive s source packet).1 source rest
      else 1 + loop s source rest

theorem arrival_bound {c : Config} {s : State} (good : Good c s)
    (packet : Bytes) : arrival s packet ≤ (packet.length + 1) * budget c := by
  have rows := rows_capacity good
  unfold arrival budget
  rw [good.config]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  omega

theorem loop_bound {c : Config} (s : State) (good : Good c s)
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
    · have tail := ih _ (arrive_good good source packet)
      have head := arrival_bound good packet
      simp only [bytes, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
      rw [show packet.length + (List.map List.length rest).sum + (rest.length + 1) =
        (packet.length + 1) + ((List.map List.length rest).sum + rest.length) by omega,
        Nat.add_mul]
      omega
    · have tail := ih s good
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

theorem take_bound {c : Config} (s : State) (good : Good c s)
    (source : Port) (packets : List Bytes) (notes : List DropNote) :
    take s source packets notes ≤
      (bytes packets + packets.length) * budget c + 2 * notes.length + 4 * packets.length + 2 := by
  have := loop_bound s good source packets
  unfold take
  omega

/-- Advancing the clock is one record update; the final wake scan is bounded
independently of packet history. Row storage is charged even on empty input. -/
def overhead (c : Config) : Nat := 10 * rowCapacity c + 20

def advance : Nat := 10

def wake (s : State) : Nat := 10 * s.held.length

def cost (s : State) : Action → Nat
  | .next _ => 10 * s.held.length + s.config.links.length + 10
  | .step now source packets =>
      advance + wake (NetworkSpec.step s now source packets).1 +
        loop (NetworkSpec.advance s now) source packets + 4 * packets.length + 2

theorem maintenance_bound {c : Config} {final : State} (finalGood : Good c final) :
    advance + wake final ≤ overhead c := by
  have finalRows := rows_capacity finalGood
  simp only [advance, wake, overhead]
  omega

def bound (c : Config) : Action → Nat
  | .next _ => 10 * rowCapacity c + c.links.length + 10
  | .step _ _ packets =>
      overhead c + (bytes packets + packets.length) * budget c + 4 * packets.length + 2

/-- Every reachable transition, including malformed input, refusal and
empty ticks, has input-linear work with constants from configured route,
link and row capacities. This is a model bound, not translated Rust. -/
theorem reachable_transition_bound {c : Config} {history : List Entry} {s : State}
    (reachable : Run c (initial c) history s) (action : Action) :
    cost s action ≤ bound c action := by
  have good := run_good reachable
  cases action with
  | next port =>
    have rows := rows_capacity good
    simp only [cost, bound, good.config]
    omega
  | step now source packets =>
    have moved := advance_good good now
    have finalGood := evaluate_good good (.step now source packets)
    have maintenance := maintenance_bound finalGood
    change advance + wake (NetworkSpec.step s now source packets).1 ≤ overhead c at maintenance
    have work := loop_bound _ moved source packets
    simp only [cost, bound]
    omega

theorem transition_with_work {c : Config} {history : List Entry} {s : State}
    (reachable : Run c (initial c) history s) (action : Action) :
    ∃ output after, Transition s action output after ∧ cost s action ≤ bound c action :=
  ⟨(evaluate s action).2, (evaluate s action).1, rfl, reachable_transition_bound reachable action⟩

#print axioms reachable_transition_bound
#print axioms transition_with_work

end NetworkSpec.Work
