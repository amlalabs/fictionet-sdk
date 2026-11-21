module

public import NetworkProgress

@[expose] public section

/-! Payload and counter bounds over arbitrary network runs. Row-count
bounds alone do not bound byte storage; the outer IP length envelope also
bounds every retained packet. No new admission limit is imposed here. -/

namespace NetworkSpec

def payloadBytes (rows : List Held) : Nat := (rows.map (fun h => h.packet.bytes.length)).sum

theorem payloadBytes_le (rows : List Held)
    (fits : ∀ h ∈ rows, h.packet.bytes.length ≤ 65575) :
    payloadBytes rows ≤ rows.length * 65575 := by
  induction rows with
  | nil => simp [payloadBytes]
  | cons h rows ih =>
      have head := fits h (by simp)
      have tail := ih (fun x member => fits x (by simp [member]))
      simp only [payloadBytes, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
      omega

/-- Every retained payload has an outer length checked at admission. -/
theorem run_packet_bytes {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) :
    ∀ h ∈ last.held, h.packet.bytes.length ≤ 65575 := by
  intro h member
  obtain ⟨address, read, _⟩ := (run_good run).routed h member
  exact destination_length read

/-- Each destination link's complete byte storage is bounded by its own
configured row capacity and the protocol's maximum packet envelope. -/
theorem run_link_bytes {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) (port : Port) (link : Link)
    (configured : c.links[port]? = some link) :
    payloadBytes (last.held.filter (fun h => h.target == port)) ≤ link.holds * 65575 := by
  have rows : (last.held.filter (fun h => h.target == port)).length ≤ link.holds := by
    have bound := (run_bounded run).2
    rw [(run_good run).config] at bound
    exact bound port link configured
  have bytes := payloadBytes_le (last.held.filter (fun h => h.target == port))
    (fun h member => run_packet_bytes run h (List.mem_filter.mp member).1)
  exact Nat.le_trans bytes (Nat.mul_le_mul_right 65575 rows)

theorem run_taken_below {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) : last.taken < Limit := by
  induction run with
  | empty => change 0 < Limit; decide
  | @append start history before action output after previous transition ih =>
      have eq : after = (evaluate before action).1 := by rw [transition]
      rw [eq]
      exact evaluate_below before action ih

/-- Acceptance ordinals and all accounting counters stay in their stated
width even for malformed or refused batches. -/
theorem run_counters {c : Config} {history : List Entry} {last : State}
    (run : Run c (initial c) history last) :
    last.taken < Limit ∧ last.delivered < Limit ∧ last.drops.malformed < Limit ∧
      last.drops.unrouted < Limit ∧ last.drops.full < Limit ∧ last.drops.condition < Limit := by
  have taken := run_taken_below run
  have counted := run_counted run
  unfold Accounted Counts.total at counted
  omega

#print axioms run_packet_bytes
#print axioms run_link_bytes
#print axioms run_counters

end NetworkSpec
