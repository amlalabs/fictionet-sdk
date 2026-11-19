module

public import RttSpec

@[expose] public section

/-! The engine hands core's RFC 9002 receive one row per ACK frame (the
frame's largest when newly acknowledged, else another newly acknowledged
number, with "some newly acknowledged packet was ack-eliciting" as its
`eliciting`). This file proves that one row gives the same RTT state as
the whole newly acknowledged set of RFC 9002 Appendix A.7. -/

namespace QuicPacketAckSingleton

open RttSpec.Quic

private theorem highest_step_mem (packets : List Packet) (best : Option Packet) (top : Packet)
    (result : packets.foldl (fun best packet => match best with
      | some kept => if packet.number ≤ kept.number then best else some packet
      | none => some packet) best = some top) :
    (best = some top ∨ top ∈ packets) ∧
      (∀ kept, best = some kept → kept.number ≤ top.number) ∧
      ∀ p ∈ packets, p.number ≤ top.number := by
  induction packets generalizing best with
  | nil =>
      simp only [List.foldl_nil] at result
      subst result
      exact ⟨Or.inl rfl, fun kept h => (by cases h; exact Nat.le_refl _), by simp⟩
  | cons record rest ih =>
      simp only [List.foldl_cons] at result
      obtain ⟨origin, above, all⟩ := ih _ result
      cases best with
      | none =>
          simp only at origin above all
          refine ⟨?_, fun kept h => (by cases h), ?_⟩
          · rcases origin with h | h
            · cases h; exact Or.inr (List.mem_cons_self ..)
            · exact Or.inr (List.mem_cons_of_mem _ h)
          · intro p member
            rcases List.mem_cons.mp member with h | h
            · subst h; exact above _ rfl
            · exact all p h
      | some kept =>
          by_cases keep : record.number ≤ kept.number
          · simp only [keep, ↓reduceIte] at origin above all
            refine ⟨?_, fun k h => (by cases h; exact above kept rfl), ?_⟩
            · rcases origin with h | h
              · exact Or.inl h
              · exact Or.inr (List.mem_cons_of_mem _ h)
            · intro p member
              rcases List.mem_cons.mp member with h | h
              · subst h; exact Nat.le_trans keep (above kept rfl)
              · exact all p h
          · simp only [keep, ↓reduceIte] at origin above all
            refine ⟨?_, fun k h => ?_, ?_⟩
            · rcases origin with h | h
              · cases h; exact Or.inr (List.mem_cons_self ..)
              · exact Or.inr (List.mem_cons_of_mem _ h)
            · cases h; have := above record rfl; omega
            · intro p member
              rcases List.mem_cons.mp member with h | h
              · subst h; exact above _ rfl
              · exact all p h

private theorem same_number (packets : List Packet) (distinct : (packets.map (·.number)).Nodup)
    {a b : Packet} (ina : a ∈ packets) (inb : b ∈ packets) (equal : a.number = b.number) :
    a = b := by
  induction packets with
  | nil => cases ina
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at distinct
      obtain ⟨fresh, rest⟩ := distinct
      rcases List.mem_cons.mp ina with ha | ha <;> rcases List.mem_cons.mp inb with hb | hb
      · rw [ha, hb]
      · subst ha; exact absurd ⟨b, hb, equal.symm⟩ fresh
      · subst hb; exact absurd ⟨a, ha, equal⟩ fresh
      · exact ih rest ha hb

/-- `highest` returns a member of the list with the greatest number. -/
theorem highest_greatest (packets : List Packet) (top : Packet) (found : highest packets = some top) :
    top ∈ packets ∧ ∀ p ∈ packets, p.number ≤ top.number := by
  obtain ⟨origin, _, all⟩ := highest_step_mem packets none top found
  rcases origin with h | h
  · cases h
  · exact ⟨h, all⟩

theorem highest_none (packets : List Packet) : highest packets = none ↔ packets = [] := by
  constructor
  · intro h
    cases packets with
    | nil => rfl
    | cons record rest =>
        unfold highest at h
        simp only [List.foldl_cons] at h
        exfalso
        have keep : ∀ (l : List Packet) (b : Packet), l.foldl (fun best packet => match best with
            | some kept => if packet.number ≤ kept.number then best else some packet
            | none => some packet) (some b) ≠ none := by
          intro l
          induction l with
          | nil => intro b; simp
          | cons x xs ih =>
              intro b
              simp only [List.foldl_cons]
              split
              · exact ih b
              · exact ih x
        exact keep rest record h
  · intro h; subst h; rfl

/-- RFC 9002 Appendix A.7 with one row. `newly` is the frame's newly
acknowledged set, with distinct numbers, on the ACK's path and none above
its Largest Acknowledged (RFC 9000 section 19.3). The row is one of its
members, and it is the Largest Acknowledged whenever that is in the set.
Its `eliciting` is whether any member is ack-eliciting. Then core's
receive gives the same state on the row as on the set. -/
theorem receive_singleton (before : State) (choice : Choice) (ack : Ack) (newly : List Packet)
    (number sentAt : Nat)
    (distinct : (newly.map (·.number)).Nodup)
    (onPath : ∀ p ∈ newly, p.path = ack.path)
    (below : ∀ p ∈ newly, p.number ≤ ack.largest)
    (member : ∃ p ∈ newly, p.number = number ∧ p.sentAt = sentAt)
    (top : (∃ p ∈ newly, p.number = ack.largest) → number = ack.largest) :
    receive before choice { ack with newly := newly } =
      receive before choice
        { ack with newly := [⟨number, ack.path, sentAt, newly.any (·.eliciting)⟩] } := by
  obtain ⟨row, rowIn, rowNumber, rowSent⟩ := member
  have nonempty : newly ≠ [] := List.ne_nil_of_mem rowIn
  have sameSample : sample { ack with newly := newly } =
      sample { ack with newly := [⟨number, ack.path, sentAt, newly.any (·.eliciting)⟩] } := by
    obtain ⟨high, found⟩ : ∃ high, highest newly = some high := by
      cases h : highest newly with
      | none => exact absurd ((highest_none newly).mp h) nonempty
      | some high => exact ⟨high, rfl⟩
    obtain ⟨highIn, greatest⟩ := highest_greatest newly high found
    have single : highest [(⟨number, ack.path, sentAt, newly.any (·.eliciting)⟩ : Packet)] =
        some ⟨number, ack.path, sentAt, newly.any (·.eliciting)⟩ := rfl
    unfold sample newlyAcknowledged
    simp only [found, single, List.any_cons, List.any_nil, Bool.or_false]
    by_cases atLargest : high.number = ack.largest
    · have numberLargest : number = ack.largest := top ⟨high, highIn, atLargest⟩
      have same : row = high := by
        exact same_number newly distinct rowIn highIn (by rw [rowNumber, numberLargest, atLargest])
      subst same
      simp [atLargest, numberLargest, onPath row rowIn, rowSent]
    · have numberNot : number ≠ ack.largest := by
        intro equal
        have : row.number = ack.largest := rowNumber.trans equal
        have := greatest row rowIn
        have := below high highIn
        omega
      simp [atLargest, numberNot]
  unfold receive acknowledgedCount newlyAcknowledged
  simp only [sameSample]
  have notEmpty : newly.isEmpty = false := by
    cases newly with
    | nil => exact absurd rfl nonempty
    | cons _ _ => rfl
  simp [notEmpty]

#print axioms highest_greatest
#print axioms highest_none
#print axioms receive_singleton

end QuicPacketAckSingleton
