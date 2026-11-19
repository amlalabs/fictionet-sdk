import TcpEngineRefines.Send.Board

/-! # The scoreboard view through the ACK path

RFC 6675 section 3 and RFC 2018. `ackAdvance` records each reported block
in the scoreboard (`recordSacks`, a fold of `addBlock` over the current
ranges) and, on a new cumulative ACK, moves SND.UNA and drops the ranges
at or below it. The engine marks each block's positions
(`Scoreboard::add`) and clears the acknowledged positions
(`Scoreboard::remove(una, ack)`).

- `addBlock_covered`: after `addBlock b`, a position is covered exactly
  when it was, or `b` covers it; `addBlock_ends`: `addBlock` keeps
  every range end at or below a bound both meet.
- `setBits_flight`: the scoreboard's count is at most the positions in
  flight (each set bit is one of them, `BoardView.clear`).
- `boardView_add`: one `add` of a block inside the flight keeps the view,
  with the block recorded.
- `boardView_remove`: `remove(una, ack)` gives the view at SND.UNA = ack,
  for any ranges that cover the same positions from `ack` on.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-! ## Ranges -/

theorem addBlock_ends (b : Int × Int) (X : Int) (hb : b.2 ≤ X) :
    ∀ l, (∀ r ∈ l, r.2 ≤ X) → ∀ r ∈ TcpSpec.addBlock b l, r.2 ≤ X := by
  intro l
  induction l generalizing b with
  | nil => intro _ r hr; simp only [TcpSpec.addBlock, List.mem_singleton] at hr; subst hr; exact hb
  | cons r rest ih =>
    intro hl
    have hr := hl r (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.2 ≤ X := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    unfold TcpSpec.addBlock
    split_ifs with h1 h2
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hl x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact ih b hb hrest x hx
    · exact ih _ (by simp only; omega) hrest

/-- RFC 6675 section 3: recording a block covers its positions and keeps
every position covered before. Ranges that touch or overlap merge, so no
position outside both is added. -/
theorem addBlock_covered (b : Int × Int) (hb : b.1 ≤ b.2) :
    ∀ l p, covered (TcpSpec.addBlock b l) p ↔ covered l p ∨ (b.1 ≤ p ∧ p < b.2) := by
  intro l
  induction l generalizing b with
  | nil =>
    intro p
    simp [TcpSpec.addBlock, covered]
  | cons r rest ih =>
    intro p
    have cons_iff : ∀ (x : Int × Int) (l : List (Int × Int)),
        covered (x :: l) p ↔ (x.1 ≤ p ∧ p < x.2) ∨ covered l p := by
      intro x l
      simp only [covered, List.mem_cons, exists_eq_or_imp]
    unfold TcpSpec.addBlock
    split_ifs with h1 h2
    · rw [cons_iff, cons_iff]; tauto
    · rw [cons_iff, ih b hb, cons_iff]; tauto
    · rw [ih _ (by simp only; omega), cons_iff]
      simp only
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · by_cases hp : r.1 ≤ p ∧ p < r.2
          · exact Or.inl (Or.inl hp)
          · right
            simp only [min_le_iff, lt_max_iff] at h
            omega
      · rintro ((h | h) | h)
        · right
          simp only [min_le_iff, lt_max_iff]
          omega
        · left; exact h
        · right
          simp only [min_le_iff, lt_max_iff]
          omega

/-! ## The count -/

/-- Each set bit is the bit of a position in flight, so there are at most
as many as positions in flight. -/
theorem setBits_flight {Wd : Usize} (b : send.Scoreboard Wd) (t : TcpSpec.Tcb) (bv : BoardView b t)
    (hle : t.sndUna ≤ t.sndNext) :
    (setBits b.words.val (64 * Wd.val) : Int) ≤ t.sndNext - t.sndUna := by
  have una := bv.una
  have hsub : ((Finset.range (64 * Wd.val)).filter fun i => bitOf b.words.val i = true) ⊆
      (Finset.Ico t.sndUna.toNat t.sndNext.toNat).image (· % (64 * Wd.val)) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨p, h1, h2, h3⟩ := bv.clear i hi.1 hi.2
    rw [Finset.mem_image]
    exact ⟨p, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h3⟩
  have card := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Ico] at card
  have e : setBits b.words.val (64 * Wd.val) =
      ((Finset.range (64 * Wd.val)).filter fun i => bitOf b.words.val i = true).card := by
    simp only [setBits, Finset.card, Finset.filter_val, Finset.range_val, Multiset.range,
      Multiset.filter_coe, Multiset.coe_card, Bool.decide_eq_true]
  rw [e]
  omega

/-! ## Keeping the view -/

/-- The ranges of `currentBoard` cover a position in flight exactly as the
whole list does, when every range ends at or below SND.NXT. -/
theorem covered_current (t : TcpSpec.Tcb) (ends : ∀ r ∈ t.peerSacks, r.2 ≤ t.sndNext) (p : Int)
    (hp : t.sndUna ≤ p) : covered (TcpSpec.currentBoard t) p ↔ covered t.peerSacks p := by
  unfold covered TcpSpec.currentBoard
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, (List.mem_filter.mp hr).1, h⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, h⟩
    have := ends r hr
    simp only [decide_eq_true_eq]
    omega

/-- Two positions less than `N` apart share a bit only if they are equal. -/
theorem mod_inj (N p q : Nat) (h : p % N = q % N) (hp : q ≤ p) (hlt : p < q + N) : p = q := by
  have := Nat.sub_mod_eq_zero_of_mod_eq h
  rw [Nat.mod_eq_of_lt (by omega : p - q < N)] at this
  omega

theorem mod_ne (N p q : Nat) (a : Int) (hp1 : a ≤ p) (hp2 : (p : Int) < a + N) (hq1 : a ≤ q)
    (hq2 : (q : Int) < a + N) (ne : p ≠ q) : p % N ≠ q % N := by
  intro h
  rcases le_total q p with hle | hle
  · exact ne (mod_inj N p q h hle (by omega))
  · exact ne (mod_inj N q p h.symm hle (by omega)).symm

theorem boardOk_of_view {Wd : Usize} {b : send.Scoreboard Wd} {t : TcpSpec.Tcb} (bv : BoardView b t)
    (hW : 0 < Wd.val) : BoardOk b :=
  ⟨bv.words, hW, by unfold setBits; exact bv.count⟩

/-- RFC 6675 section 3: marking a reported block `[l, r)` inside the flight
records it (`addBlock`). The scoreboard's room for the count comes from
the flight being below 2^63. -/
theorem boardView_add {Wd : Usize} {b : send.Scoreboard Wd} {t : TcpSpec.Tcb} (bv : BoardView b t)
    (hW : 0 < Wd.val) (ends : ∀ x ∈ t.peerSacks, x.2 ≤ t.sndNext) (l r : U64)
    (hl : t.sndUna ≤ l.val) (hlr : l.val < r.val) (hr : (r.val : Int) ≤ t.sndNext)
    (flight : t.sndNext - t.sndUna < 2 ^ 63) :
    ∃ b', send.Scoreboard.add b l r = ok b' ∧
      BoardView b' { t with peerSacks := TcpSpec.addBlock (l.val, r.val) t.peerSacks } := by
  have ok' := boardOk_of_view bv hW
  have fl := setBits_flight b t bv (by omega)
  obtain ⟨b', h, ok1, same, hit⟩ := add_spec b ok' l r (by rw [ok'.count]; omega)
  have span := bv.span
  have una := bv.una
  have ends' := addBlock_ends (l.val, r.val) t.sndNext hr t.peerSacks ends
  have cov := addBlock_covered (l.val, r.val) (by simp only; omega) t.peerSacks
  refine ⟨b', h, ⟨ok1.words, span, una, fun p p1 p2 => ?_, fun i hi hb => ?_, ?_⟩⟩
  · simp only at p1 p2
    have cu := covered_current { t with peerSacks := TcpSpec.addBlock (l.val, r.val) t.peerSacks }
      ends' p p1
    dsimp only at cu
    rw [cu, cov p, ← covered_current t ends p p1, ← bv.marked p p1 p2]
    simp only [boardBit]
    by_cases hin : l.val ≤ p ∧ p < r.val
    · rw [hit p hin.1 hin.2]
      have : (l.val : Int) ≤ p ∧ (p : Int) < r.val := by omega
      simp [this]
    · rw [same (p % (64 * Wd.val)) (fun q q1 q2 e => by
        exact mod_ne (64 * Wd.val) q p t.sndUna (by omega) (by omega) (by omega) (by omega)
          (by omega) e)]
      simp
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hin
  · by_cases hhit : ∃ q, l.val ≤ q ∧ q < r.val ∧ q % (64 * Wd.val) = i
    · obtain ⟨q, q1, q2, q3⟩ := hhit
      exact ⟨q, by simp only; omega, by simp only; omega, q3⟩
    · rw [same i (fun q q1 q2 e => hhit ⟨q, q1, q2, e⟩)] at hb
      exact bv.clear i hi hb
  · have := ok1.count; unfold setBits at this; exact this

/-- RFC 9293 section 3.10.7.4 and RFC 6675 section 3: on a new cumulative
ACK, clearing `[SND.UNA, ack)` gives the view at SND.UNA = ack, for any
ranges that cover the same positions from `ack` on (`ackAdvance` keeps
the ranges ending after `ack`). -/
theorem boardView_remove {Wd : Usize} {b : send.Scoreboard Wd} {t u : TcpSpec.Tcb}
    (bv : BoardView b t) (hW : 0 < Wd.val) (una ack : U64) (huna : (una.val : Int) = t.sndUna)
    (hack : (ack.val : Int) = u.sndUna) (next : u.sndNext = t.sndNext)
    (lo : t.sndUna ≤ u.sndUna) (hi : u.sndUna ≤ t.sndNext)
    (same : ∀ p : Int, u.sndUna ≤ p → p < u.sndNext →
      (covered (TcpSpec.currentBoard u) p ↔ covered (TcpSpec.currentBoard t) p)) :
    ∃ b', send.Scoreboard.remove b una ack = ok b' ∧ BoardView b' u := by
  have ok' := boardOk_of_view bv hW
  obtain ⟨b', h, ok1, keep, clr⟩ := remove_spec b ok' una ack
  have span := bv.span
  refine ⟨b', h, ⟨ok1.words, by omega, by have := bv.una; omega, fun p p1 p2 => ?_,
    fun i hi hb => ?_, ?_⟩⟩
  · rw [same p p1 p2, ← bv.marked p (by omega) (by omega)]
    simp only [boardBit]
    rw [keep (p % (64 * Wd.val)) (fun q q1 q2 e =>
      mod_ne (64 * Wd.val) q p t.sndUna (by omega) (by omega) (by omega) (by omega) (by omega) e)]
  · by_cases hhit : ∃ q, una.val ≤ q ∧ q < ack.val ∧ q % (64 * Wd.val) = i
    · obtain ⟨q, q1, q2, q3⟩ := hhit
      rw [← q3, clr q q1 q2] at hb
      exact absurd hb (by simp)
    · rw [keep i (fun q q1 q2 e => hhit ⟨q, q1, q2, e⟩)] at hb
      obtain ⟨p, p1, p2, p3⟩ := bv.clear i hi hb
      refine ⟨p, ?_, by omega, p3⟩
      by_contra hp
      exact hhit ⟨p, by omega, by omega, p3⟩
  · have := ok1.count; unfold setBits at this; exact this

#print axioms addBlock_covered
#print axioms setBits_flight
#print axioms boardView_add
#print axioms boardView_remove

end TcpEngineRefines
