module

public import QuicPacketRecovery
import Table
import Mathlib.Tactic.IntervalCases

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open QuicPacketRecovery (getD_read)
open QuicShapeProofs (Ring can_send_spec)

namespace QuicPacketRetention

def headOutstanding (s : PacketSpace) : Bool :=
  s.sent_outstanding.val.getD s.head.val false

def headAcked (s : PacketSpace) : Bool :=
  s.sent_acknowledged.val.getD s.head.val false

def headFin (s : PacketSpace) : Bool := s.sent_fin.val.getD s.head.val false

def finFlags (s : PacketSpace) : List Bool :=
  (List.range' s.head.val s.len.val).map fun pos => s.sent_fin.val.getD (pos % 128) false

def FinCount (s : PacketSpace) : Prop := s.fin_packets.val = (finFlags s).count true

/-- The protected send guard succeeds precisely with a packet number left
and either a free slot or a settled oldest record. -/
theorem can_track_spec (s : PacketSpace) (ring : Ring s) :
    s.can_track ⦃ okToTrack => okToTrack = true ↔
      s.next.val + 1 < 2^62 ∧ (s.len.val < 128 ∨ headOutstanding s = false) ⦄ := by
  have head := ring.2.1
  unfold PacketSpace.can_track
  simp only [SENT_SLOTS]
  split
  · rename_i nonfull
    apply WP.spec_mono (can_send_spec s ring)
    have free : s.len.val < 128 := by scalar_tac
    simp [free]
  · rename_i full
    have noFree : ¬ s.len.val < 128 := by scalar_tac
    step as ⟨outstanding, read⟩
    rw [show headOutstanding s = outstanding from getD_read _ _ false _ head read]
    cases outstanding
    · simp only [Bool.false_eq_true, ↓reduceIte, noFree, eq_self, or_true, and_true]
      rw [PN_LIMIT]
      step*
    · simp [noFree]

/-- The same rows remain in the same slots after removing one head. -/
structure Removed (s t : PacketSpace) : Prop where
  exactState : t = { s with
    head := t.head
    base := t.base
    len := t.len
    fin_packets := t.fin_packets }
  head : t.head.val = (s.head.val + 1) % 128
  base : t.base.val = s.base.val + 1
  len : t.len.val + 1 = s.len.val
  fins : t.fin_packets.val = s.fin_packets.val - (if headFin s then 1 else 0)

private theorem remove_head_checked (s : PacketSpace) (ring : Ring s)
    (positive : 0 < s.len.val) (fin : headFin s = true → 0 < s.fin_packets.val) :
    s.remove_head ⦃ t => Removed s t ⦄ := by
  obtain ⟨_, head, edge, number⟩ := ring
  unfold PacketSpace.remove_head
  step as ⟨flag, read⟩
  have thisFlag : headFin s = flag := getD_read _ _ false _ head read
  have counted :
      (if flag then s.fin_packets - 1#usize else ok s.fin_packets) ⦃ n =>
        n.val = s.fin_packets.val - (if flag then 1 else 0) ⦄ := by
    cases flag
    · simp
    · have enough := fin thisFlag
      simp only [↓reduceIte]
      step*
  step with counted as ⟨remaining, countedEq⟩
  rw [SENT_SLOTS]
  step*
  exact ⟨rfl, by scalar_tac, by scalar_tac, by scalar_tac, by simpa only [thisFlag] using countedEq⟩

theorem Removed.ring {s t : PacketSpace} (h : Removed s t) (ring : Ring s) : Ring t := by
  obtain ⟨cap, _, next, number⟩ := ring
  have same := congrArg PacketSpace.next h.exactState
  change t.next = s.next at same
  exact ⟨by have := h.len; omega, by rw [h.head]; omega,
    by rw [same, h.base]; have := h.len; omega, same ▸ number⟩

private theorem tail_flags {s t : PacketSpace} (h : Removed s t) (ring : Ring s) :
    finFlags s = headFin s :: finFlags t := by
  have same := congrArg PacketSpace.sent_fin h.exactState
  unfold finFlags headFin
  rw [same, ← h.len, List.range'_succ, List.map_cons]
  have hhead := h.head
  have first := ring.2.1
  rw [Nat.mod_eq_of_lt first]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range']
    rw [hhead, Nat.mod_add_mod]

private theorem fin_nonzero (s : PacketSpace) (ring : Ring s) (count : FinCount s)
    (positive : 0 < s.len.val) (isFin : headFin s = true) : 0 < s.fin_packets.val := by
  obtain ⟨_, head, _, _⟩ := ring
  have nonempty : s.len.val = s.len.val - 1 + 1 := by omega
  unfold FinCount finFlags at count
  rw [nonempty, List.range'_succ, List.map_cons,
    Nat.mod_eq_of_lt head] at count
  change s.sent_fin.val.getD s.head.val false = true at isFin
  change s.fin_packets.val = (s.sent_fin.val.getD s.head.val false :: _).count true at count
  rw [isFin] at count
  simp at count
  omega

theorem Removed.finCount {s t : PacketSpace} (h : Removed s t) (ring : Ring s)
    (count : FinCount s) :
    FinCount t := by
  unfold FinCount at *
  rw [tail_flags h ring] at count
  rw [h.fins]
  cases eq : headFin s <;> simp [eq] at count ⊢ <;> omega

theorem remove_head_spec (s : PacketSpace) (ring : Ring s) (count : FinCount s)
    (nonempty : 0 < s.len.val) :
    s.remove_head ⦃ t => Removed s t ∧ Ring t ∧ FinCount t ⦄ := by
  apply WP.spec_mono (remove_head_checked s ring nonempty (fin_nonzero s ring count nonempty))
  intro t h
  exact ⟨h, h.ring ring, h.finCount ring count⟩

/-- Successful sealing commits room for a single record. Without pressure
the state is unchanged. With pressure only the settled head is retired,
and the flight charge and other physical rows are preserved. -/
theorem reclaim_for_send_spec (s : PacketSpace) (ring : Ring s) (count : FinCount s)
    (eligible : s.can_track = ok true) :
    s.reclaim_for_send ⦃ t =>
      Ring t ∧ FinCount t ∧ t.len.val < 128 ∧ t.next = s.next ∧ t.in_flight = s.in_flight ∧
      (if s.len.val = 128 then headOutstanding s = false ∧ Removed s t else t = s) ⦄ := by
  have tracked := can_track_spec s ring
  rw [eligible, WP.spec_ok] at tracked
  obtain ⟨_, trackable⟩ := tracked.mp rfl
  have cap := ring.1
  unfold PacketSpace.reclaim_for_send
  simp only [SENT_SLOTS]
  split
  · rename_i pressure
    have full : s.len.val = 128 := by scalar_tac
    apply WP.spec_mono (remove_head_spec s ring count (by omega))
    rintro t ⟨removed, ring', count'⟩
    rw [ite_eq_left full]
    have sameNumber := congrArg PacketSpace.next removed.exactState
    have sameFlight := congrArg PacketSpace.in_flight removed.exactState
    exact ⟨ring', count', by have := removed.len; omega, sameNumber, sameFlight,
      trackable.resolve_left (by omega), removed⟩
  · rename_i room
    have notFull : s.len.val ≠ 128 := by
      intro h
      exact room (UScalar.eq_of_val_eq (by simpa using h))
    simp [notFull, ring, count, show s.len.val < 128 by omega]

#print axioms can_track_spec
#print axioms reclaim_for_send_spec

def acknowledgedAt (s : PacketSpace) (position : Nat) : Bool :=
  s.sent_acknowledged.val.getD ((s.head.val + position) % 128) false

/-- An ACK walk removes precisely the acknowledged prefix. The packet array,
its in-flight accounting, and the receive side stay intact. -/
structure Pruned (s t : PacketSpace) : Prop where
  ring : Ring t
  fins : FinCount t
  exactState : t = { s with
    head := t.head
    base := t.base
    len := t.len
    fin_packets := t.fin_packets }
  advanced : ∃ skip, t.len.val + skip = s.len.val ∧ t.base.val = s.base.val + skip ∧
    t.head.val = (s.head.val + skip) % 128 ∧
    ∀ i, i < skip → acknowledgedAt s i = true
  stops : t.len.val = 0 ∨ headAcked t = false

private theorem pruned_none (s : PacketSpace) (ring : Ring s) (count : FinCount s)
    (stop : s.len.val = 0 ∨ headAcked s = false) : Pruned s s := by
  refine ⟨ring, count, rfl, ⟨0, by simp, by simp, ?_, by omega⟩, stop⟩
  simp [Nat.mod_eq_of_lt ring.2.1]

private theorem Pruned.prepend {s middle t : PacketSpace} (first : Removed s middle)
    (later : Pruned middle t) (ring : Ring s) (acked : headAcked s = true) : Pruned s t := by
  have same := congrArg PacketSpace.sent_acknowledged first.exactState
  obtain ⟨skip, len, base, head, earlier⟩ := later.advanced
  refine ⟨later.ring, later.fins, ?_, ⟨skip + 1, ?_, ?_, ?_, ?_⟩, later.stops⟩
  · calc
      t = { middle with
          head := t.head
          base := t.base
          len := t.len
          fin_packets := t.fin_packets } := later.exactState
      _ = _ := by rw [first.exactState]
  · have := first.len
    omega
  · rw [base, first.base]
    omega
  · rw [head, first.head, Nat.mod_add_mod]
    congr 1
    omega
  · intro i bound
    cases i with
    | zero => simpa [acknowledgedAt, Nat.mod_eq_of_lt ring.2.1, headAcked] using acked
    | succ i =>
        have passed := earlier i (by omega)
        unfold acknowledgedAt at passed ⊢
        rw [same, first.head, Nat.mod_add_mod] at passed
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using passed

theorem retire_spec (s : PacketSpace) (ring : Ring s) (count : FinCount s) :
    s.retire ⦃ t => Pruned s t ⦄ := by
  generalize size : s.len.val = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    unfold PacketSpace.retire
    rw [PacketSpace.retire_loop.eq_1]
    split
    · rename_i more
      have positive : 0 < s.len.val := by scalar_tac
      rw [Aeneas.Std.bind_assoc]
      step as ⟨acked, read⟩
      have status : headAcked s = acked := getD_read _ _ false _ ring.2.1 read
      cases acked
      · simpa using pruned_none s ring count (.inr status)
      · simp only [↓reduceIte, Aeneas.Std.bind_assoc]
        step with remove_head_spec s ring count positive as ⟨middle, removed, ring', count'⟩
        change middle.retire ⦃ t => Pruned s t ⦄
        have shorter : middle.len.val < n := by have := removed.len; omega
        apply WP.spec_mono (ih middle.len.val shorter middle ring' count' rfl)
        intro t result
        exact result.prepend removed ring status
    · rename_i empty
      have zero : s.len.val = 0 := by scalar_tac
      simpa using pruned_none s ring count (.inl zero)

#print axioms retire_spec

/-- The batched loss walk may skip eight visits only when all eight rows
are retained, precede the largest ACK, and already carry no flight charge. -/
theorem settled_loss_group_spec (s : PacketSpace) (position row : Usize) (number : U64)
    (fits : number.val + 8 ≤ U64.max) (present : position.val ≤ s.len.val)
    (first : s.sent_outstanding.val.getD row.val false = false) :
    s.settled_loss_group position number row ⦃ skip => skip = true →
      number.val + 8 ≤ s.largest_acked.val ∧ position.val + 8 ≤ s.len.val ∧
      row.val + 8 ≤ 128 ∧ ∀ i, i < 8 → s.sent_outstanding.val.getD (row.val + i) false = false ⦄ := by
  unfold PacketSpace.settled_loss_group
  simp only [lift, bind_ok, RECOVERY_GROUP, SENT_SLOTS]
  step as ⟨firstPast, endEq⟩
  split
  · simp
  · rename_i beforeAck
    have numbers : number.val + 8 ≤ s.largest_acked.val := by scalar_tac
    step as ⟨left, leftEq⟩
    split
    · simp
    · rename_i sufficient
      have count : position.val + 8 ≤ s.len.val := by scalar_tac
      step as ⟨last, lastEq⟩
      split
      · simp
      · rename_i contiguous
        have rowFits : row.val + 8 ≤ 128 := by scalar_tac
        step as ⟨r1, pos1⟩
        step as ⟨b1, at1⟩
        step as ⟨r2, pos2⟩
        step as ⟨b2, at2⟩
        step as ⟨r3, pos3⟩
        step as ⟨b3, at3⟩
        step as ⟨r4, pos4⟩
        step as ⟨b4, at4⟩
        step as ⟨r5, pos5⟩
        step as ⟨b5, at5⟩
        step as ⟨r6, pos6⟩
        step as ⟨b6, at6⟩
        step as ⟨r7, pos7⟩
        step as ⟨b7, at7⟩
        split
        · simp
        · rename_i noActive
          simp only [Bool.or_eq_true, not_or] at noActive
          obtain ⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩, z7⟩ := noActive
          simp only [WP.spec_ok, forall_const]
          refine ⟨numbers, count, rowFits, fun i hi => ?_⟩
          interval_cases i
          · simpa using first
          · rw [← pos1, getD_read _ _ false _ (by omega) at1]; simp_all
          · rw [← pos2, getD_read _ _ false _ (by omega) at2]; simp_all
          · rw [← pos3, getD_read _ _ false _ (by omega) at3]; simp_all
          · rw [← pos4, getD_read _ _ false _ (by omega) at4]; simp_all
          · rw [← pos5, getD_read _ _ false _ (by omega) at5]; simp_all
          · rw [← pos6, getD_read _ _ false _ (by omega) at6]; simp_all
          · rw [← pos7, getD_read _ _ false _ (by omega) at7]; simp_all

#print axioms settled_loss_group_spec

namespace Witness

open QuicPacketRecovery (Event snapshot)

set_option maxRecDepth 4096

def withFinCounter (s : PacketSpace) : PacketSpace := { s with fin_packets := 1#usize }

abbrev lost (s : PacketSpace) := QuicPacketRecovery.Witness.retained (withFinCounter s)

abbrev acknowledged (s : PacketSpace) := QuicPacketRecovery.Witness.settled (withFinCounter s)

private theorem lost_retained (s : PacketSpace) : (lost s).retire = ok (lost s) := by
  have nonempty : (0#usize : Usize) < (lost s).len := by
    change (0 : Nat) < 2
    decide
  have flag : (lost s).sent_acknowledged.index_usize (lost s).head = ok false := by
    rfl
  unfold PacketSpace.retire
  rw [PacketSpace.retire_loop.eq_1]
  simp only [nonempty, ↓reduceIte, flag, bind_ok, Bool.false_eq_true]
  rfl

private theorem acknowledged_count (s : PacketSpace) : FinCount (acknowledged s) := by
  simp [FinCount, finFlags, withFinCounter, QuicPacketRecovery.Witness.settled,
    QuicPacketRecovery.Witness.retained, List.range'_succ, Array.repeat, List.getD]

private theorem acknowledged_retires (s : PacketSpace) :
    (acknowledged s).retire ⦃ t =>
      t.base.val = 42 ∧ t.head.val = 0 ∧ t.len.val = 1 ∧
      t.fin_packets.val = 0 ∧ t.in_flight = (acknowledged s).in_flight ⦄ := by
  have ring : Ring (acknowledged s) := by
    change (2 : Nat) ≤ 128 ∧ 127 < 128 ∧ 41 + 2 = 43 ∧ 43 < 2^62
    decide
  apply WP.spec_mono (retire_spec _ ring (acknowledged_count s))
  intro t h
  obtain ⟨skip, len, base, head, skipped⟩ := h.advanced
  change t.len.val + skip = 2 at len
  change t.base.val = 41 + skip at base
  change t.head.val = (127 + skip) % 128 at head
  have keeps := congrArg PacketSpace.sent_acknowledged h.exactState
  have keepsFin := congrArg PacketSpace.sent_fin h.exactState
  have flight := congrArg PacketSpace.in_flight h.exactState
  have before : skip ≠ 0 := by
    intro none
    have nonempty : t.len.val ≠ 0 := by omega
    have stopped := h.stops.resolve_left nonempty
    have sameSlot : t.head.val = 127 := by rw [none] at head; exact head
    unfold headAcked at stopped
    rw [keeps, sameSlot] at stopped
    contradiction
  have after : skip ≤ 1 := by
    by_contra tooFar
    have next := skipped 1 (by omega)
    have unacknowledged : acknowledgedAt (acknowledged s) 1 = false := by
      simp [acknowledgedAt, QuicPacketRecovery.Witness.settled,
        QuicPacketRecovery.Witness.retained, Array.repeat, List.getD]
    rw [unacknowledged] at next
    contradiction
  have one : skip = 1 := by omega
  have newSlot : t.head.val = 0 := by rw [one] at head; exact head
  have oneRow : t.len.val = 1 := by omega
  have fins := h.fins
  unfold FinCount finFlags at fins
  rw [keepsFin, newSlot, oneRow] at fins
  exact ⟨by omega, newSlot, oneRow, fins, flight⟩

/-- Two visits to the wrapped sent ring. End-of-receipt retirement retains
the lost STREAM. A later first ACK delivers its two bytes and FIN exactly
once, then retirement frees the ACKed head without a second flight charge. -/
theorem late_ack_survives_retirement_run (s : PacketSpace) :
    ∃ stats next,
      (lost s).retire = ok (lost s) ∧
      (lost s).acknowledge 41#u64 ⟨false, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩ =
        ok (acknowledged s, stats) ∧ stats.acked = 1#u64 ∧
      (snapshot (lost s)).deliver QuicPacketRecovery.Witness.sink (acknowledged s) [] =
        ok ([⟨41, 0, 6#u64, 2#u64, true, .Acknowledged⟩] : List Event) ∧
      (snapshot (acknowledged s)).deliver QuicPacketRecovery.Witness.sink (acknowledged s) [] =
        ok [] ∧
      (acknowledged s).retire = ok next ∧ next.base.val = 42 ∧ next.len.val = 1 ∧
      next.in_flight = (lost s).in_flight ∧
      stats.acked_eliciting.val = (if s.sent_eliciting.val.getD 127 false then 1 else 0) ∧
      stats.newly = 41#u64 := by
  obtain ⟨stats, _, ack, first, _, _, delivered, twice, eliciting, newly, _, _⟩ :=
    QuicPacketRecovery.Witness.late_ack_run (withFinCounter s)
  obtain ⟨next, pruned, base, _, len, _, flight⟩ :=
    TableProofs.ok_of_spec (acknowledged_retires s)
  exact ⟨stats, next, lost_retained s, ack, first, delivered, twice, pruned, base, len, flight,
    eliciting, newly⟩

#print axioms late_ack_survives_retirement_run

end Witness

end QuicPacketRetention
