module

public import FictionetEngineQuicShape
public import Serial
public import Crypto

@[expose] public section

/-! # First proofs over the translated QUIC packet paths

Theorems over the Aeneas translation of `engines/quic-shape/src/lib.rs`. A
caller's theorem uses its callees' theorems. Every theorem is a total
correctness statement: the call returns `ok` (no panic, no overflow) and its
postcondition holds.

- Packet numbers compose with core's serial spec: the receive path decodes
  exactly as `SerialArithmetic.Quic.decode` (`decode_number_spec`,
  `open_packet_spec`), and the send path chooses the shortest length
  `SerialArithmetic.Quic.EncodingAllowed` allows (`packet_number_octets_spec`).
- Sent-packet tracking stays in its ring (`Ring`, `record_sent_spec`,
  `can_send_spec`), and ACK processing never changes the ring's shape.
- The work an ACK frame's ranges cause is bounded by the tracked packets,
  and their number by the frame's octets, whatever the frame says
  (`mark_range_spec`, `read_ranges_loop_spec`, `read_ranges_spec`).
- Received packet numbers, however the peer sends them, fit `ACK_RANGES`
  rows (`RangesOk`, `record_received_spec`). A new space meets both
  invariants (`new_space_spec`).
- Stream receive stays within the advertised flow control limits
  (`receive_at_spec`).
- Packet protection through the AEAD contract returns a precise outcome
  when the packet fits (`seal_packet_spec`, `apply_header_protection_spec`,
  `remove_header_protection_spec`, `open_packet_spec`); the contract is
  `SealKeepsLength`, `SealSucceeds`, `OpenKeepsLength` and `MaskTotal`, and `Stand` shows the
  `testing::Mask` stand-in meets it, so no theorem rests on a hypothesis
  nothing satisfies. Nothing here is about cryptographic strength.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape

namespace QuicAckSyntax

/-- RFC 9000 section 19.3.1. Each additional ACK range supplies a gap
and length. Both offsets are measured down from the preceding range.
Zero additional ranges consume no bytes. -/
def Ranges (payload : Slice U8) (start : Usize) (low : Nat) :
    Nat → Usize → Prop
  | 0, stop => stop = start
  | count + 1, stop =>
    ∃ (gap length : U64) (afterGap afterLength : Usize),
      read_varint payload start = ok (some (gap, afterGap)) ∧
      read_varint payload afterGap = ok (some (length, afterLength)) ∧
      gap.val + 2 ≤ low ∧ length.val ≤ low - gap.val - 2 ∧
      Ranges payload afterLength (low - gap.val - 2 - length.val) count stop

/-- Membership in the additional wire ranges of a validated ACK. -/
def RangesCover (payload : Slice U8) (start : Usize) (low : Nat) (number : Nat) : Nat → Prop
  | 0 => False
  | count + 1 =>
    ∃ (gap length : U64) (afterGap afterLength : Usize),
      read_varint payload start = ok (some (gap, afterGap)) ∧
      read_varint payload afterGap = ok (some (length, afterLength)) ∧
      gap.val + 2 ≤ low ∧ length.val ≤ low - gap.val - 2 ∧
      ((low - gap.val - 2 - length.val ≤ number ∧ number ≤ low - gap.val - 2) ∨
        RangesCover payload afterLength (low - gap.val - 2 - length.val) number count)

end QuicAckSyntax

namespace QuicShapeProofs

open QuicAckSyntax (Ranges RangesCover)

/-! ## Packet numbers: the composition with core's serial spec -/

/-- RFC 9000 section 17.1 and Appendix A.3: the receive path decodes packet
numbers exactly as the shared spec `SerialArithmetic.Quic.decode` does, through
core's translated `serial::quic_decode`. -/
theorem decode_number_spec (largest : Option U64) (octets : Usize) (truncated : U64) :
    ∃ r, decode_number largest octets truncated = ok r ∧
      r.map (·.val) =
        SerialArithmetic.Quic.decode (largest.map (·.val)) octets.val truncated.val := by
  unfold decode_number
  obtain ⟨r, hr, hv⟩ :=
    SerialProofs.quic_decode_spec largest (UScalar.cast .U64 octets) truncated
  refine ⟨r, by simp [lift, hr], ?_⟩
  rw [hv]
  congr 1
  have := octets.hBounds
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.numBits, h] at this ⊢ <;> omega

/-- RFC 9000 section 17.1: `octets` packet number octets represent `number`
for a receiver whose acknowledgment state is `acked` and `largestAcked`. -/
def Fits (acked : Bool) (largestAcked number octets : Nat) : Prop :=
  if acked then largestAcked < number ∧ 2 * (number - largestAcked) < 2 ^ (8 * octets)
  else number < 2 ^ (8 * octets)

theorem fits_window_spec (acked : Bool) (la number : U64) (octets : Nat) (window : U64)
    (hn : number.val < 2 ^ 62) (hw : window.val = 2 ^ (8 * octets)) :
    fits_window acked la number window ⦃ b => b = true ↔ Fits acked la.val number.val octets ⦄ := by
  unfold fits_window Fits
  cases acked
  · simp [hw]
  · simp only [↓reduceIte]
    split
    · step*
    · simp only [WP.spec_ok]
      constructor
      · intro h; cases h
      · intro h; scalar_tac

attribute [step] fits_window_spec

theorem packet_number_octets_loop_spec (acked : Bool) (la number : U64) (octets : Usize)
    (hn : number.val < 2 ^ 62) (h1 : 1 ≤ octets.val) (h5 : octets.val ≤ 5) :
    packet_number_octets_loop acked la number octets ⦃ r =>
      (r.val = 0 ∧ ∀ o, octets.val ≤ o → o ≤ 4 → ¬ Fits acked la.val number.val o) ∨
      (octets.val ≤ r.val ∧ r.val ≤ 4 ∧ Fits acked la.val number.val r.val ∧
        ∀ o, octets.val ≤ o → o < r.val → ¬ Fits acked la.val number.val o) ⦄ := by
  generalize hk : 5 - octets.val = k
  induction k using Nat.strong_induction_on generalizing octets with
  | _ k ih =>
    unfold packet_number_octets_loop
    split
    · rename_i hle
      have hle' : octets.val ≤ 4 := by scalar_tac
      step as ⟨i, hi⟩
      have hshift : (1 : Nat) <<< i.val % 2 ^ 64 = 2 ^ (8 * octets.val) := by
        rw [Nat.shiftLeft_eq, one_mul, hi]
        apply Nat.mod_eq_of_lt
        have : 8 * octets.val ≤ 32 := by omega
        calc 2 ^ (8 * octets.val) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) this
          _ < 2 ^ 64 := by decide
      step as ⟨window, hwin⟩
      step with fits_window_spec acked la number octets.val window hn
        (by simp_all [U64.size, U64.numBits]) as ⟨b, hb⟩
      split
      · rename_i htrue
        simp only [WP.spec_ok]
        right
        refine ⟨le_refl _, hle', hb.mp htrue, fun o h1o h2o => by omega⟩
      · rename_i hfalse
        step as ⟨o1, ho1⟩
        apply WP.spec_mono (ih (5 - o1.val) (by omega) o1 (by omega) (by omega) rfl)
        intro r hr
        rcases hr with ⟨hz, hall⟩ | ⟨hlo, hhi, hfit, hmin⟩
        · left
          refine ⟨hz, fun o ho hho => ?_⟩
          by_cases heq : o = octets.val
          · subst heq; intro hf; exact hfalse (hb.mpr hf)
          · exact hall o (by omega) hho
        · right
          refine ⟨by omega, hhi, hfit, fun o ho hor => ?_⟩
          by_cases heq : o = octets.val
          · subst heq; intro hf; exact hfalse (hb.mpr hf)
          · exact hmin o (by omega) hor
    · rename_i hgt
      have : octets.val = 5 := by scalar_tac
      simp only [WP.spec_ok]
      left
      exact ⟨rfl, fun o ho hho => by omega⟩

/-- RFC 9000 section 17.1 and Appendix A.2: the length the sender chooses is
an encoding the shared spec allows (`SerialArithmetic.Quic.EncodingAllowed`),
and no shorter one is. Zero means even four octets do not suffice. -/
theorem packet_number_octets_spec (acked : Bool) (la number : U64)
    (hn : number.val < 2 ^ 62) :
    packet_number_octets acked la number ⦃ r =>
      (r.val = 0 ∧ ∀ o, 1 ≤ o → o ≤ 4 →
        ¬ SerialArithmetic.Quic.EncodingAllowed (if acked then some la.val else none) number.val o) ∨
      (1 ≤ r.val ∧ r.val ≤ 4 ∧
        SerialArithmetic.Quic.EncodingAllowed (if acked then some la.val else none) number.val r.val ∧
        ∀ o, 1 ≤ o → o < r.val →
          ¬ SerialArithmetic.Quic.EncodingAllowed (if acked then some la.val else none) number.val o) ⦄ := by
  unfold packet_number_octets
  have equiv : ∀ o, 1 ≤ o → o ≤ 4 →
      (SerialArithmetic.Quic.EncodingAllowed (if acked then some la.val else none) number.val o ↔
        Fits acked la.val number.val o) := by
    intro o h1 h4
    unfold SerialArithmetic.Quic.EncodingAllowed Fits SerialArithmetic.Quic.window
      SerialArithmetic.Quic.FieldLength SerialArithmetic.Quic.quicLimit
    cases acked <;> simp <;> omega
  apply WP.spec_mono (packet_number_octets_loop_spec acked la number 1#usize hn (by simp) (by simp))
  intro r hr
  rcases hr with ⟨hz, hall⟩ | ⟨hlo, hhi, hfit, hmin⟩
  · left
    exact ⟨hz, fun o h1 h4 he => hall o (by simpa using h1) h4 ((equiv o h1 h4).mp he)⟩
  · right
    have hlo' : 1 ≤ r.val := by simpa using hlo
    refine ⟨hlo', hhi, (equiv _ hlo' hhi).mpr hfit, fun o h1 hor he =>
      hmin o (by simpa using h1) hor ((equiv o h1 (by omega)).mp he)⟩

/-! ## Sent-packet tracking -/

/-- The sent ring: at most `SENT_SLOTS` tracked packets, numbered
`base .. base + len`, the next number to send right after them, below 2^62. -/
def Ring (s : PacketSpace) : Prop :=
  s.len.val ≤ 128 ∧ s.head.val < 128 ∧ s.base.val + s.len.val = s.next.val ∧
    s.next.val < 2 ^ 62

/-- Sending is possible exactly while the ring has a free row and a packet
number is left (RFC 9000 section 12.3). -/
theorem can_send_spec (s : PacketSpace) (hr : Ring s) :
    s.can_send ⦃ b => b = true ↔ s.len.val < 128 ∧ s.next.val + 1 < 2 ^ 62 ⦄ := by
  obtain ⟨_, _, _, hn⟩ := hr
  unfold PacketSpace.can_send
  simp only [SENT_SLOTS, PN_LIMIT]
  split
  · simp only [WP.spec_ok]
    constructor
    · intro h; cases h
    · intro h; scalar_tac
  · step*

/-- The payload range retained for recovery is exactly what the sender
recorded. Packet overhead contributes to bytes in flight alone. -/
theorem record_packet_spec (s : PacketSpace) (time packetBytes : U64) (stream : SentStream)
    (hr : Ring s) (room : s.len.val < 128) (fresh : s.next.val + 1 < 2 ^ 62)
    (flight : s.in_flight.val + packetBytes.val ≤ U64.max)
    (finFits : stream.fin = true → s.fin_packets.val < Usize.max) :
    s.record_packet time packetBytes stream ⦃ r =>
      let i := (s.head.val + s.len.val) % 128
      r.1 = s.next ∧ Ring r.2 ∧ r.2.len.val = s.len.val + 1 ∧
      r.2.next.val = s.next.val + 1 ∧ r.2.base = s.base ∧ r.2.head = s.head ∧
      r.2.in_flight.val = s.in_flight.val + packetBytes.val ∧
      r.2.sent_bytes.val[i]? = some packetBytes ∧ r.2.sent_stream.val[i]? = some stream.row ∧
      r.2.sent_offset.val[i]? = some stream.offset ∧
      r.2.sent_stream_bytes.val[i]? = some stream.length_bytes ∧
      r.2.sent_fin.val[i]? = some stream.fin ∧ r.2.sent_acknowledged.val[i]? = some false ∧
      r.2.fin_packets.val = s.fin_packets.val + (if stream.fin then 1 else 0) ∧
      (∃ row : Usize, row.val = i ∧
        r.2.sent_acknowledged = s.sent_acknowledged.set row false ∧
        r.2.sent_outstanding = s.sent_outstanding.set row true) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  unfold PacketSpace.record_packet
  simp only [SENT_SLOTS]
  step as ⟨tail, sum⟩
  step as ⟨row, modulo⟩
  have inside : row.val < 128 := by omega
  have finCount : (if stream.fin then s.fin_packets + 1#usize else ok s.fin_packets)
      ⦃ n => n.val = s.fin_packets.val + if stream.fin then 1 else 0 ⦄ := by
    split
    · rename_i fin
      have fits := finFits fin
      step*
    · simp_all [WP.spec_ok]
  step*
  simp_all [Ring]
  refine ⟨by omega, row, by omega, rfl, rfl⟩

/-- All three admission checks for the decoded recording entry point. -/
def RecordRoom (s : PacketSpace) (bytes : U64) : Prop :=
  s.len.val < 128 ∧ s.next.val + 1 < 2 ^ 62 ∧ s.in_flight.val + bytes.val ≤ U64.max

/-- The flight charge is checked by subtraction before either recording path mutates. -/
@[step] theorem fits_flight_spec (s : PacketSpace) (bytes : U64) :
    s.fits_flight bytes ⦃ b => b = true ↔ s.in_flight.val + bytes.val ≤ U64.max ⦄ := by
  unfold PacketSpace.fits_flight
  have ceiling : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  obtain ⟨room, sub, remaining, _⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := s.in_flight) (by rw [ceiling]; scalar_tac))
  simp only [sub, bind_ok, WP.spec_ok, decide_eq_true_eq]
  scalar_tac

/-- RFC 9000 section 12.3: admission is exact, and refusal preserves the entire ring. -/
theorem record_sent_exact (s : PacketSpace) (hr : Ring s) (time bytes stream offset : U64) :
    s.record_sent time bytes stream offset ⦃ r =>
      match r.1 with
      | none => r.2 = s ∧ ¬ RecordRoom s bytes
      | some number =>
        RecordRoom s bytes ∧ number = s.next ∧ Ring r.2 ∧
        r.2.len.val = s.len.val + 1 ∧ r.2.next.val = s.next.val + 1 ∧
        r.2.base = s.base ∧ r.2.head = s.head ∧
        r.2.in_flight.val = s.in_flight.val + bytes.val ∧
        (∃ row : Usize, row.val = (s.head.val + s.len.val) % 128 ∧
          r.2.sent_acknowledged = s.sent_acknowledged.set row false ∧
          r.2.sent_outstanding = s.sent_outstanding.set row true) ⦄ := by
  unfold PacketSpace.record_sent
  step with can_send_spec s hr as ⟨free, admission⟩
  cases free
  · simp_all [RecordRoom, WP.spec_ok]
  · simp only [↓reduceIte]
    obtain ⟨room, fresh⟩ := admission.mp rfl
    step as ⟨fits, charge⟩
    cases fits
    · simp_all [RecordRoom, WP.spec_ok]
    · simp only [↓reduceIte]
      have fitsFlight := charge.mp rfl
      obtain ⟨⟨sent, next⟩, run, number, shape, len, issued, base, head, flight,
        _, _, _, _, _, _, _, statuses⟩ :=
        TableProofs.ok_of_spec (record_packet_spec s time bytes ⟨stream, offset, 0#u64, false⟩
          hr room fresh fitsFlight (fun h => Bool.noConfusion h))
      simp only [run, bind_ok]
      change (ok (some sent, next) : Result (Option U64 × PacketSpace)) ⦃ r => _ ⦄
      rw [WP.spec_ok]
      exact ⟨⟨room, fresh, fitsFlight⟩, number, shape, len, issued, base, head, flight, statuses⟩

/-- A send with room records its next number and updates its flight charge. -/
theorem record_sent_spec (s : PacketSpace) (hr : Ring s) (room : s.len.val < 128)
    (fresh : s.next.val + 1 < 2 ^ 62) (time bytes stream offset : U64)
    (hb : s.in_flight.val + bytes.val ≤ U64.max) :
    s.record_sent time bytes stream offset ⦃ r =>
      r.1 = some s.next ∧ Ring r.2 ∧ r.2.len.val = s.len.val + 1 ∧
      r.2.next.val = s.next.val + 1 ∧ r.2.base = s.base ∧ r.2.head = s.head ∧
      r.2.in_flight.val = s.in_flight.val + bytes.val ⦄ := by
  apply WP.spec_mono (record_sent_exact s hr time bytes stream offset)
  rintro ⟨r, next⟩ facts
  cases r with
  | none => exact False.elim (facts.2 ⟨room, fresh, hb⟩)
  | some n =>
    obtain ⟨_, number, ring, len, nextNumber, base, head, flight, _⟩ := facts
    exact ⟨congrArg some number, ring, len, nextNumber, base, head, flight⟩

attribute [step] can_send_spec record_sent_spec

/-! ## ACK ranges against the ring: the work bound -/

/-- The ring's numbers, packets and next number are unchanged. -/
def SameShape (r s : PacketSpace) : Prop :=
  r.len = s.len ∧ r.head = s.head ∧ r.base = s.base ∧ r.next = s.next

theorem SameShape.ring {r s : PacketSpace} (h : SameShape r s) (hs : Ring s) : Ring r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Ring at *
  rw [h1, h2, h3, h4]
  exact hs

theorem SameShape.trans {a b c : PacketSpace} (h1 : SameShape a b) (h2 : SameShape b c) :
    SameShape a c := by
  obtain ⟨_, _, _, _⟩ := h1
  obtain ⟨_, _, _, _⟩ := h2
  unfold SameShape
  simp_all

/-- How many tracked packet numbers lie below `x`. -/
def below (s : PacketSpace) (x : Nat) : Nat :=
  min (max x s.base.val) (s.base.val + s.len.val) - s.base.val

theorem below_le (s : PacketSpace) (x : Nat) : below s x ≤ s.len.val := by
  unfold below; omega

/-- The physical row of a packet number in the sent ring. -/
def ackSlot (s : PacketSpace) (number : Nat) : Nat :=
  (s.head.val + (number - s.base.val)) % 128

def tracked (s : PacketSpace) (number : Nat) : Prop :=
  s.base.val ≤ number ∧ number < s.base.val + s.len.val

/-- ACK processing preserves eliciting metadata and only sets acknowledged
bits. The flag records exactly the newly acknowledged eliciting rows. -/
structure ElicitingWalk (after before : PacketSpace) (out input : Bool) : Prop where
  shape : SameShape after before
  eliciting : after.sent_eliciting = before.sent_eliciting
  monotone : ∀ row, row < 128 → before.sent_acknowledged.val.getD row false = true →
    after.sent_acknowledged.val.getD row false = true
  result : out = true ↔ input = true ∨ ∃ n, tracked before n ∧
    before.sent_acknowledged.val.getD (ackSlot before n) false = false ∧
    after.sent_acknowledged.val.getD (ackSlot before n) false = true ∧
    before.sent_eliciting.val.getD (ackSlot before n) false = true

theorem ElicitingWalk.refl (s : PacketSpace) (flag : Bool) : ElicitingWalk s s flag flag := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ _ h => h, ?_⟩
  constructor
  · exact Or.inl
  · rintro (h | ⟨_, _, no, yes, _⟩)
    · exact h
    · rw [no] at yes
      contradiction

theorem ElicitingWalk.trans {a b c : PacketSpace} {x y z : Bool}
    (later : ElicitingWalk a b x y) (first : ElicitingWalk b c y z) :
    ElicitingWalk a c x z := by
  have index (n : Nat) : ackSlot b n = ackSlot c n := by
    simp only [ackSlot, first.shape.2.1, first.shape.2.2.1]
  have track (n : Nat) : tracked b n ↔ tracked c n := by
    simp only [tracked, first.shape.1, first.shape.2.2.1]
  have within (n : Nat) : ackSlot c n < 128 := Nat.mod_lt _ (by decide)
  refine ⟨later.shape.trans first.shape, later.eliciting.trans first.eliciting,
    fun row h yes => later.monotone row h (first.monotone row h yes), ?_⟩
  rw [later.result, first.result]
  constructor
  · rintro ((old | ⟨n, hn, no, yes, eliciting⟩) | ⟨n, hn, no, yes, eliciting⟩)
    · exact Or.inl old
    · exact Or.inr ⟨n, hn, no, later.monotone _ (within n) yes, eliciting⟩
    · rw [index] at no yes eliciting
      have unseen : c.sent_acknowledged.val.getD (ackSlot c n) false = false := by
        cases h : c.sent_acknowledged.val.getD (ackSlot c n) false
        · rfl
        · have := first.monotone _ (within n) h
          rw [no] at this
          contradiction
      exact Or.inr ⟨n, (track n).mp hn, unseen, yes,
        by simpa only [first.eliciting] using eliciting⟩
  · rintro (old | ⟨n, hn, no, yes, eliciting⟩)
    · exact Or.inl (Or.inl old)
    · cases mid : b.sent_acknowledged.val.getD (ackSlot c n) false
      · apply Or.inr
        refine ⟨n, (track n).mpr hn, ?_, ?_, ?_⟩
        · simpa only [index] using mid
        · simpa only [index] using yes
        · simpa only [index, first.eliciting] using eliciting
      · exact Or.inl (Or.inr ⟨n, hn, no, mid, eliciting⟩)

/-- Only the counters an acknowledgment walk moves have moved. -/
def Walked (r s : Summary) (count : Nat) (after before : PacketSpace) : Prop :=
  r.visited.val = s.visited.val + count ∧ r.acked.val ≤ s.acked.val + count ∧
    r.eliciting = s.eliciting ∧ r.stream_bytes = s.stream_bytes ∧ r.lost = s.lost ∧
    r.ranges = s.ranges ∧ ElicitingWalk after before r.newly_eliciting s.newly_eliciting

theorem slot_value (s : PacketSpace) (hr : Ring s) (number : U64)
    (lo : s.base.val ≤ number.val) (hi : number.val < s.base.val + s.len.val) :
    s.slot number ⦃ row => row.val = (s.head.val + (number.val - s.base.val)) % 128 ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  unfold PacketSpace.slot
  simp only [SENT_SLOTS]
  step as ⟨i, hi⟩
  have hsmall : i.val < 128 := by omega
  simp only [lift, bind_ok]
  have hc : (UScalar.cast .Usize i).val = i.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp only [h] <;> omega
  step*

theorem slot_spec (s : PacketSpace) (hr : Ring s) (number : U64)
    (lo : s.base.val ≤ number.val) (hi : number.val < s.base.val + s.len.val) :
    s.slot number ⦃ row => row.val < 128 ⦄ := by
  apply WP.spec_mono (slot_value s hr number lo hi)
  intro row index
  rw [index]
  exact Nat.mod_lt _ (by decide)

attribute [step] slot_spec

theorem release_exact (s : PacketSpace) (bytes : U64) :
    s.release bytes ⦃ r =>
      r = { s with in_flight := r.in_flight } ∧
        r.in_flight.val = s.in_flight.val - bytes.val ⦄ := by
  unfold PacketSpace.release
  split
  · step*
  · have : s.in_flight.val ≤ bytes.val := by scalar_tac
    simp [Nat.sub_eq_zero_of_le this]

attribute [step] release_exact

theorem release_spec (s : PacketSpace) (bytes : U64) :
    s.release bytes ⦃ r => SameShape r s ∧ r.in_flight.val ≤ s.in_flight.val ⦄ := by
  apply WP.spec_mono (release_exact s bytes)
  intro r ⟨state, charge⟩
  refine ⟨?_, by omega⟩
  unfold SameShape
  rw [state]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every visit counts once. The first ACK marks exactly its row, and only
an outstanding row releases flight. The rest of the packet space is framed. -/
def RowAcknowledged (s : PacketSpace) (summary : Summary) (row : Usize) (number : U64)
    (space : PacketSpace) (stats : Summary) : Prop :=
  stats = { summary with
    visited := stats.visited
    acked := stats.acked
    newly_eliciting := stats.newly_eliciting
    newly := stats.newly } ∧
  stats.visited.val = summary.visited.val + 1 ∧
  (if s.sent_acknowledged.val.getD row.val false then
    space = s ∧ stats.acked = summary.acked
  else if s.sent_outstanding.val.getD row.val false then
    space = { s with
      sent_acknowledged := s.sent_acknowledged.set row true
      sent_outstanding := s.sent_outstanding.set row false
      in_flight := space.in_flight } ∧
      stats.acked.val = summary.acked.val + 1 ∧
      space.in_flight.val = s.in_flight.val - (s.sent_bytes.val.getD row.val 0#u64).val
  else
    space = { s with sent_acknowledged := s.sent_acknowledged.set row true } ∧
      stats.acked.val = summary.acked.val + 1) ∧
  (if s.sent_acknowledged.val.getD row.val false then
    stats.newly_eliciting = summary.newly_eliciting ∧ stats.newly = summary.newly
  else stats.newly_eliciting =
    (summary.newly_eliciting || s.sent_eliciting.val.getD row.val false) ∧ stats.newly = number)

theorem acknowledge_exact (s : PacketSpace) (hr : Ring s) (number : U64) (summary : Summary)
    (lo : s.base.val ≤ number.val) (hi : number.val < s.base.val + s.len.val)
    (hv : summary.visited.val < U64.max)
    (ha : s.sent_acknowledged.val.getD ((s.head.val + (number.val - s.base.val)) % 128) false = false →
      summary.acked.val < U64.max) :
    s.acknowledge number summary ⦃ r =>
      ∃ row : Usize, row.val = (s.head.val + (number.val - s.base.val)) % 128 ∧
        RowAcknowledged s summary row number r.1 r.2 ⦄ := by
  unfold PacketSpace.acknowledge
  step with slot_value s hr number lo hi as ⟨row, index⟩
  have within : row.val < 128 := index ▸ Nat.mod_lt _ (by decide)
  step as ⟨visited, incremented⟩
  step as ⟨acknowledged, readAck⟩
  have ackBit : s.sent_acknowledged.val.getD row.val false = acknowledged := by
    rw [List.getD, List.getElem?_eq_getElem (by simpa using within), ← readAck]
    rfl
  split
  · rename_i seen
    simp only [WP.spec_ok]
    refine ⟨row, index, ?_⟩
    unfold RowAcknowledged
    rw [ackBit, ite_eq_left seen, ite_eq_left seen]
    exact ⟨rfl, incremented, ⟨rfl, rfl⟩, rfl, rfl⟩
  · rename_i fresh
    have counterFits : summary.acked.val < U64.max := by
      apply ha
      rw [← index, ackBit]
      exact Bool.eq_false_iff.mpr fresh
    step as ⟨_, writeBack, _, recorded⟩
    step as ⟨acked, counted⟩
    step as ⟨eliciting, readEliciting⟩
    have elicitingBit : s.sent_eliciting.val.getD row.val false = eliciting := by
      rw [List.getD, List.getElem?_eq_getElem (by simpa using within), ← readEliciting]
      rfl
    have flagRun : (if eliciting then ok true else ok summary.newly_eliciting) =
        ok (summary.newly_eliciting || eliciting) := by cases eliciting <;> simp
    rw [flagRun, bind_ok]
    step as ⟨outstanding, readFlight⟩
    have flightBit : s.sent_outstanding.val.getD row.val false = outstanding := by
      rw [List.getD, List.getElem?_eq_getElem (by simpa using within), ← readFlight]
      rfl
    split
    · rename_i inFlight
      step as ⟨flightRows, marked⟩
      step as ⟨bytes, readBytes⟩
      step as ⟨after, exactState, exactFlight⟩
      have charge : s.sent_bytes.val.getD row.val 0#u64 = bytes := by
        rw [List.getD, List.getElem?_eq_getElem (by simpa using within), ← readBytes]
        rfl
      refine ⟨row, index, ?_⟩
      unfold RowAcknowledged
      rw [ackBit, ite_eq_right fresh, flightBit, ite_eq_left inFlight, charge, ite_eq_right fresh]
      exact ⟨rfl, incremented, ⟨by simpa [recorded, marked] using exactState, counted, exactFlight⟩,
        by rw [elicitingBit], rfl⟩
    · rename_i noFlight
      simp only [WP.spec_ok]
      refine ⟨row, index, ?_⟩
      unfold RowAcknowledged
      rw [ackBit, ite_eq_right fresh, flightBit, ite_eq_right noFlight, ite_eq_right fresh]
      exact ⟨rfl, incremented, ⟨by rw [recorded], counted⟩,
        by rw [elicitingBit], rfl⟩

theorem array_getD_set {T : Type} {capacity : Usize} (a : Array T capacity) (i : Nat)
    (row : Usize) (within : i < capacity.val) (value fallback : T) :
    (a.set row value).val.getD i fallback =
      if i = row.val then value else a.val.getD i fallback := by
  rw [Array.set_val_eq]
  by_cases eq : i = row.val
  · subst eq
    simp [List.getD, List.getElem?_set_self (by simpa using within : row.val < a.val.length)]
  · simp [List.getD, eq, List.getElem?_set_ne (Ne.symm eq)]

private theorem RowAcknowledged.walk {s : PacketSpace} {summary : Summary} {row : Usize}
    {number : U64} {space : PacketSpace} {stats : Summary}
    (observation : RowAcknowledged s summary row number space stats) :
    SameShape space s ∧
      stats.visited.val = summary.visited.val + 1 ∧
      stats.acked.val ≤ summary.acked.val + 1 ∧
      stats.eliciting = summary.eliciting ∧ stats.stream_bytes = summary.stream_bytes ∧
      stats.lost = summary.lost ∧ stats.ranges = summary.ranges ∧
      stats.newly_eliciting = (summary.newly_eliciting ||
        (!s.sent_acknowledged.val.getD row.val false && s.sent_eliciting.val.getD row.val false)) := by
  obtain ⟨framed, visited, effect, recovery⟩ := observation
  have flag : stats.newly_eliciting = (summary.newly_eliciting ||
      (!s.sent_acknowledged.val.getD row.val false && s.sent_eliciting.val.getD row.val false)) := by
    split at recovery
    · rename_i seen
      simp only [seen, Bool.not_true, Bool.false_and, Bool.or_false]
      exact recovery.1
    · rename_i unseen
      simp only [Bool.eq_false_iff.mpr unseen, Bool.not_false, Bool.true_and]
      exact recovery.1
  have walk (bound : stats.acked.val ≤ summary.acked.val + 1) :
      stats.visited.val = summary.visited.val + 1 ∧
      stats.acked.val ≤ summary.acked.val + 1 ∧
      stats.eliciting = summary.eliciting ∧ stats.stream_bytes = summary.stream_bytes ∧
      stats.lost = summary.lost ∧ stats.ranges = summary.ranges ∧
      stats.newly_eliciting = (summary.newly_eliciting ||
        (!s.sent_acknowledged.val.getD row.val false && s.sent_eliciting.val.getD row.val false)) := by
    refine ⟨visited, bound, ?_, ?_, ?_, ?_, flag⟩
    all_goals rw [framed]
  split at effect
  · obtain ⟨state, count⟩ := effect
    refine ⟨?_, walk ?_⟩
    · rw [state]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [count]; omega
  · split at effect
    · obtain ⟨state, count, _⟩ := effect
      refine ⟨?_, walk (Nat.le_of_eq count)⟩
      rw [state]; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨state, count⟩ := effect
      refine ⟨?_, walk (Nat.le_of_eq count)⟩
      rw [state]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem RowAcknowledged.walk_tracked {s : PacketSpace} {summary : Summary} {row : Usize}
    {number : U64} {space : PacketSpace} {stats : Summary}
    (observation : RowAcknowledged s summary row number space stats)
    (hit : tracked s number.val) (index : row.val = ackSlot s number.val) :
    SameShape space s ∧ Walked stats summary 1 space s := by
  obtain ⟨shape, visited, count, eliciting, bytes, lost, ranges, _⟩ := observation.walk
  obtain ⟨_, _, effect, recovery⟩ := observation
  have walk (flag : ElicitingWalk space s stats.newly_eliciting summary.newly_eliciting) :
      Walked stats summary 1 space s :=
    ⟨visited, count, eliciting, bytes, lost, ranges, flag⟩
  have fresh (shape : SameShape space s)
      (metadata : space.sent_eliciting = s.sent_eliciting)
      (ack : space.sent_acknowledged = s.sent_acknowledged.set row true)
      (no : s.sent_acknowledged.val.getD row.val false = false)
      (flag : stats.newly_eliciting =
        (summary.newly_eliciting || s.sent_eliciting.val.getD row.val false)) :
      ElicitingWalk space s stats.newly_eliciting summary.newly_eliciting := by
    refine ⟨shape, metadata, ?_, ?_⟩
    · intro i within yes
      rw [ack, array_getD_set _ _ _ within]
      split
      · rfl
      · exact yes
    · rw [flag, Bool.or_eq_true]
      constructor
      · rintro (old | eliciting)
        · exact Or.inl old
        · refine Or.inr ⟨number.val, hit, ?_, ?_, ?_⟩
          · simpa only [← index] using no
          · rw [ack, array_getD_set s.sent_acknowledged (ackSlot s number.val) row
              (Nat.mod_lt _ (by decide)) true false, ← index, ite_eq_left rfl]
          · simpa only [← index] using eliciting
      · rintro (old | ⟨n, _, unseen, seen, eliciting⟩)
        · exact Or.inl old
        · rw [ack, array_getD_set s.sent_acknowledged (ackSlot s n) row
            (Nat.mod_lt _ (by decide)) true false] at seen
          split at seen
          · rename_i same
            exact Or.inr (same ▸ eliciting)
          · rw [unseen] at seen
            contradiction
  split at effect
  · rename_i seen
    obtain ⟨state, count⟩ := effect
    rw [ite_eq_left seen] at recovery
    refine ⟨shape, walk ?_⟩
    rw [state, recovery.1]
    exact ElicitingWalk.refl _ _
  · rename_i no
    have unseen := Bool.eq_false_iff.mpr no
    rw [ite_eq_right no] at recovery
    split at effect
    · obtain ⟨state, count, _⟩ := effect
      exact ⟨shape, walk
        (fresh shape (by rw [state]) (by rw [state]) unseen recovery.1)⟩
    · obtain ⟨state, count⟩ := effect
      exact ⟨shape, walk
        (fresh shape (by rw [state]) (by rw [state]) unseen recovery.1)⟩

/-- RFC 9000 section 13.1: acknowledging one tracked number visits one row
and newly acknowledges at most one packet. -/
theorem acknowledge_spec (s : PacketSpace) (hr : Ring s) (number : U64) (summary : Summary)
    (lo : s.base.val ≤ number.val) (hi : number.val < s.base.val + s.len.val)
    (hv : summary.visited.val < U64.max) (ha : summary.acked.val < U64.max) :
    s.acknowledge number summary ⦃ r => SameShape r.1 s ∧ Walked r.2 summary 1 r.1 s ⦄ := by
  apply WP.spec_mono (acknowledge_exact s hr number summary lo hi hv (fun _ => ha))
  rintro _ ⟨row, index, observation⟩
  exact observation.walk_tracked ⟨lo, hi⟩ index

attribute [step] acknowledge_spec

/-- An ACK of a retained lost packet marks its verdict while preserving its
STREAM range and FIN. Its bytes have already left flight accounting. -/
theorem acknowledge_after_loss_spec (s : PacketSpace) (summary : Summary) (number : U64)
    (ring : Ring s) (lo : s.base.val ≤ number.val) (hi : number.val < s.base.val + s.len.val)
    (lost : s.sent_outstanding.val[(s.head.val + (number.val - s.base.val)) % 128]? = some false)
    (fresh : s.sent_acknowledged.val[(s.head.val + (number.val - s.base.val)) % 128]? = some false)
    (visitedFits : summary.visited.val < U64.max) (ackedFits : summary.acked.val < U64.max) :
    s.acknowledge number summary ⦃ r =>
      ∃ row : Usize, row.val = (s.head.val + (number.val - s.base.val)) % 128 ∧
        r.1 = { s with sent_acknowledged := s.sent_acknowledged.set row true } ∧
        r.2.acked.val = summary.acked.val + 1 ∧ r.2.visited.val = summary.visited.val + 1 ∧
        r.2.newly_eliciting = (summary.newly_eliciting || s.sent_eliciting.val.getD row.val false) ∧ r.2.newly = number ⦄ := by
  apply WP.spec_mono (acknowledge_exact s ring number summary lo hi visitedFits (fun _ => ackedFits))
  rintro ⟨space, stats⟩ ⟨row, index, observation⟩
  obtain ⟨_, visited, effect, recovery⟩ := observation
  have unacked : s.sent_acknowledged.val.getD row.val false = false := by
    simp only [List.getD, index, fresh, Option.getD_some]
  have noFlight : s.sent_outstanding.val.getD row.val false = false := by
    simp only [List.getD, index, lost, Option.getD_some]
  rw [unacked, noFlight] at effect
  simp only [unacked, Bool.false_eq_true, ↓reduceIte] at recovery
  exact ⟨row, index, effect.1, effect.2, visited, recovery⟩

/-- A repeated ACK of a retained acknowledged row preserves the entire
packet space and counts only the visit. -/
theorem acknowledge_duplicate_spec (s : PacketSpace) (summary : Summary) (number : U64)
    (ring : Ring s) (lo : s.base.val ≤ number.val) (hi : number.val < s.base.val + s.len.val)
    (seen : s.sent_acknowledged.val[(s.head.val + (number.val - s.base.val)) % 128]? = some true)
    (visitedFits : summary.visited.val < U64.max) :
    s.acknowledge number summary ⦃ r =>
      r.1 = s ∧ r.2.acked = summary.acked ∧ r.2.visited.val = summary.visited.val + 1 ∧
      r.2.newly_eliciting = summary.newly_eliciting ∧ r.2.newly = summary.newly ⦄ := by
  have alreadyAcked : s.sent_acknowledged.val.getD
      ((s.head.val + (number.val - s.base.val)) % 128) false = true := by
    simp only [List.getD, seen, Option.getD_some]
  apply WP.spec_mono (acknowledge_exact s ring number summary lo hi visitedFits ?_)
  · rintro ⟨space, stats⟩ ⟨row, index, observation⟩
    obtain ⟨_, visited, effect, recovery⟩ := observation
    rw [index, alreadyAcked] at effect
    simp only [index, alreadyAcked, ↓reduceIte] at recovery
    exact ⟨effect.1, effect.2, visited, recovery⟩
  · intro first
    rw [alreadyAcked] at first
    contradiction

/-- Marking ACK ranges leaves the sent metadata and the receive state intact.
On tracked packets the acknowledged bit is set exactly on the covered numbers
and only those numbers can leave flight. -/
structure Marks (after before : PacketSpace) (covered : Nat → Prop) : Prop where
  frame : after = { before with
    sent_acknowledged := after.sent_acknowledged,
    sent_outstanding := after.sent_outstanding,
    in_flight := after.in_flight }
  acked : ∀ n, tracked before n →
    (after.sent_acknowledged.val.getD (ackSlot before n) false = true ↔
      before.sent_acknowledged.val.getD (ackSlot before n) false = true ∨ covered n)
  outstanding : ∀ n, tracked before n →
    (after.sent_outstanding.val.getD (ackSlot before n) false = true ↔
      before.sent_outstanding.val.getD (ackSlot before n) false = true ∧ ¬ covered n)
  flight : after.in_flight.val ≤ before.in_flight.val

theorem Marks.shape {a b : PacketSpace} {p : Nat → Prop} (h : Marks a b p) : SameShape a b := by
  unfold SameShape
  rw [h.frame]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem SameShape.ackSlot {a b : PacketSpace} (h : SameShape a b) (n : Nat) :
    QuicShapeProofs.ackSlot a n = QuicShapeProofs.ackSlot b n := by
  simp only [QuicShapeProofs.ackSlot, h.2.1, h.2.2.1]

theorem SameShape.tracked {a b : PacketSpace} (h : SameShape a b) (n : Nat) :
    QuicShapeProofs.tracked a n ↔ QuicShapeProofs.tracked b n := by
  simp only [QuicShapeProofs.tracked, h.1, h.2.2.1]

theorem Marks.congr {a b : PacketSpace} {p q : Nat → Prop} (h : Marks a b p)
    (eq : ∀ n, tracked b n → (p n ↔ q n)) : Marks a b q := by
  refine ⟨h.frame, ?_, ?_, h.flight⟩
  · intro n hn
    rw [h.acked n hn, eq n hn]
  · intro n hn
    rw [h.outstanding n hn, eq n hn]

theorem Marks.none (s : PacketSpace) {p : Nat → Prop}
    (empty : ∀ n, tracked s n → ¬ p n) : Marks s s p := by
  refine ⟨by cases s; rfl, ?_, ?_, le_rfl⟩ <;> intro n hn <;> simp [empty n hn]

theorem Marks.trans {a b c : PacketSpace} {p q : Nat → Prop}
    (later : Marks a b q) (first : Marks b c p) : Marks a c (fun n => p n ∨ q n) := by
  have shape := first.shape
  refine ⟨?_, ?_, ?_, Nat.le_trans later.flight first.flight⟩
  · have step := later.frame
    rw [first.frame] at step
    exact step
  · intro n hn
    have h := later.acked n ((shape.tracked n).mpr hn)
    rw [shape.ackSlot n, first.acked n hn] at h
    exact h.trans or_assoc
  · intro n hn
    have h := later.outstanding n ((shape.tracked n).mpr hn)
    rw [shape.ackSlot n, first.outstanding n hn] at h
    simpa only [not_or, and_assoc] using h

private theorem ackSlot_inj (s : PacketSpace) (hr : Ring s) {a b : Nat}
    (ha : tracked s a) (hb : tracked s b) (eq : ackSlot s a = ackSlot s b) : a = b := by
  obtain ⟨hlen, hhead, _, _⟩ := hr
  unfold tracked at ha hb
  unfold ackSlot at eq
  omega

private theorem row_marks (s : PacketSpace) (hr : Ring s) (number : Nat) (hit : tracked s number)
    (summary : Summary) (row : Usize) (index : row.val = ackSlot s number)
    (space : PacketSpace) (stats : Summary) {packet : U64}
    (h : RowAcknowledged s summary row packet space stats)
    (consistent : s.sent_acknowledged.val.getD row.val false = true →
      s.sent_outstanding.val.getD row.val false = false) :
    Marks space s (· = number) := by
  obtain ⟨_, _, effect, _⟩ := h
  have same (n : Nat) (hn : tracked s n) : ackSlot s n = row.val ↔ n = number := by
    rw [index]
    exact ⟨ackSlot_inj s hr hn hit, congrArg _⟩
  have within (n : Nat) : ackSlot s n < 128 := Nat.mod_lt _ (by decide)
  split at effect
  · rename_i seen
    obtain ⟨state, _⟩ := effect
    subst space
    refine ⟨by cases s; rfl, ?_, ?_, le_rfl⟩
    · intro n _
      constructor
      · exact Or.inl
      · rintro (known | rfl)
        · exact known
        · rwa [← index]
    · intro n _
      constructor
      · intro live
        refine ⟨live, ?_⟩
        rintro rfl
        rw [← index, consistent seen] at live
        contradiction
      · exact And.left
  · rename_i fresh
    split at effect
    · obtain ⟨state, _, charge⟩ := effect
      have ack := congrArg PacketSpace.sent_acknowledged state
      have out := congrArg PacketSpace.sent_outstanding state
      change space.sent_acknowledged = s.sent_acknowledged.set row true at ack
      change space.sent_outstanding = s.sent_outstanding.set row false at out
      refine ⟨by rw [ack, out]; exact state, ?_, ?_, by omega⟩
      · intro n hn
        rw [ack, array_getD_set _ _ _ (within n)]
        simp only [same n hn]
        by_cases eq : n = number <;> simp [eq]
      · intro n hn
        rw [out, array_getD_set _ _ _ (within n)]
        simp only [same n hn]
        by_cases eq : n = number <;> simp [eq]
    · rename_i settled
      obtain ⟨state, _⟩ := effect
      refine ⟨by rw [state], ?_, ?_, by rw [state]⟩
      · intro n hn
        rw [state, array_getD_set _ _ _ (within n)]
        simp only [same n hn]
        by_cases eq : n = number <;> simp [eq]
      · intro n _
        rw [state]
        by_cases eq : n = number
        · subst n
          simpa only [← index, not_true_eq_false, and_false, iff_false] using settled
        · simp [eq]

/-- A tracked row with an observed ACK has already left flight. -/
def AckConsistent (s : PacketSpace) : Prop :=
  ∀ n, tracked s n → s.sent_acknowledged.val.getD (ackSlot s n) false = true →
    s.sent_outstanding.val.getD (ackSlot s n) false = false

/-- A successful record initializes its own status bits and leaves each
earlier tracked packet's status intact. -/
theorem record_sent_statuses (s : PacketSpace) (hr : Ring s) (time bytes stream offset : U64)
    (fits : RecordRoom s bytes) :
    s.record_sent time bytes stream offset ⦃ r =>
      r.1 = some s.next ∧ Ring r.2 ∧ r.2.in_flight.val = s.in_flight.val + bytes.val ∧
      r.2.len.val = s.len.val + 1 ∧ r.2.next.val = s.next.val + 1 ∧
      ∀ n, tracked r.2 n →
        r.2.sent_acknowledged.val.getD (ackSlot r.2 n) false =
          (if n = s.next.val then false else s.sent_acknowledged.val.getD (ackSlot s n) false) ∧
        r.2.sent_outstanding.val.getD (ackSlot r.2 n) false =
          (if n = s.next.val then true else s.sent_outstanding.val.getD (ackSlot s n) false) ⦄ := by
  apply WP.spec_mono (record_sent_exact s hr time bytes stream offset)
  rintro ⟨result, after⟩ facts
  cases result with
  | none => exact False.elim (facts.2 fits)
  | some number =>
    obtain ⟨_, sent, ring, len, next, base, head, charge, row, index, ack, flight⟩ := facts
    change after.base = s.base at base
    change after.head = s.head at head
    change after.len.val = s.len.val + 1 at len
    change after.sent_acknowledged = s.sent_acknowledged.set row false at ack
    change after.sent_outstanding = s.sent_outstanding.set row true at flight
    have placed : row.val = ackSlot after s.next.val := by
      simp only [ackSlot, head, base, index]
      rw [← hr.2.2.1, Nat.add_sub_cancel_left]
    have newTracked : tracked after s.next.val := by
      unfold tracked
      rw [base, len]
      have := hr.2.2.1
      omega
    refine ⟨congrArg some sent, ring, charge, len, next, ?_⟩
    intro n hn
    have same : ackSlot after n = row.val ↔ n = s.next.val := by
      rw [placed]
      exact ⟨ackSlot_inj after ring hn newTracked, congrArg _⟩
    have oldIndex : ackSlot after n = ackSlot s n := by
      simp only [ackSlot, head, base]
    have within : ackSlot after n < 128 := Nat.mod_lt _ (by decide)
    rw [ack, flight, array_getD_set _ _ _ within, array_getD_set _ _ _ within]
    simp only [same]
    rw [oldIndex]
    exact ⟨rfl, rfl⟩

theorem Marks.consistent {a b : PacketSpace} {p : Nat → Prop} (h : Marks a b p)
    (before : AckConsistent b) : AckConsistent a := by
  intro n hn acked
  have track := (h.shape.tracked n).mp hn
  rw [h.shape.ackSlot n, h.acked n track] at acked
  rw [h.shape.ackSlot n, Bool.eq_false_iff]
  intro live
  obtain ⟨outstanding, uncovered⟩ := (h.outstanding n track).mp live
  rcases acked with old | hit
  · rw [before n track old] at outstanding
    contradiction
  · exact uncovered hit

private theorem mark_range_loop_refines (s : PacketSpace) (hr : Ring s) (summary : Summary)
    (number top : U64) (lo : s.base.val ≤ number.val) (hi : top.val < s.base.val + s.len.val)
    (hv : summary.visited.val + (top.val + 1 - number.val) ≤ U64.max)
    (ha : summary.acked.val + (top.val + 1 - number.val) ≤ U64.max) :
    s.mark_range_loop summary number top ⦃ r =>
      SameShape r.1 s ∧ Walked r.2 summary (top.val + 1 - number.val) r.1 s ∧
        (AckConsistent s → Marks r.1 s (fun n => number.val ≤ n ∧ n ≤ top.val)) ⦄ := by
  generalize hk : top.val + 1 - number.val = k
  induction k using Nat.strong_induction_on generalizing s summary number with
  | _ k ih =>
    unfold PacketSpace.mark_range_loop
    split
    · rename_i hle
      have hle' : number.val ≤ top.val := by scalar_tac
      have hring := hr
      obtain ⟨h1, h2, h3, h4⟩ := hr
      obtain ⟨⟨s1, sum1⟩, run, row, index, effect⟩ := TableProofs.ok_of_spec
        (acknowledge_exact s hring number summary lo (by omega) (by omega) (fun _ => by omega))
      change RowAcknowledged s summary row number s1 sum1 at effect
      obtain ⟨hshape, hwalk⟩ := effect.walk_tracked ⟨lo, by omega⟩ index
      have one (consistent : AckConsistent s) : Marks s1 s (· = number.val) :=
        row_marks s hring number.val ⟨lo, by omega⟩ summary row index s1 sum1 effect (by
          rw [index]
          exact consistent number.val ⟨lo, by omega⟩)
      rw [run, bind_ok]
      step as ⟨n1, hn1⟩
      have hring1 : Ring s1 := hshape.ring hring
      obtain ⟨e1, e2, e3, e4⟩ := hshape
      obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hwalk
      have step1 := ih (top.val + 1 - n1.val) (by omega) s1 hring1 sum1 n1
        (by rw [e3]; omega) (by rw [e1, e3]; omega) (by omega) (by omega) rfl
      apply WP.spec_mono step1
      intro r ⟨hs, ⟨x1, x2, x3, x4, x5, x6, x7⟩, marked⟩
      refine ⟨hs.trans ⟨e1, e2, e3, e4⟩,
        ⟨by omega, by omega, x3.trans w3, x4.trans w4, x5.trans w5, x6.trans w6, x7.trans w7⟩, ?_⟩
      intro consistent
      apply ((marked ((one consistent).consistent consistent)).trans (one consistent)).congr
      intro n _
      omega
    · rename_i hgt
      have : top.val + 1 - number.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨by omega, by omega, rfl, rfl, rfl, rfl, ElicitingWalk.refl _ _⟩, ?_⟩
      intro _
      apply Marks.none
      intro n _ hn
      omega

theorem mark_range_loop_spec (s : PacketSpace) (hr : Ring s) (summary : Summary)
    (number top : U64) (lo : s.base.val ≤ number.val) (hi : top.val < s.base.val + s.len.val)
    (hv : summary.visited.val + (top.val + 1 - number.val) ≤ U64.max)
    (ha : summary.acked.val + (top.val + 1 - number.val) ≤ U64.max) :
    s.mark_range_loop summary number top ⦃ r =>
      SameShape r.1 s ∧ Walked r.2 summary (top.val + 1 - number.val) r.1 s ⦄ :=
  WP.spec_mono (mark_range_loop_refines s hr summary number top lo hi hv ha)
    (fun _ h => ⟨h.1, h.2.1⟩)

attribute [step] mark_range_loop_spec

theorem mark_range_finish (s : PacketSpace) (hr : Ring s) (summary : Summary)
    (number top : U64) (count : Nat) (lo : s.base.val ≤ number.val)
    (hi : top.val < s.base.val + s.len.val)
    (hv : summary.visited.val + 128 ≤ U64.max) (ha : summary.acked.val + 128 ≤ U64.max)
    (hcount : top.val + 1 - number.val = count) :
    s.mark_range_loop summary number top ⦃ r =>
      SameShape r.1 s ∧ Walked r.2 summary count r.1 s ⦄ := by
  have hs := hr
  obtain ⟨h1, _, _, _⟩ := hs
  rw [← hcount]
  exact mark_range_loop_spec s hr summary number top lo hi (by omega) (by omega)

/-- RFC 9000 sections 13.1 and 21.9: marking one ACK range visits exactly
the tracked packet numbers in it, `below s (high + 1) - below s low`, and
newly acknowledges at most that many. The ring keeps its shape. -/
theorem mark_range_refines (s : PacketSpace) (hr : Ring s) (low high : U64) (summary : Summary)
    (hv : summary.visited.val + 128 ≤ U64.max) (ha : summary.acked.val + 128 ≤ U64.max) :
    s.mark_range low high summary ⦃ r =>
      SameShape r.1 s ∧ Walked r.2 summary (below s (high.val + 1) - below s low.val) r.1 s ∧
        (AckConsistent s → Marks r.1 s (fun n => low.val ≤ n ∧ n ≤ high.val)) ⦄ := by
  have hring := hr
  obtain ⟨h1, h2, h3, h4⟩ := hr
  unfold PacketSpace.mark_range
  split
  · rename_i hz
    have : s.len.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, rfl, rfl, rfl, rfl, ElicitingWalk.refl _ _⟩, fun _ => Marks.none s ?_⟩
    · simp only [below, this]; omega
    · simp only [below, this]; omega
    · intro n hn
      unfold tracked at hn
      omega
  · rename_i hnz
    have hlen : 0 < s.len.val := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = s.len.val := by
      rw [hi]
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      apply Nat.mod_eq_of_lt
      omega
    step as ⟨i1, hi1⟩
    step as ⟨last, hlast⟩
    have hlastv : last.val = s.base.val + s.len.val - 1 := by omega
    split
    · rename_i outside
      simp only [WP.spec_ok]
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, rfl, rfl, rfl, rfl, ElicitingWalk.refl _ _⟩, fun _ => Marks.none s ?_⟩
      · simp only [below]; scalar_tac
      · simp only [below]; scalar_tac
      · intro n hn hit
        unfold tracked at hn
        scalar_tac
    · split
      · rename_i outside
        simp only [WP.spec_ok]
        refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, rfl, rfl, rfl, rfl, ElicitingWalk.refl _ _⟩, fun _ => Marks.none s ?_⟩
        · simp only [below]; scalar_tac
        · simp only [below]; scalar_tac
        · intro n hn hit
          unfold tracked at hn
          scalar_tac
      · rename_i hlow hhigh
        have hl : low.val ≤ last.val := by scalar_tac
        have hh : s.base.val ≤ high.val := by scalar_tac
        have finish (start stop : U64) (lo : s.base.val ≤ start.val)
            (hi : stop.val < s.base.val + s.len.val)
            (count : stop.val + 1 - start.val = below s (high.val + 1) - below s low.val)
            (clip : ∀ n, tracked s n → (start.val ≤ n ∧ n ≤ stop.val ↔ low.val ≤ n ∧ n ≤ high.val)) :
            s.mark_range_loop summary start stop ⦃ r =>
              SameShape r.1 s ∧ Walked r.2 summary (below s (high.val + 1) - below s low.val) r.1 s ∧
                (AckConsistent s → Marks r.1 s (fun n => low.val ≤ n ∧ n ≤ high.val)) ⦄ := by
          apply WP.spec_mono (mark_range_loop_refines s hring summary start stop lo hi
            (by omega) (by omega))
          intro r ⟨shape, walk, marks⟩
          exact ⟨shape, count ▸ walk, fun consistent => (marks consistent).congr clip⟩
        split <;> split <;> simp only [bind_ok] <;>
          apply finish _ _ (by scalar_tac) (by scalar_tac)
        all_goals first | (simp only [below]; scalar_tac) |
          (intro n hn; unfold tracked at hn; scalar_tac)

theorem mark_range_spec (s : PacketSpace) (hr : Ring s) (low high : U64) (summary : Summary)
    (hv : summary.visited.val + 128 ≤ U64.max) (ha : summary.acked.val + 128 ≤ U64.max) :
    s.mark_range low high summary ⦃ r =>
      SameShape r.1 s ∧ Walked r.2 summary (below s (high.val + 1) - below s low.val) r.1 s ⦄ :=
  WP.spec_mono (mark_range_refines s hr low high summary hv ha)
    (fun _ h => ⟨h.1, h.2.1⟩)

attribute [step] mark_range_spec

/-! ## Variable-length integers -/

theorem read_varint_loop_spec (buf : Slice U8) (start length : Usize) (value : U64) (i : Usize)
    (hi1 : 1 ≤ i.val) (hil : i.val ≤ length.val) (hl : length.val ≤ 8)
    (hb : start.val + length.val ≤ buf.length) (hv : value.val < 2 ^ (8 * i.val - 2)) :
    read_varint_loop buf start length value i ⦃ v => v.val < 2 ^ (8 * length.val - 2) ⦄ := by
  generalize hk : length.val - i.val = k
  induction k using Nat.strong_induction_on generalizing value i with
  | _ k ih =>
    unfold read_varint_loop
    split
    · rename_i hlt
      have hlt' : i.val < length.val := by scalar_tac
      have hsmall : value.val < 2 ^ 54 :=
        lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
      step as ⟨i1, hi1v, _⟩
      have hshift : i1.val = value.val * 256 := by
        rw [hi1v]
        have e8 : value.val <<< 8 = value.val * 256 := by
          simp [Nat.shiftLeft_eq]
        rw [e8]
        apply Nat.mod_eq_of_lt
        simp only [U64.size, U64.numBits, UScalarTy.numBits]
        omega
      step as ⟨i2, hi2⟩
      step as ⟨byte, hbyte⟩
      simp only [lift, bind_ok]
      have hbound : (i1 ||| UScalar.cast .U64 byte).val < 2 ^ (8 * (i.val + 1) - 2) := by
        simp only [UScalar.val_or]
        apply Nat.or_lt_two_pow
        · rw [hshift]
          have h1 : 8 * (i.val + 1) - 2 = (8 * i.val - 2) + 8 := by omega
          rw [h1, Nat.pow_add]
          have := hv
          omega
        · simp only [UScalar.cast_val_eq, UScalarTy.numBits]
          have hb8 : byte.val < 256 := by scalar_tac
          have : byte.val % 2 ^ 64 = byte.val := Nat.mod_eq_of_lt (by omega)
          rw [this]
          calc byte.val < 2 ^ 8 := by simpa using hb8
            _ ≤ 2 ^ (8 * (i.val + 1) - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      step as ⟨i5, hi5⟩
      exact ih (length.val - i5.val) (by omega) _ i5 (by omega) (by omega) (by rw [hi5]; exact hbound)
        rfl
    · rename_i hge
      have : i.val = length.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← this]
      exact hv

/-- RFC 9000 section 16: a variable-length integer that is read ends after
its start, inside the buffer, and is below 2^62. -/
theorem read_varint_spec (buf : Slice U8) (start : Usize) :
    read_varint buf start ⦃ o => ∀ v e, o = some (v, e) →
      start.val < e.val ∧ e.val ≤ buf.length ∧ e.val ≤ start.val + 8 ∧ v.val < 2 ^ 62 ⦄ := by
  unfold read_varint
  dsimp only
  split
  · simp
  · rename_i hlt
    have hlt' : start.val < buf.length := by scalar_tac
    step as ⟨first, hfirst⟩
    step as ⟨i1, hi1v⟩
    have hi1 : i1.val ≤ 3 := by
      have : first.val < 256 := by scalar_tac
      have h6 : i1.val = first.val / 64 := by
        rw [hi1v]
        simp [Nat.shiftRight_eq_div_pow]
      omega
    step as ⟨length, hlen, _⟩
    · rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    have hlenv : length.val = 2 ^ i1.val := by
      rw [hlen]
      simp only [Nat.shiftLeft_eq, one_mul]
      apply Nat.mod_eq_of_lt
      have : 2 ^ i1.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hi1
      have : 2 ^ 3 < Usize.size := by scalar_tac
      omega
    have hl8 : length.val ≤ 8 := by
      rw [hlenv]
      calc 2 ^ i1.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hi1
        _ = 8 := by decide
    have hl1 : 1 ≤ length.val := by rw [hlenv]; exact Nat.one_le_two_pow
    step as ⟨i3, hi3⟩
    split
    · simp
    · rename_i hfits
      have hfits' : length.val ≤ buf.length - start.val := by scalar_tac
      simp only [lift, bind_ok]
      have hv0 : (UScalar.cast .U64 (first &&& 63#u8)).val < 2 ^ (8 * (1#usize).val - 2) := by
        simp only [UScalar.cast_val_eq, UScalarTy.numBits, UScalar.val_and]
        have : first.val &&& (63#u8).val < 2 ^ 6 := Nat.and_lt_two_pow _ (by simp)
        have h64 : first.val &&& (63#u8).val < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h64]
        simpa using this
      step with read_varint_loop_spec buf start length _ 1#usize (by simp) (by simpa using hl1) hl8
        (by omega) hv0 as ⟨value, hvalue⟩
      step as ⟨e, he⟩
      simp only [Option.some.injEq, Prod.mk.injEq]
      intro v e' ⟨hv', he'⟩
      subst hv' he'
      refine ⟨by omega, by omega, by omega, ?_⟩
      calc value.val < 2 ^ (8 * length.val - 2) := hvalue
        _ ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)

attribute [step] read_varint_spec

/-- A varint with the one-octet tag consumes that octet and returns its value. -/
theorem read_varint_octet_spec (buf : Slice U8) (pos : Usize) (byte : U8)
    (inside : pos.val < buf.length) (atByte : Slice.index_usize buf pos = ok byte)
    (small : byte.val < 64) :
    read_varint buf pos ⦃ out =>
      ∃ value cursor, out = some (value, cursor) ∧ value.val = byte.val ∧ cursor.val = pos.val + 1 ⦄ := by
  unfold read_varint
  dsimp only
  have begins : ¬ pos ≥ Slice.len buf := by
    have := Slice.len_val buf
    scalar_tac
  simp only [begins, ↓reduceIte, atByte, bind_ok]
  step as ⟨bits, hv⟩
  have zero : bits = 0#u8 := by
    apply UScalar.eq_of_val_eq
    simp [hv, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt small]
  subst bits
  step as ⟨size, hs, _⟩
  have one : size = 1#usize := by
    apply UScalar.eq_of_val_eq
    have bounded : 1 < Usize.size := by scalar_tac
    simp [hs, Nat.mod_eq_of_lt bounded]
  subst size
  step as ⟨rest, hr⟩
  have room : ¬ (1#usize : Usize) > rest := by
    have := Slice.len_val buf
    scalar_tac
  have done (value : U64) : read_varint_loop buf pos 1#usize value 1#usize = ok value := by
    rw [read_varint_loop.eq_1]
    simp
  simp only [room, ↓reduceIte, lift, bind_ok, done]
  step as ⟨cursor, hc⟩
  have value : (UScalar.cast .U64 (byte &&& 63#u8)).val = byte.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, UScalar.val_and]
    change (byte.val &&& (2 ^ 6 - 1)) % 2 ^ 64 = byte.val
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
  exact ⟨_, cursor, rfl, value, by simpa using hc⟩

/-! ## The ACK frame's ranges: the work bound -/

theorem below_mono (s : PacketSpace) {x y : Nat} (h : x ≤ y) : below s x ≤ below s y := by
  unfold below; omega

theorem SameShape.below {r s : PacketSpace} (h : SameShape r s) (x : Nat) :
    QuicShapeProofs.below r x = QuicShapeProofs.below s x := by
  obtain ⟨h1, _, h3, _⟩ := h
  unfold QuicShapeProofs.below
  rw [h1, h3]

/-- RFC 9000 section 19.3.1 and section 21.9: after the first range, the
ranges an ACK frame lists lie below `low`, each below the previous one, so
however many there are they visit at most the tracked numbers below `low`
in all; each costs at least two octets of the frame, so their count is at
most half the octets left. An underflow or a short frame stops the walk. -/
private theorem read_ranges_loop_refines (s : PacketSpace) (hr : Ring s) (payload : Slice U8)
    (b : Bool) (sb ac : U64) (ae : Bool) (newly lo vi rg low : U64) (start : Usize) (remaining : U64)
    (hat : start.val ≤ payload.length)
    (hv : vi.val + below s low.val + 128 ≤ U64.max)
    (ha : ac.val + below s low.val + 128 ≤ U64.max)
    (hrg : rg.val + (payload.length - start.val) ≤ U64.max) :
    s.read_ranges_loop payload b sb ac ae newly lo vi rg low start remaining ⦃ r =>
      SameShape r.2.1 s ∧ r.2.2.1 = b ∧ r.2.2.2.1 = sb ∧ r.2.2.2.2.2.2.2.1 = lo ∧
      r.2.2.2.2.2.2.2.2.1.val ≤ vi.val + below s low.val ∧
      r.2.2.2.2.1.val ≤ ac.val + below s low.val ∧
      r.2.2.2.2.2.2.2.2.2.val ≤ rg.val + (payload.length - start.val) / 2 ∧
      (∀ e, r.1 = .Ok e → start.val ≤ e.val ∧ e.val ≤ payload.length) ∧
      (∀ e, r.1 = .Ok e ↔ Ranges payload start low.val remaining.val e) ∧
      (∀ e, r.1 = .Ok e → r.2.2.2.2.2.2.2.2.2.val = rg.val + remaining.val) ∧
      (∀ e, r.1 = .Ok e → AckConsistent s →
        Marks r.2.1 s (fun n => RangesCover payload start low.val n remaining.val)) ∧
      ElicitingWalk r.2.1 s r.2.2.2.2.2.1 ae ⦄ := by
  generalize hk : remaining.val = k
  induction k using Nat.strong_induction_on generalizing s ac ae newly vi rg low start remaining with
  | _ k ih =>
    unfold PacketSpace.read_ranges_loop
    split
    · rename_i hpos
      have count : remaining.val = (remaining.val - 1) + 1 := by scalar_tac
      have withGapLength (e : Usize) : Ranges payload start low.val k e ↔
          ∃ (gap length : U64) (afterGap afterLength : Usize),
            read_varint payload start = ok (some (gap, afterGap)) ∧
            read_varint payload afterGap = ok (some (length, afterLength)) ∧
            gap.val + 2 ≤ low.val ∧ length.val ≤ low.val - gap.val - 2 ∧
            Ranges payload afterLength (low.val - gap.val - 2 - length.val)
              (remaining.val - 1) e := by
        conv_lhs => rw [← hk, count, Ranges]
      obtain ⟨o, readGap, ho⟩ := TableProofs.ok_of_spec (read_varint_spec payload start)
      rw [readGap, bind_ok]
      cases o with
      | none =>
        simp only [WP.spec_ok]
        refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial, by omega, by omega, by omega,
          (fun _ h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h), ElicitingWalk.refl _ _⟩
        intro e
        simp [withGapLength, readGap]
      | some v =>
        obtain ⟨gap, afterGap⟩ := v
        obtain ⟨hg1, hg2, _, hg4⟩ := ho gap afterGap rfl
        obtain ⟨o1, readLength, ho1⟩ := TableProofs.ok_of_spec (read_varint_spec payload afterGap)
        have exactLength : read_varint payload afterGap ⦃ decoded => decoded = o1 ⦄ := by
          simp [readLength]
        step with exactLength as ⟨decoded, eq⟩
        subst decoded
        cases o1 with
        | none =>
          simp only [WP.spec_ok]
          refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial, by omega, by omega, by omega,
            (fun _ h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h), ElicitingWalk.refl _ _⟩
          intro e
          simp [withGapLength, readGap, readLength]
        | some v1 =>
          obtain ⟨length, afterLength⟩ := v1
          obtain ⟨hl1, hl2, _, hl4⟩ := ho1 length afterLength rfl
          simp only []
          step as ⟨i5, hi5⟩
          split
          · rename_i badGap
            change low < i5 at badGap
            rw [UScalar.lt_equiv] at badGap
            have invalid : ¬ gap.val + 2 ≤ low.val := by omega
            simp only [WP.spec_ok]
            refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial, by omega, by omega, by omega,
              (fun _ h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h), ElicitingWalk.refl _ _⟩
            intro e
            simp [withGapLength, readGap, readLength, invalid]
          · rename_i hgap
            change ¬ low < i5 at hgap
            rw [UScalar.lt_equiv] at hgap
            have hgap' : gap.val + 2 ≤ low.val := by omega
            step as ⟨i6, hi6⟩
            step as ⟨top, htop⟩
            split
            · rename_i badLength
              change top < length at badLength
              rw [UScalar.lt_equiv] at badLength
              have invalid : ¬ length.val ≤ low.val - gap.val - 2 := by omega
              simp only [WP.spec_ok]
              refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial, by omega, by omega, by omega,
                (fun _ h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h), ElicitingWalk.refl _ _⟩
              intro e
              simp [withGapLength, readGap, readLength, invalid]
            · rename_i hlen
              change ¬ top < length at hlen
              rw [UScalar.lt_equiv] at hlen
              have hlen' : length.val ≤ top.val := by omega
              step as ⟨low1, hlow1⟩
              have hb1 : below s low1.val ≤ below s (top.val + 1) := below_mono s (by omega)
              have hb2 : below s (top.val + 1) ≤ below s low.val := below_mono s (by omega)
              step with mark_range_refines s hr low1 top ⟨b, sb, ac, ae, newly, lo, vi, rg⟩
                (by simp; omega) (by simp; omega) as ⟨s1, sum1, hshape, hwalk, marks⟩
              obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hwalk
              simp only at w1 w2 w3 w4 w5 w6 w7
              have w6v : sum1.ranges.val = rg.val := by rw [w6]
              step as ⟨i7, hi7⟩
              step as ⟨rem1, hrem1⟩
              have hring1 : Ring s1 := hshape.ring hr
              have hbs := hshape.below
              have hrec := ih rem1.val (by omega) s1 hring1 sum1.acked sum1.newly_eliciting sum1.newly
                sum1.visited i7 low1
                afterLength rem1 (by omega) (by rw [hbs]; omega) (by rw [hbs]; omega)
                (by omega) rfl
              rw [w3, w4, w5]
              apply WP.spec_mono hrec
              intro r ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩
              rw [hbs] at x5 x6
              refine ⟨x1.trans hshape, x2, x3, x4, by omega, by omega, by omega, ?_, ?_, ?_, ?_, x12.trans w7⟩
              · intro e he
                have := x8 e he
                omega
              · intro e
                rw [x9, withGapLength, show low1.val = low.val - gap.val - 2 - length.val by omega, hrem1]
                simp [readGap, readLength, hgap', show length.val ≤ low.val - gap.val - 2 by omega]
              · intro e he
                have := x10 e he
                omega
              · intro e he consistent
                have first := marks consistent
                apply ((x11 e he (first.consistent consistent)).trans first).congr
                intro n _
                have highVal : top.val = low.val - gap.val - 2 := by omega
                have lowVal : low1.val = low.val - gap.val - 2 - length.val := by omega
                conv_rhs => rw [← hk, count, RangesCover]
                simp [readGap, readLength, hgap', highVal, lowVal, hrem1.symm,
                  show length.val ≤ low.val - gap.val - 2 by omega]
    · rename_i notPositive
      have zero : k = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial,
        by omega, by omega, by omega, ?_, ?_, ?_, ?_, ElicitingWalk.refl _ _⟩
      · intro e he
        simp only [core.result.Result.Ok.injEq] at he
        subst he
        omega
      · intro e
        rw [zero, Ranges, core.result.Result.Ok.injEq]
        exact eq_comm
      · intro _ _
        simp [zero]
      · intro _ _ _
        apply Marks.none
        intro n _
        simp [zero, RangesCover]

theorem read_ranges_loop_spec (s : PacketSpace) (hr : Ring s) (payload : Slice U8)
    (b : Bool) (sb ac : U64) (ae : Bool) (newly lo vi rg low : U64) (start : Usize) (remaining : U64)
    (hat : start.val ≤ payload.length)
    (hv : vi.val + below s low.val + 128 ≤ U64.max)
    (ha : ac.val + below s low.val + 128 ≤ U64.max)
    (hrg : rg.val + (payload.length - start.val) ≤ U64.max) :
    s.read_ranges_loop payload b sb ac ae newly lo vi rg low start remaining ⦃ r =>
      SameShape r.2.1 s ∧ r.2.2.1 = b ∧ r.2.2.2.1 = sb ∧ r.2.2.2.2.2.2.2.1 = lo ∧
      r.2.2.2.2.2.2.2.2.1.val ≤ vi.val + below s low.val ∧
      r.2.2.2.2.1.val ≤ ac.val + below s low.val ∧
      r.2.2.2.2.2.2.2.2.2.val ≤ rg.val + (payload.length - start.val) / 2 ∧
      (∀ e, r.1 = .Ok e → start.val ≤ e.val ∧ e.val ≤ payload.length) ∧
      (∀ e, r.1 = .Ok e ↔ Ranges payload start low.val remaining.val e) ∧
      (∀ e, r.1 = .Ok e → r.2.2.2.2.2.2.2.2.2.val = rg.val + remaining.val) ∧
      ElicitingWalk r.2.1 s r.2.2.2.2.2.1 ae ⦄ := by
  apply WP.spec_mono
    (read_ranges_loop_refines s hr payload b sb ac ae newly lo vi rg low start remaining hat hv ha hrg)
  rintro _ ⟨shape, eliciting, bytes, lost, visited, acked, ranges, bounds, parsed, counted, _, aeBound⟩
  exact ⟨shape, eliciting, bytes, lost, visited, acked, ranges, bounds, parsed, counted, aeBound⟩

attribute [step] read_ranges_loop_spec

/-- RFC 9000 sections 19.3.1 and 21.9: the ranges of one ACK frame, whatever
the frame says, visit at most the tracked packets at or below its largest
acknowledged number (so at most `SENT_SLOTS` rows), and count at most one
range plus one per two octets of the frame left. The ring keeps its shape. -/
theorem read_ranges_refines (s : PacketSpace) (hr : Ring s) (payload : Slice U8) (start : Usize)
    (low high count : U64) (summary : Summary)
    (hat : start.val ≤ payload.length) (order : low.val ≤ high.val + 1)
    (hv : summary.visited.val + 256 ≤ U64.max) (ha : summary.acked.val + 256 ≤ U64.max)
    (hrg : summary.ranges.val + 1 + (payload.length - start.val) ≤ U64.max) :
    s.read_ranges payload start low high count summary ⦃ r =>
      SameShape r.2.1 s ∧
      r.2.2.visited.val ≤ summary.visited.val + below s (high.val + 1) ∧
      r.2.2.acked.val ≤ summary.acked.val + below s (high.val + 1) ∧
      r.2.2.ranges.val ≤ summary.ranges.val + 1 + (payload.length - start.val) / 2 ∧
      r.2.2.eliciting = summary.eliciting ∧ r.2.2.stream_bytes = summary.stream_bytes ∧
      r.2.2.lost = summary.lost ∧
      (∀ e, r.1 = .Ok e ↔ Ranges payload start low.val count.val e) ∧
      (∀ e, r.1 = .Ok e → r.2.2.ranges.val = summary.ranges.val + 1 + count.val) ∧
      (∀ e, r.1 = .Ok e → AckConsistent s → Marks r.2.1 s (fun n =>
        (low.val ≤ n ∧ n ≤ high.val) ∨ RangesCover payload start low.val n count.val)) ∧
      ElicitingWalk r.2.1 s r.2.2.newly_eliciting summary.newly_eliciting ⦄ := by
  have hlen := below_le s low.val
  have hlen2 := below_le s (high.val + 1)
  have hmono := below_mono s order
  have h128 : s.len.val ≤ 128 := hr.1
  unfold PacketSpace.read_ranges
  step with mark_range_refines s hr low high summary (by omega) (by omega)
    as ⟨s1, sum1, hshape, hwalk, first⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hwalk
  have w6v : sum1.ranges.val = summary.ranges.val := by rw [w6]
  step as ⟨i, hi⟩
  have hbs := hshape.below
  step with read_ranges_loop_refines s1 (hshape.ring hr) payload sum1.eliciting sum1.stream_bytes
    sum1.acked sum1.newly_eliciting sum1.newly sum1.lost sum1.visited i low start count hat
    (by rw [hbs]; omega) (by rw [hbs]; omega) (by omega) as
      ⟨res, sp, b1, sb1, ac1, ae1, new1, lo1, vi1, rg1,
        y1, y2, y3, y4, y5, y6, y7, _, parsed, counted, later, aeBound⟩
  rw [hbs] at y5 y6
  refine ⟨y1.trans hshape, by omega, by omega, by omega, ?_, ?_, ?_, parsed, ?_, ?_, aeBound.trans w7⟩
  · exact y2.trans w3
  · exact y3.trans w4
  · exact y4.trans w5
  · intro e he
    rw [counted e he]
    omega
  · intro e he consistent
    exact (later e he ((first consistent).consistent consistent)).trans (first consistent)

theorem read_ranges_spec (s : PacketSpace) (hr : Ring s) (payload : Slice U8) (start : Usize)
    (low high count : U64) (summary : Summary)
    (hat : start.val ≤ payload.length) (order : low.val ≤ high.val + 1)
    (hv : summary.visited.val + 256 ≤ U64.max) (ha : summary.acked.val + 256 ≤ U64.max)
    (hrg : summary.ranges.val + 1 + (payload.length - start.val) ≤ U64.max) :
    s.read_ranges payload start low high count summary ⦃ r =>
      SameShape r.2.1 s ∧
      r.2.2.visited.val ≤ summary.visited.val + below s (high.val + 1) ∧
      r.2.2.acked.val ≤ summary.acked.val + below s (high.val + 1) ∧
      r.2.2.ranges.val ≤ summary.ranges.val + 1 + (payload.length - start.val) / 2 ∧
      r.2.2.eliciting = summary.eliciting ∧ r.2.2.stream_bytes = summary.stream_bytes ∧
      r.2.2.lost = summary.lost ∧
      (∀ e, r.1 = .Ok e ↔ Ranges payload start low.val count.val e) ∧
      (∀ e, r.1 = .Ok e → r.2.2.ranges.val = summary.ranges.val + 1 + count.val) ∧
      ElicitingWalk r.2.1 s r.2.2.newly_eliciting summary.newly_eliciting ⦄ := by
  apply WP.spec_mono (read_ranges_refines s hr payload start low high count summary hat order hv ha hrg)
  rintro _ ⟨shape, visited, acked, ranges, eliciting, bytes, lost, parsed, counted, _, aeBound⟩
  exact ⟨shape, visited, acked, ranges, eliciting, bytes, lost, parsed, counted, aeBound⟩

/-! ## Received ACK ranges: the memory bound -/

/-- Every entry of a range array is a packet number below 2^62. -/
def Below62 (a : Array U64 32#usize) : Prop := ∀ v ∈ a.val, v.val < 2 ^ 62

theorem below62_set {a : Array U64 32#usize} (h : Below62 a) (i : Usize) {x : U64}
    (hx : x.val < 2 ^ 62) : Below62 (a.set i x) := by
  intro v hv
  rw [Array.set_val_eq] at hv
  rcases List.mem_or_eq_of_mem_set hv with h1 | h1
  · exact h v h1
  · rw [h1]; exact hx

theorem below62_get {a : Array U64 32#usize} (h : Below62 a) (i : Nat) (hi : i < a.val.length) :
    (a.val[i]).val < 2 ^ 62 :=
  h _ (List.getElem_mem hi)

/-- RFC 9000 sections 12.3 and 13.2.3: the remembered ranges fit their rows,
and every number in them is a packet number. -/
def RangesOk (s : PacketSpace) : Prop :=
  s.ranges.val ≤ 32 ∧ Below62 s.range_low ∧ Below62 s.range_high

theorem range_below_loop_spec (s : PacketSpace) (hs : RangesOk s) (number : U64) (i : Usize)
    (hi : i.val ≤ s.ranges.val) :
    s.range_below_loop number i ⦃ at_ => at_.val ≤ s.ranges.val ⦄ := by
  obtain ⟨h32, _, _⟩ := hs
  generalize hk : s.ranges.val - i.val = d
  induction d using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    unfold PacketSpace.range_below_loop
    split
    · rename_i hlt
      have hlt' : i.val < s.ranges.val := by scalar_tac
      step as ⟨x, _⟩
      split
      · simp only [WP.spec_ok]; omega
      · step as ⟨i2, hi2⟩
        exact ih (s.ranges.val - i2.val) (by omega) i2 (by omega) rfl
    · simp

theorem joins_above_spec (s : PacketSpace) (hs : RangesOk s) (at_ : Usize) (number : U64)
    (hat : at_.val ≤ s.ranges.val) (hn : number.val < 2 ^ 62) :
    s.joins_above at_ number ⦃ b => b = true → 0 < at_.val ⦄ := by
  obtain ⟨h32, _, _⟩ := hs
  unfold PacketSpace.joins_above
  split
  · simp
  · rename_i hz
    have : 0 < at_.val := by scalar_tac
    step*

theorem joins_below_spec (s : PacketSpace) (hs : RangesOk s) (at_ : Usize) (number : U64) :
    s.joins_below at_ number ⦃ b => b = true → at_.val < s.ranges.val ⦄ := by
  obtain ⟨h32, _, hh⟩ := hs
  unfold PacketSpace.joins_below
  split
  · simp
  · rename_i hlt
    have hlt' : at_.val < s.ranges.val := by scalar_tac
    step as ⟨x, hx⟩
    have : x.val < 2 ^ 62 := by
      rw [hx]; exact below62_get hh at_.val (by simp; omega)
    step*

theorem remove_range_loop_spec (s : PacketSpace) (hs : RangesOk s) (i : Usize)
    (hi : i.val ≤ 32) :
    s.remove_range_loop i ⦃ r => match r with
      | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rl, rh, rg, _, _, _, _, _⟩ =>
        Below62 rl ∧ Below62 rh ∧ rg = s.ranges ⦄ := by
  generalize hk : 32 - i.val = d
  induction d using Nat.strong_induction_on generalizing s i with
  | _ d ih =>
    obtain ⟨h32, hl, hh⟩ := hs
    unfold PacketSpace.remove_range_loop
    step as ⟨i1, hi1⟩
    split
    · rename_i hlt
      have hlt' : i1.val < s.ranges.val := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨a, ha⟩
      step as ⟨y, hy⟩
      step as ⟨a1, ha1⟩
      have hxv : x.val < 2 ^ 62 := by rw [hx]; exact below62_get hl _ (by simp; omega)
      have hyv : y.val < 2 ^ 62 := by rw [hy]; exact below62_get hh _ (by simp; omega)
      have hs' : RangesOk { s with range_low := a, range_high := a1 } :=
        ⟨h32, by rw [ha]; exact below62_set hl i hxv, by rw [ha1]; exact below62_set hh i hyv⟩
      exact ih (32 - i1.val) (by omega) _ hs' i1 (by omega) rfl
    · simp only [WP.spec_ok]
      exact ⟨hl, hh, trivial⟩

theorem remove_range_spec (s : PacketSpace) (hs : RangesOk s) (at_ : Usize)
    (hat : at_.val < s.ranges.val) :
    s.remove_range at_ ⦃ r => RangesOk r ∧ r.ranges.val + 1 = s.ranges.val ⦄ := by
  have h32 := hs.1
  unfold PacketSpace.remove_range
  step with remove_range_loop_spec s hs at_ (by omega) as
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rl, rh, rg, _, _, _, _, _, _, hr⟩
  obtain ⟨h1, h2, h3⟩ := hr
  subst h3
  step*
  refine ⟨⟨by scalar_tac, h1, h2⟩, by scalar_tac⟩

theorem shift_in_loop_spec (a b : Array U64 32#usize) (ha : Below62 a) (hb : Below62 b)
    (at_ i : Usize) (hi : i.val < 32) :
    PacketSpace.shift_in_loop a b at_ i ⦃ r => Below62 r.1 ∧ Below62 r.2 ⦄ := by
  generalize hk : i.val = d
  induction d using Nat.strong_induction_on generalizing a b i with
  | _ d ih =>
    unfold PacketSpace.shift_in_loop
    split
    · rename_i hgt
      have hgt' : at_.val < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      step as ⟨a2, ha2⟩
      step as ⟨y, hy⟩
      step as ⟨a3, ha3⟩
      have hxv : x.val < 2 ^ 62 := by rw [hx]; exact below62_get ha _ (by simp; omega)
      have hyv : y.val < 2 ^ 62 := by rw [hy]; exact below62_get hb _ (by simp; omega)
      exact ih i1.val (by omega) a2 a3 (by rw [ha2]; exact below62_set ha i hxv)
        (by rw [ha3]; exact below62_set hb i hyv) i1 (by omega) rfl
    · simp only [WP.spec_ok]
      exact ⟨ha, hb⟩

theorem make_room_spec (s : PacketSpace) (hs : RangesOk s) (at_ : Usize) :
    s.make_room at_ ⦃ r => RangesOk r.2 ∧ r.2.ranges.val < 32 ∧
      r.2.ranges.val ≤ s.ranges.val ∧ (r.1 = true → at_.val ≤ s.ranges.val → at_.val ≤ r.2.ranges.val) ⦄ := by
  obtain ⟨h32, hl, hh⟩ := hs
  unfold PacketSpace.make_room
  simp only [ACK_RANGES]
  split
  · rename_i hlt
    simp only [WP.spec_ok]
    have : s.ranges.val < 32 := by scalar_tac
    exact ⟨⟨h32, hl, hh⟩, this, le_refl _, fun _ h => h⟩
  · rename_i hge
    have hge' : 32 ≤ s.ranges.val := by scalar_tac
    step as ⟨last, hlast⟩
    step as ⟨x, hx⟩
    have hxv : x.val < 2 ^ 62 := by rw [hx]; exact below62_get hh _ (by simp; omega)
    step as ⟨i1, hi1⟩
    refine ⟨⟨by scalar_tac, hl, hh⟩, by scalar_tac, by scalar_tac, ?_⟩
    intro hb _
    simpa using hb

theorem shift_in_spec (s : PacketSpace) (hs : RangesOk s) (at_ : Usize) (number : U64)
    (hr : s.ranges.val < 32) (hat : at_.val ≤ s.ranges.val) (hn : number.val < 2 ^ 62) :
    s.shift_in at_ number ⦃ r => RangesOk r ∧ r.ranges.val = s.ranges.val + 1 ⦄ := by
  obtain ⟨h32, hl, hh⟩ := hs
  unfold PacketSpace.shift_in
  step with shift_in_loop_spec s.range_low s.range_high hl hh at_ s.ranges hr as ⟨a, b, ha, hb⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step as ⟨i, hi⟩
  refine ⟨⟨by scalar_tac, by rw [ha2]; exact below62_set ha at_ hn,
    by rw [ha3]; exact below62_set hb at_ hn⟩, hi⟩

/-! `record_received` reads its helpers on the space with the largest
received number already updated; these restate the helpers for that form. -/

theorem range_below_upd (s : PacketSpace) (hs : RangesOk s) (i : U64) (b : Bool) (number : U64) :
    ({ s with largest_received := i, received_any := b } : PacketSpace).range_below_loop number
      0#usize ⦃ at_ => at_.val ≤ s.ranges.val ⦄ :=
  range_below_loop_spec ({ s with largest_received := i, received_any := b } : PacketSpace) hs number
    0#usize (by simp)

theorem joins_above_upd (s : PacketSpace) (hs : RangesOk s) (i : U64) (b : Bool) (at_ : Usize)
    (number : U64) (hat : at_.val ≤ s.ranges.val) (hn : number.val < 2 ^ 62) :
    ({ s with largest_received := i, received_any := b } : PacketSpace).joins_above at_ number ⦃
      r => r = true → 0 < at_.val ⦄ :=
  joins_above_spec ({ s with largest_received := i, received_any := b } : PacketSpace) hs at_ number
    hat hn

theorem joins_below_upd (s : PacketSpace) (hs : RangesOk s) (i : U64) (b : Bool) (at_ : Usize)
    (number : U64) :
    ({ s with largest_received := i, received_any := b } : PacketSpace).joins_below at_ number ⦃
      r => r = true → at_.val < s.ranges.val ⦄ :=
  joins_below_spec ({ s with largest_received := i, received_any := b } : PacketSpace) hs at_ number

theorem make_room_upd (s : PacketSpace) (hs : RangesOk s) (i : U64) (b : Bool) (at_ : Usize) :
    ({ s with largest_received := i, received_any := b } : PacketSpace).make_room at_ ⦃ r =>
      RangesOk r.2 ∧ r.2.ranges.val < 32 ∧ r.2.ranges.val ≤ s.ranges.val ∧
      (r.1 = true → at_.val ≤ s.ranges.val → at_.val ≤ r.2.ranges.val) ⦄ :=
  make_room_spec ({ s with largest_received := i, received_any := b } : PacketSpace) hs at_

theorem remove_range_upd (s : PacketSpace) (h32 : s.ranges.val ≤ 32) (hh : Below62 s.range_high)
    (i : U64) (b : Bool) (a : Array U64 32#usize) (ha : Below62 a) (at_ : Usize)
    (hat : at_.val < s.ranges.val) :
    ({ s with largest_received := i, received_any := b, range_low := a } : PacketSpace).remove_range
      at_ ⦃ r => RangesOk r ⦄ :=
  WP.spec_mono (remove_range_spec
    ({ s with largest_received := i, received_any := b, range_low := a } : PacketSpace)
    ⟨h32, ha, hh⟩ at_ hat) (fun _ hr => hr.1)

/-- RFC 9000 sections 12.3, 13.1 and 13.2.3: remembering a processed packet
number, however peer packets arrive, never needs more than `ACK_RANGES`
rows and never fails. -/
theorem record_received_spec (s : PacketSpace) (hs : RangesOk s) (number : U64)
    (hn : number.val < 2 ^ 62) :
    s.record_received number ⦃ r => RangesOk r ⦄ := by
  obtain ⟨h32, hl, hh⟩ := hs
  unfold PacketSpace.record_received PacketSpace.range_below PacketSpace.insert_range
  split <;> (try split) <;> simp only [bind_ok]
  all_goals
    step with range_below_upd s ⟨h32, hl, hh⟩ _ _ number as ⟨at_, hat⟩
    step with joins_above_upd s ⟨h32, hl, hh⟩ _ _ at_ number hat hn as ⟨above, habove⟩
    step with joins_below_upd s ⟨h32, hl, hh⟩ _ _ at_ number as ⟨below, hbelow⟩
    split
    · rename_i ha
      have hpos := habove ha
      split
      · rename_i hb
        have hlt := hbelow hb
        step as ⟨v, hv⟩
        have hvv : v.val < 2 ^ 62 := by rw [hv]; exact below62_get hl _ (by simp; omega)
        step as ⟨i2, hi2⟩
        step as ⟨a, ha2⟩
        exact remove_range_upd s h32 hh _ _ a (by rw [ha2]; exact below62_set hl i2 hvv) at_ hlt
      · step as ⟨i1, hi1⟩
        step as ⟨a, ha2⟩
        exact ⟨h32, by rw [ha2]; exact below62_set hl i1 hn, hh⟩
    · split
      · rename_i hb
        have hlt := hbelow hb
        step as ⟨a, ha2⟩
        exact ⟨h32, hl, by rw [ha2]; exact below62_set hh at_ hn⟩
      · step with make_room_upd s ⟨h32, hl, hh⟩ _ _ at_ as ⟨room, s1, hs1, hr1, hle1, hat1⟩
        split
        · rename_i hroom
          exact WP.spec_mono (shift_in_spec s1 hs1 at_ number hr1 (hat1 hroom hat) hn)
            (fun r hr => hr.1)
        · simp only [WP.spec_ok]
          exact hs1

/-- A new packet number space meets both invariants, so `Ring` and
`RangesOk` hypotheses are met at the start of every connection. -/
theorem new_space_spec : PacketSpace.new ⦃ s => Ring s ∧ RangesOk s ⦄ := by
  unfold PacketSpace.new
  simp only [WP.spec_ok]
  refine ⟨⟨by simp, by simp, by simp, by simp⟩, by simp, ?_, ?_⟩ <;>
    intro v hv <;> simp [Array.repeat] at hv <;> simp [hv]

/-! ## Stream flow control -/

/-- RFC 9000 section 4.1: a stream row whose received data is within its
advertised limit, in a connection whose received total is within the
advertised MAX_DATA. -/
def FlowOk (st : Streams) (row : Nat) : Prop :=
  st.data_received.val ≤ st.control.receive_max_data.val ∧
    st.recv_high.val[row]!.val ≤ st.recv_max.val[row]!.val

theorem final_size_ok_spec (st : Streams) (row : Usize) (e : U64) (fin : Bool)
    (hrow : row.val < 16) : st.final_size_ok row e fin ⦃ _ => True ⦄ := by
  unfold Streams.final_size_ok
  step*

/-- RFC 9000 sections 4.1 and 4.5: receiving stream data never takes a
stream past its advertised MAX_STREAM_DATA nor the connection past its
advertised MAX_DATA; a refusal changes nothing. -/
theorem receive_at_spec (st : Streams) (row : Usize) (offset length : U64) (fin : Bool)
    (hrow : row.val < 16) (hend : offset.val + length.val < 2 ^ 62)
    (ok_ : FlowOk st row.val) :
    st.receive_at row offset length fin ⦃ r =>
      FlowOk r.2 row.val ∧ r.2.recv_max = st.recv_max ∧
      r.2.control = st.control ∧
      (∀ e, r.1 = .Err e → r.2 = st) ∧
      (∀ fresh, r.1 = .Ok fresh →
        r.2.data_received.val = st.data_received.val + fresh.val) ⦄ := by
  obtain ⟨hd, hh⟩ := ok_
  unfold Streams.receive_at
  simp only [stream.control.Control.local_max_data]
  step as ⟨e, he⟩
  step as ⟨m, hm⟩
  split
  · simp_all [FlowOk]
  · rename_i hle
    step with final_size_ok_spec st row e fin hrow as ⟨b⟩
    split
    · step as ⟨high, hhigh⟩
      by_cases hgt : e > high
      · simp only [hgt, ↓reduceIte]
        step*
        all_goals simp_all [FlowOk]
        all_goals omega
      · simp only [hgt, ↓reduceIte, bind_ok]
        step*
        all_goals simp_all [FlowOk]
    · simp_all [FlowOk]

/-! ## Packet protection through the contract

The AEAD is a parameter. The only facts used about it are the contracts
below: sealing and opening do not panic and keep the packet's length when
the packet holds the header, the payload and the tag, and the header
protection mask is computed for every sample. `Stand` shows the `testing`
stand-in meets them. Nothing here is about cryptographic strength. -/

def SealKeepsLength {A : Type} (inst : Aead A) : Prop :=
  ∀ aead nonce packet header payload, header.val + payload.val + 16 ≤ packet.length →
    inst.seal aead nonce packet header payload ⦃ r => r.2.length = packet.length ⦄

def SealSucceeds {A : Type} (inst : Aead A) : Prop :=
  ∀ aead nonce packet header payload, header.val + payload.val + 16 ≤ packet.length →
    inst.seal aead nonce packet header payload ⦃ r => r.1 = true ⦄

def OpenKeepsLength {A : Type} (inst : Aead A) : Prop :=
  ∀ aead nonce packet header payload, header.val + payload.val + 16 ≤ packet.length →
    inst.open aead nonce packet header payload ⦃ r => r.2.length = packet.length ⦄

def MaskTotal {A : Type} (inst : Aead A) : Prop :=
  ∀ aead sample, inst.mask aead sample ⦃ _ => True ⦄

theorem nonce_spec (iv : Array U8 12#usize) (number : U64) : nonce iv number ⦃ _ => True ⦄ := by
  unfold nonce
  step as ⟨input, hinput⟩
  step as ⟨output, back, houtput, _⟩
  have sameLength : output.val.length = input.val.length := by
    simp [hinput, houtput, Array.repeat]
  step with CryptoProofs.xor_nonce_spec input number output sameLength

#print axioms nonce_spec

attribute [step] nonce_spec

theorem header_sample_loop_spec (packet : Slice U8) (pnOffset : Usize)
    (sample : Array U8 16#usize) (i : Usize) (h : pnOffset.val + 20 ≤ packet.length) :
    header_sample_loop packet pnOffset sample i ⦃ _ => True ⦄ := by
  generalize hk : 16 - i.val = d
  induction d using Nat.strong_induction_on generalizing sample i with
  | _ d ih =>
    unfold header_sample_loop
    simp only [SAMPLE]
    split
    · rename_i hlt
      have hlt' : i.val < 16 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨b, _⟩
      step as ⟨a, _⟩
      step as ⟨i4, hi4⟩
      exact ih (16 - i4.val) (by omega) a i4 rfl
    · simp

theorem header_sample_spec (packet : Slice U8) (pnOffset : Usize)
    (h : pnOffset.val + 20 ≤ packet.length) : header_sample packet pnOffset ⦃ _ => True ⦄ := by
  unfold header_sample
  exact header_sample_loop_spec packet pnOffset _ 0#usize h

attribute [step] header_sample_spec

theorem apply_header_protection_loop_spec (packet : Slice U8) (pnOffset octets : Usize)
    (mask : Array U8 5#usize) (i : Usize) (ho : octets.val ≤ 4)
    (h : pnOffset.val + octets.val ≤ packet.length) :
    apply_header_protection_loop packet pnOffset octets mask i ⦃ r =>
      r.length = packet.length ⦄ := by
  generalize hk : octets.val - i.val = d
  induction d using Nat.strong_induction_on generalizing packet i with
  | _ d ih =>
    unfold apply_header_protection_loop
    split
    · rename_i hlt
      have hlt' : i.val < octets.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, _⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, _⟩
      simp only [lift, bind_ok]
      step as ⟨s, hs⟩
      step as ⟨i6, hi6⟩
      have hl : s.length = packet.length := by simp [hs]
      apply WP.spec_mono (ih (octets.val - i6.val) (by omega) s i6 (by omega) rfl)
      intro r hr
      omega
    · simp

/-- RFC 9001 section 5.4.1: header protection of a short header whose
sample is complete never fails and keeps the packet's length. -/
theorem apply_header_protection_spec {A : Type} (inst : Aead A) (maskOk : MaskTotal inst)
    (aead : A) (packet : Slice U8) (pnOffset octets : Usize) (ho : octets.val ≤ 4)
    (h : pnOffset.val + 20 ≤ packet.length) :
    apply_header_protection inst aead packet pnOffset octets ⦃ r => r.length = packet.length ⦄ := by
  unfold apply_header_protection
  step as ⟨sample⟩
  step with maskOk aead sample as ⟨mask⟩
  step as ⟨i, _⟩
  simp only [lift, bind_ok]
  step as ⟨i2, _⟩
  step as ⟨s, hs⟩
  have hl : s.length = packet.length := by simp [hs]
  apply WP.spec_mono (apply_header_protection_loop_spec s pnOffset octets mask 0#usize ho
    (by omega))
  intro r hr
  omega

attribute [step] apply_header_protection_spec

/-- Sealing preserves the packet length and key material. Spent keys refuse
without writing; a cipher failure preserves the count; success increments it. -/
theorem seal_packet_spec {A : Type} (inst : Aead A) (sealOk : SealKeepsLength inst)
    (maskOk : MaskTotal inst) (keys : Keys A) (packet : Slice U8)
    (pnOffset octets payload : Usize) (number : U64) (ho : octets.val ≤ 4)
    (hfit : pnOffset.val + octets.val + payload.val + 16 ≤ packet.length)
    (hsample : pnOffset.val + 20 ≤ packet.length) :
    seal_packet inst keys packet pnOffset octets payload number ⦃ r =>
      r.2.2.length = packet.length ∧ r.2.1.aead = keys.aead ∧ r.2.1.iv = keys.iv ∧
      r.2.1.limit = keys.limit ∧
      (r.1 = .KeysSpent ↔ keys.limit.val ≤ keys.packets.val) ∧
      (r.1 = .KeysSpent → r.2.1 = keys ∧ r.2.2 = packet) ∧
      (r.1 = .Done → r.2.1.packets.val = keys.packets.val + 1) ∧
      (r.1 = .Failed → r.2.1 = keys) ⦄ := by
  unfold seal_packet
  split
  · rename_i hge
    rw [WP.spec_ok]
    have bound : keys.limit.val ≤ keys.packets.val := by scalar_tac
    simp [bound]
  · rename_i hlt
    have hlt' : keys.packets.val < keys.limit.val := by scalar_tac
    step as ⟨n⟩
    step as ⟨i, hi⟩
    step with sealOk keys.aead n packet i payload (by omega) as ⟨sealed, p1, hp1⟩
    split
    · step as ⟨i1, hi1⟩
      step with apply_header_protection_spec inst maskOk keys.aead p1 pnOffset octets ho
        (by omega) as ⟨p2, hp2⟩
      simp_all
    · simp_all

/-- A cipher satisfying the success contract seals exactly when its keys
are fresh, preserving the original success guarantee. -/
theorem seal_packet_done_spec {A : Type} (inst : Aead A) (sealOk : SealKeepsLength inst)
    (maskOk : MaskTotal inst) (succeeds : SealSucceeds inst)
    (keys : Keys A) (packet : Slice U8)
    (pnOffset octets payload : Usize) (number : U64) (ho : octets.val ≤ 4)
    (hfit : pnOffset.val + octets.val + payload.val + 16 ≤ packet.length)
    (hsample : pnOffset.val + 20 ≤ packet.length) :
    seal_packet inst keys packet pnOffset octets payload number ⦃ r =>
      r.2.2.length = packet.length ∧ r.2.1.aead = keys.aead ∧ r.2.1.iv = keys.iv ∧
      r.2.1.limit = keys.limit ∧
      (r.1 = .Done ↔ keys.packets.val < keys.limit.val) ∧
      (r.1 = .Done → r.2.1.packets.val = keys.packets.val + 1) ∧
      (r.1 ≠ .Done → r.2.1 = keys ∧ r.2.2 = packet) ⦄ := by
  unfold seal_packet
  split
  · have bound : ¬ keys.packets.val < keys.limit.val := by scalar_tac
    simp [bound]
  · have bound : keys.packets.val < keys.limit.val := by scalar_tac
    step as ⟨n⟩
    step as ⟨i, hi⟩
    obtain ⟨⟨sealed, p1⟩, run, length⟩ := TableProofs.ok_of_spec
      (sealOk keys.aead n packet i payload (by omega))
    change p1.length = packet.length at length
    have yes := succeeds keys.aead n packet i payload (by omega)
    rw [run, WP.spec_ok] at yes
    change sealed = true at yes
    subst sealed
    simp only [run, bind_ok, uncurry_apply_pair, ↓reduceIte]
    step as ⟨count, counted⟩
    step with apply_header_protection_spec inst maskOk keys.aead p1 pnOffset octets ho
      (by omega) as ⟨p2, hp2⟩
    simp_all

theorem remove_header_protection_loop_spec (packet : Slice U8) (pnOffset : Usize)
    (mask : Array U8 5#usize) (octets : Usize) (truncated : U64) (i : Usize)
    (ho : octets.val ≤ 4) (h : pnOffset.val + octets.val ≤ packet.length) :
    remove_header_protection_loop packet pnOffset mask octets truncated i ⦃ r =>
      r.1.length = packet.length ⦄ := by
  generalize hk : octets.val - i.val = d
  induction d using Nat.strong_induction_on generalizing packet truncated i with
  | _ d ih =>
    unfold remove_header_protection_loop
    split
    · rename_i hlt
      have hlt' : i.val < octets.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, _⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, _⟩
      simp only [lift, bind_ok]
      step as ⟨p1, hp1⟩
      step as ⟨i6, _⟩
      step as ⟨i7, _⟩
      step as ⟨i9, hi9⟩
      have hl : p1.length = packet.length := by simp [hp1]
      apply WP.spec_mono (ih (octets.val - i9.val) (by omega) p1 _ i9 (by omega) rfl)
      intro r hr
      omega
    · simp

/-- RFC 9001 section 5.4.1: removing header protection from a short header
whose sample is complete never fails, keeps the packet's length, and reads
a packet number length of one to four octets. -/
theorem remove_header_protection_spec {A : Type} (inst : Aead A) (maskOk : MaskTotal inst)
    (aead : A) (packet : Slice U8) (pnOffset : Usize) (h : pnOffset.val + 20 ≤ packet.length) :
    remove_header_protection inst aead packet pnOffset ⦃ r =>
      r.2.length = packet.length ∧ 1 ≤ r.1.octets.val ∧ r.1.octets.val ≤ 4 ⦄ := by
  unfold remove_header_protection
  step as ⟨sample⟩
  step with maskOk aead sample as ⟨mask⟩
  step as ⟨i, _⟩
  simp only [lift, bind_ok]
  step as ⟨i2, _⟩
  step as ⟨p1, hp1⟩
  have hl : p1.length = packet.length := by simp [hp1]
  step as ⟨first, _⟩
  have hc : (UScalar.cast .Usize (first &&& 3#u8)).val ≤ 3 := by
    simp only [UScalar.cast_val_eq, UScalar.val_and]
    have : first.val &&& (3#u8).val < 2 ^ 2 := Nat.and_lt_two_pow _ (by simp)
    have := Nat.mod_le (first.val &&& (3#u8).val) (2 ^ UScalarTy.Usize.numBits)
    omega
  step as ⟨octets, hoct⟩
  step with remove_header_protection_loop_spec p1 pnOffset mask octets 0#u64 0#usize
    (by omega) (by omega) as ⟨p2, t, hp2⟩
  refine ⟨by simpa using hp2.trans hl, by omega, by omega⟩

attribute [step] remove_header_protection_spec

/-- RFC 9000 sections 12.3 and 17.1; RFC 9001 sections 5.3 and 5.4: a packet
the receive path opens has the packet number the shared spec
`SerialArithmetic.Quic.decode` gives for its packet number field and the
space's largest processed number, and a payload that ends sixteen octets
(the tag) before the packet does. The packet keeps its length either way. -/
theorem open_packet_spec {A : Type} (inst : Aead A) (openOk : OpenKeepsLength inst)
    (maskOk : MaskTotal inst) (keys : Keys A) (packet : Slice U8) (pnOffset : Usize)
    (largest : Option U64) (keyPhase : Bool) (h : pnOffset.val + 20 ≤ packet.length) :
    open_packet inst keys packet pnOffset largest keyPhase ⦃ r =>
      r.2.length = packet.length ∧
      ∀ o, r.1 = .Ok o →
        o.start.val + o.payload.val + 16 = packet.length ∧
        ∃ octets truncated, 1 ≤ octets ∧ octets ≤ 4 ∧
          SerialArithmetic.Quic.decode (largest.map (·.val)) octets truncated =
            some o.number.val ⦄ := by
  unfold open_packet
  step as ⟨header, p1, hl1, ho1, ho2⟩
  split
  · simp only [WP.spec_ok]
    exact ⟨hl1, fun o ho => by cases ho⟩
  · obtain ⟨d, hd, hdv⟩ := decode_number_spec largest header.octets header.truncated
    rw [hd]
    simp only [bind_ok]
    cases d with
    | none => simp only [WP.spec_ok]; exact ⟨hl1, fun o ho => by cases ho⟩
    | some n =>
      simp only []
      step as ⟨start, hstart⟩
      step as ⟨i1, hi1⟩
      step as ⟨payload, hpay⟩
      · simp only [Slice.length, TAG] at *
        scalar_tac
      step as ⟨n1⟩
      have hopen := openOk keys.aead n1 p1 start payload (by simp only [TAG] at *; scalar_tac)
      step with hopen as ⟨b, p2, hp2⟩
      split
      · simp only [WP.spec_ok]
        refine ⟨by omega, fun o ho => ?_⟩
        simp only [core.result.Result.Ok.injEq] at ho
        subst ho
        refine ⟨by simp only [TAG] at *; scalar_tac, header.octets.val, header.truncated.val,
          ho1, ho2, ?_⟩
        simpa using hdv.symm
      · simp only [WP.spec_ok]
        exact ⟨by omega, fun o ho => by cases ho⟩

namespace Stand

open testing

theorem pad_spec (m : Mask) (n : Array U8 12#usize) (i : Usize) :
    Mask.pad m n i ⦃ _ => True ⦄ := by
  unfold Mask.pad
  simp only [NONCE]
  step*

attribute [step] pad_spec

theorem xor_loop_spec (m : Mask) (n : Array U8 12#usize) (packet : Slice U8)
    (header payload i : Usize) (h : header.val + payload.val ≤ packet.length) :
    Mask.Insts.Fictionet_engine_quic_shapeAead.seal_loop0 m n packet header payload i ⦃ r =>
      r.length = packet.length ⦄ := by
  generalize hk : payload.val - i.val = k
  induction k using Nat.strong_induction_on generalizing packet i with
  | _ k ih =>
    unfold Mask.Insts.Fictionet_engine_quic_shapeAead.seal_loop0
    split
    · rename_i hlt
      have hlt' : i.val < payload.val := by scalar_tac
      step as ⟨p⟩
      step as ⟨i2, hi2⟩
      step as ⟨b, _⟩
      simp only [lift, bind_ok]
      step as ⟨s, hs⟩
      step as ⟨i5, hi5⟩
      have hl : s.length = packet.length := by simp [hs]
      apply WP.spec_mono (ih (payload.val - i5.val) (by omega) s i5 (by omega) rfl)
      intro r hr
      omega
    · simp

theorem unxor_loop_spec (m : Mask) (n : Array U8 12#usize) (packet : Slice U8)
    (header payload i : Usize) (h : header.val + payload.val ≤ packet.length) :
    Mask.Insts.Fictionet_engine_quic_shapeAead.open_loop1 m n packet header payload i ⦃ r =>
      r.length = packet.length ⦄ := by
  generalize hk : payload.val - i.val = k
  induction k using Nat.strong_induction_on generalizing packet i with
  | _ k ih =>
    unfold Mask.Insts.Fictionet_engine_quic_shapeAead.open_loop1
    split
    · rename_i hlt
      have hlt' : i.val < payload.val := by scalar_tac
      step as ⟨p⟩
      step as ⟨i2, hi2⟩
      step as ⟨b, _⟩
      simp only [lift, bind_ok]
      step as ⟨s, hs⟩
      step as ⟨i5, hi5⟩
      have hl : s.length = packet.length := by simp [hs]
      apply WP.spec_mono (ih (payload.val - i5.val) (by omega) s i5 (by omega) rfl)
      intro r hr
      omega
    · simp

theorem tag_loop0_spec (n : Array U8 12#usize) (tag : Array U8 16#usize) (k : Usize) :
    Mask.tag_loop0 n tag k ⦃ _ => True ⦄ := by
  generalize hk : 12 - k.val = d
  induction d using Nat.strong_induction_on generalizing tag k with
  | _ d ih =>
    unfold Mask.tag_loop0
    simp only [NONCE]
    split
    · rename_i hlt
      have hlt' : k.val < 12 := by scalar_tac
      step as ⟨x, _⟩
      step as ⟨y, _⟩
      simp only [lift, bind_ok]
      step as ⟨a, _⟩
      step as ⟨k1, hk1⟩
      exact ih (12 - k1.val) (by omega) a k1 rfl
    · simp

theorem tag_loop1_spec (packet : Slice U8) (header payload : Usize) (tag : Array U8 16#usize)
    (i : Usize) (h : header.val + payload.val ≤ packet.length) :
    Mask.tag_loop1 packet header payload tag i ⦃ _ => True ⦄ := by
  generalize hk : header.val + payload.val - i.val = d
  induction d using Nat.strong_induction_on generalizing tag i with
  | _ d ih =>
    unfold Mask.tag_loop1
    simp only [TAG]
    step as ⟨i1, hi1⟩
    split
    · rename_i hlt
      have hlt' : i.val < header.val + payload.val := by scalar_tac
      step as ⟨slot, hslot⟩
      step as ⟨x, _⟩
      simp only [lift, bind_ok]
      step as ⟨b, _⟩
      step as ⟨a, _⟩
      step as ⟨i6, hi6⟩
      exact ih (header.val + payload.val - i6.val) (by omega) a i6 rfl
    · simp

theorem tag_spec (m : Mask) (n : Array U8 12#usize) (packet : Slice U8) (header payload : Usize)
    (h : header.val + payload.val ≤ packet.length) :
    Mask.tag m n packet header payload ⦃ _ => True ⦄ := by
  unfold Mask.tag
  step with tag_loop0_spec n m.key 0#usize as ⟨t⟩
  exact tag_loop1_spec packet header payload t 0#usize h

theorem write_tag_loop_spec (packet : Slice U8) (header payload : Usize)
    (tag : Array U8 16#usize) (j : Usize) (h : header.val + payload.val + 16 ≤ packet.length) :
    Mask.Insts.Fictionet_engine_quic_shapeAead.seal_loop1 packet header payload tag j ⦃ r =>
      r.length = packet.length ⦄ := by
  generalize hk : 16 - j.val = d
  induction d using Nat.strong_induction_on generalizing packet j with
  | _ d ih =>
    unfold Mask.Insts.Fictionet_engine_quic_shapeAead.seal_loop1
    simp only [TAG]
    split
    · rename_i hlt
      have hlt' : j.val < 16 := by scalar_tac
      step as ⟨x, _⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      have hl : s.length = packet.length := by simp [hs]
      apply WP.spec_mono (ih (16 - j1.val) (by omega) s j1 (by omega) rfl)
      intro r hr
      omega
    · simp

theorem compare_loop_spec (packet : Slice U8) (header payload : Usize)
    (tag : Array U8 16#usize) (same : Bool) (j : Usize)
    (h : header.val + payload.val + 16 ≤ packet.length) :
    Mask.Insts.Fictionet_engine_quic_shapeAead.open_loop0 packet header payload tag same j ⦃
      _ => True ⦄ := by
  generalize hk : 16 - j.val = d
  induction d using Nat.strong_induction_on generalizing same j with
  | _ d ih =>
    unfold Mask.Insts.Fictionet_engine_quic_shapeAead.open_loop0
    simp only [TAG]
    split
    · rename_i hlt
      have hlt' : j.val < 16 := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨x, _⟩
      step as ⟨y, _⟩
      step as ⟨j1, hj1⟩
      exact ih (16 - j1.val) (by omega) _ j1 rfl
    · simp

theorem mask_loop_spec (m : Mask) (sample : Array U8 16#usize) (out : Array U8 5#usize)
    (i : Usize) : Mask.Insts.Fictionet_engine_quic_shapeAead.mask_loop m sample out i ⦃ _ => True ⦄ := by
  generalize hk : 5 - i.val = d
  induction d using Nat.strong_induction_on generalizing out i with
  | _ d ih =>
    unfold Mask.Insts.Fictionet_engine_quic_shapeAead.mask_loop
    simp only [MASK]
    split
    · rename_i hlt
      have hlt' : i.val < 5 := by scalar_tac
      step as ⟨x, _⟩
      step as ⟨y, _⟩
      simp only [lift, bind_ok]
      step as ⟨a, _⟩
      step as ⟨i4, hi4⟩
      exact ih (5 - i4.val) (by omega) a i4 rfl
    · simp

/-- The stand-in meets the sealing contract. -/
theorem mask_seal_keeps_length : SealKeepsLength Mask.Insts.Fictionet_engine_quic_shapeAead := by
  intro m n packet header payload h
  simp only [fictionet_engine_quic_shape.testing.Mask.Insts.Fictionet_engine_quic_shapeAead.seal]
  step with xor_loop_spec m n packet header payload 0#usize (by omega) as ⟨r1, h1⟩
  step with tag_spec m n r1 header payload (by omega) as ⟨t⟩
  step with write_tag_loop_spec r1 header payload t 0#usize (by omega) as ⟨r, hr⟩
  omega

theorem mask_seal_succeeds : SealSucceeds Mask.Insts.Fictionet_engine_quic_shapeAead := by
  intro m n packet header payload h
  simp only [fictionet_engine_quic_shape.testing.Mask.Insts.Fictionet_engine_quic_shapeAead.seal]
  step with xor_loop_spec m n packet header payload 0#usize (by omega) as ⟨r1, h1⟩
  step with tag_spec m n r1 header payload (by omega) as ⟨t⟩
  step with write_tag_loop_spec r1 header payload t 0#usize (by omega) as ⟨r, hr⟩

/-- The stand-in meets the opening contract. -/
theorem mask_open_keeps_length : OpenKeepsLength Mask.Insts.Fictionet_engine_quic_shapeAead := by
  intro m n packet header payload h
  simp only [fictionet_engine_quic_shape.testing.Mask.Insts.Fictionet_engine_quic_shapeAead.open]
  step with tag_spec m n packet header payload (by omega) as ⟨t⟩
  step with compare_loop_spec packet header payload t true 0#usize h as ⟨same⟩
  split
  · step with unxor_loop_spec m n packet header payload 0#usize (by omega) as ⟨r1, h1⟩
    simpa using h1
  · simp

/-- The stand-in computes a mask for every sample. -/
theorem mask_total : MaskTotal Mask.Insts.Fictionet_engine_quic_shapeAead := by
  intro m sample
  simp only [fictionet_engine_quic_shape.testing.Mask.Insts.Fictionet_engine_quic_shapeAead.mask]
  exact mask_loop_spec m sample _ 0#usize

/-- So `seal_packet_spec`'s hypotheses are met by a concrete AEAD. -/
theorem mask_seal_packet (keys : Keys Mask) (packet : Slice U8)
    (pnOffset octets payload : Usize) (number : U64) (ho : octets.val ≤ 4)
    (hfit : pnOffset.val + octets.val + payload.val + 16 ≤ packet.length)
    (hsample : pnOffset.val + 20 ≤ packet.length) :
    seal_packet Mask.Insts.Fictionet_engine_quic_shapeAead keys packet pnOffset octets payload
      number ⦃ r => r.2.2.length = packet.length ⦄ :=
  WP.spec_mono (seal_packet_spec _ mask_seal_keeps_length mask_total keys packet pnOffset octets
    payload number ho hfit hsample) (fun _ h => h.1)

end Stand

#print axioms decode_number_spec
#print axioms packet_number_octets_spec
#print axioms record_packet_spec
#print axioms record_sent_spec
#print axioms record_sent_exact
#print axioms record_sent_statuses
#print axioms ElicitingWalk.refl
#print axioms ElicitingWalk.trans
#print axioms RowAcknowledged.walk
#print axioms RowAcknowledged.walk_tracked
#print axioms acknowledge_after_loss_spec
#print axioms acknowledge_exact
#print axioms acknowledge_duplicate_spec
#print axioms mark_range_spec
#print axioms mark_range_refines
#print axioms read_varint_spec
#print axioms read_ranges_spec
#print axioms read_ranges_refines
#print axioms receive_at_spec
#print axioms seal_packet_spec
#print axioms seal_packet_done_spec
#print axioms open_packet_spec
#print axioms record_received_spec
#print axioms new_space_spec
#print axioms Stand.mask_seal_keeps_length
#print axioms Stand.mask_seal_succeeds
#print axioms Stand.mask_open_keeps_length
#print axioms Stand.mask_total
#print axioms Stand.mask_seal_packet

end QuicShapeProofs
