module

public import QuicPacketRecovery
public import FictionetEngineQuicShape.Groups.Walk
public import QuicPacketTransitions
import QuicStreamSend
import Table

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open QuicShapeProofs (Ring)
open TableProofs (ok_of_spec)

namespace QuicPacketAckRecovery

def physicalSlot (space : PacketSpace) (number : U64) : Nat :=
  QuicShapeProofs.ackSlot space number.val

def sentAt (space : PacketSpace) (number : U64) : U64 :=
  space.sent_time.val.getD (physicalSlot space number) 0#u64

def unacknowledged (space : PacketSpace) (number : U64) : Prop :=
  space.base.val ≤ number.val ∧ number.val < space.base.val + space.len.val ∧
    space.sent_acknowledged.val.getD (physicalSlot space number) false = false

instance (space : PacketSpace) (number : U64) : Decidable (unacknowledged space number) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The lookup returns precisely the retained, previously unacknowledged send time. -/
theorem unacknowledged_sent_at_spec (space : PacketSpace) (number : U64) (ring : Ring space) :
    space.unacknowledged_sent_at number ⦃ found =>
      found = if unacknowledged space number then some (sentAt space number) else none ⦄ := by
  unfold PacketSpace.unacknowledged_sent_at
  by_cases below : number < space.base
  · simp only [below, ↓reduceIte]
    have outside : ¬ unacknowledged space number := by
      intro h
      have := (UScalar.lt_equiv _ _).mp below
      exact Nat.not_lt_of_ge h.1 this
    simp [outside]
  · rw [ite_eq_right below]
    have low : space.base.val ≤ number.val := by scalar_tac
    step as ⟨offset, offsetEq⟩
    simp only [lift, bind_ok]
    have lengthCast := QuicStreamSend.usize_u64 space.len
    by_cases outside : offset ≥ UScalar.cast .U64 space.len
    · rw [ite_eq_left outside]
      have missing : ¬ unacknowledged space number := by
        intro h
        have high := h.2.1
        have bound : space.len.val ≤ offset.val := by scalar_tac
        omega
      simp [missing]
    · rw [ite_eq_right outside]
      have high : number.val < space.base.val + space.len.val := by
        have : offset.val < (UScalar.cast .U64 space.len).val := by scalar_tac
        rw [lengthCast] at this
        omega
      step with QuicShapeProofs.slot_value space ring number low high as ⟨row, rowEq⟩
      have exactRow : row.val = physicalSlot space number := rowEq
      have inside : row.val < 128 := by rw [rowEq]; exact Nat.mod_lt _ (by decide)
      step as ⟨acked, readAcked⟩
      have bit := QuicPacketRecovery.getD_read _ _ false acked inside readAcked
      rw [exactRow] at bit
      cases acked
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨time, readTime⟩
        have timeEq := QuicPacketRecovery.getD_read _ _ 0#u64 time inside readTime
        have eligible : unacknowledged space number := ⟨low, high, bit⟩
        simp only [ite_eq_left eligible, Option.some.injEq]
        exact timeEq.symm.trans (by rw [sentAt, ← exactRow])
      · have missing : ¬ unacknowledged space number := by
          intro eligible
          have falseBit := eligible.2.2
          rw [bit] at falseBit
          exact Bool.noConfusion falseBit
        simp only [↓reduceIte, WP.spec_ok, ite_eq_right missing]

def recoveryNumber (read : AckRead) (after : Summary) : U64 :=
  if read.fresh_largest.isSome then read.largest else after.newly

def recoverySentAt (space : PacketSpace) (read : AckRead) (after : Summary) : U64 :=
  read.fresh_largest.getD (sentAt space after.newly)

def recoveryPacket (space : PacketSpace) (read : AckRead) (_before after : Summary) :
    fictionet_core.rtt.quic.Packet :=
  ⟨0#u64, recoverySentAt space read after, after.newly_eliciting⟩

def recoveryTable (space : PacketSpace) (read : AckRead) (before after : Summary) :
    fictionet_core.table.Table U64 fictionet_core.rtt.quic.Packet 1#usize :=
  ⟨Array.from [some (recoveryNumber read after, recoveryPacket space read before after)] rfl⟩

def recoveryAck (space : PacketSpace) (read : AckRead) (before after : Summary)
    (timing : AckContext) (delay : U128) : fictionet_core.rtt.quic.Ack 1#usize :=
  ⟨.Application, 0#u64, read.largest, recoveryTable space read before after,
    timing.now_ms, timing.now_ms, .Available, timing.confirmation, delay,
    timing.peer_max_ack_delay, timing.role, timing.peer_validation⟩

private theorem singleton_insert (number : U64) (packet : fictionet_core.rtt.quic.Packet) :
    ∃ empty : fictionet_core.table.Table U64 fictionet_core.rtt.quic.Packet 1#usize,
    ∃ result : core.result.Result Usize (U64 × fictionet_core.rtt.quic.Packet),
      fictionet_core.table.Table.new U64 fictionet_core.rtt.quic.Packet 1#usize = ok empty ∧
      empty.insert number packet = ok (result, ⟨Array.from [some (number, packet)] rfl⟩) := by
  obtain ⟨empty, created, rows⟩ := TableProofs.new_spec U64 fictionet_core.rtt.quic.Packet 1#usize
  obtain ⟨result, full, inserted, effect⟩ := TableProofs.insert_spec empty number packet
  simp only [rows] at effect
  obtain ⟨row, atZero, _, exactRows⟩ := effect
  have fullEq : full = ⟨Array.from [some (number, packet)] rfl⟩ := by
    cases full
    congr
    apply Aeneas.Std.Array.ext
    simpa using exactRows
  exact ⟨empty, result, created, fullEq ▸ inserted⟩

theorem ack_recovery_unchanged (recovery : Recovery) (space : PacketSpace) (read : AckRead)
    (before after : Summary) (timing : AckContext) (unchanged : after.acked = before.acked) :
    ack_recovery recovery space read before after timing = ok recovery := by
  simp [ack_recovery, unchanged]

/-- An ACK with no new packet leaves recovery unchanged; a decoded delay drives the exact core receive call. -/
theorem ack_recovery_spec (recovery : Recovery) (space : PacketSpace) (read : AckRead)
    (before after : Summary) (timing : AckContext)
    (fallback : after.acked ≠ before.acked → read.fresh_largest = none →
      Ring space ∧ QuicShapeProofs.tracked space after.newly.val) :
    ack_recovery recovery space read before after timing =
      (if after.acked = before.acked then ok recovery else do
        let delay ← fictionet_core.rtt.quic.decode_ack_delay timing.ack_delay_exponent read.delay
        match delay with
        | none => ok recovery
        | some delay =>
          let rtt ← fictionet_core.rtt.quic.Quic.receive recovery.rtt ⟨false, false⟩
            (recoveryAck space read before after timing delay)
          ok ⟨rtt, timing.now_ms⟩) := by
  unfold ack_recovery
  split
  · rfl
  · obtain ⟨empty, result, created, inserted⟩ :=
      singleton_insert (recoveryNumber read after) (recoveryPacket space read before after)
    cases fresh : read.fresh_largest with
    | some time =>
      simp only [recoveryNumber, recoveryPacket, recoverySentAt, fresh,
        Option.isSome_some, Option.getD_some, ↓reduceIte] at inserted
      simp only [bind_ok, created]
      simp only [uncurry_apply_pair]
      rw [inserted, bind_ok]
      simp [uncurry_apply_pair, recoveryAck, recoveryTable, recoveryPacket, recoveryNumber,
        recoverySentAt, fresh]
      rfl
    | none =>
      obtain ⟨ring, bounds⟩ := fallback (by assumption) fresh
      obtain ⟨row, ran, rowEq⟩ := ok_of_spec
        (QuicShapeProofs.slot_value space ring after.newly bounds.1 bounds.2)
      have inside : row.val < 128 := by rw [rowEq]; exact Nat.mod_lt _ (by decide)
      have readTime : space.sent_time.index_usize row ⦃ time => time = sentAt space after.newly ⦄ := by
        step as ⟨time, indexed⟩
        have value := QuicPacketRecovery.getD_read _ _ 0#u64 time inside indexed
        simpa [sentAt, physicalSlot, QuicShapeProofs.ackSlot, rowEq] using value.symm
      obtain ⟨time, indexed, value⟩ := ok_of_spec readTime
      simp only [recoveryNumber, recoveryPacket, recoverySentAt, fresh,
        Option.isSome_none, Option.getD_none, Bool.false_eq_true, ↓reduceIte] at inserted
      simp only [ran, bind_ok, indexed, value, created]
      simp only [uncurry_apply_pair]
      rw [inserted, bind_ok]
      simp [uncurry_apply_pair, recoveryAck, recoveryTable, recoveryPacket, recoveryNumber,
        recoverySentAt, fresh]
      rfl

theorem ack_recovery_invalid_delay (recovery : Recovery) (space : PacketSpace) (read : AckRead)
    (before after : Summary) (timing : AckContext)
    (fallback : after.acked ≠ before.acked → read.fresh_largest = none →
      Ring space ∧ QuicShapeProofs.tracked space after.newly.val)
    (invalid : fictionet_core.rtt.quic.decode_ack_delay timing.ack_delay_exponent read.delay = ok none) :
    ack_recovery recovery space read before after timing = ok recovery := by
  rw [ack_recovery_spec recovery space read before after timing fallback]
  split <;> simp [invalid]

/-- A rejected or discarded packet preserves all five committed
frame-processing states. -/
theorem read_frames_rollback (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize)
    (recovery : Recovery) (payload : Slice U8) (context : AckContext)
    (error : ReceiveError) (space' : PacketSpace) (streams' : Streams) (peer' : PeerIds)
    (link' : Link) (crypto' : Array U8 4096#usize) (recovery' : Recovery)
    (ran : read_frames space streams peer link crypto recovery payload context =
      ok (.Err error, space', streams', peer', link', crypto', recovery')) :
    space' = space ∧ streams' = streams ∧ peer' = peer ∧ link' = link ∧ recovery' = recovery := by
  exact QuicPacketTransitions.frame_error_rollback space streams peer link crypto recovery payload
    context error space' streams' peer' link' crypto' recovery' ran

#print axioms unacknowledged_sent_at_spec
#print axioms ack_recovery_spec
#print axioms read_frames_rollback

end QuicPacketAckRecovery
