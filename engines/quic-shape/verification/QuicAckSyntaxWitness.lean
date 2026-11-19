module

public import QuicAckSyntax
import Table

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open QuicShapeProofs

namespace QuicAckSyntax.Witness

private theorem readOctet (wire : Slice U8) (pos next : Usize) (byte : U8) (value : U64)
    (inside : pos.val < wire.length) (read : wire.index_usize pos = ok byte)
    (small : byte.val < 64) (valueEq : byte.val = value.val) (nextEq : pos.val + 1 = next.val) :
    read_varint wire pos = ok (some (value, next)) := by
  obtain ⟨_, ran, v, n, rfl, vEq, nEq⟩ := TableProofs.ok_of_spec
    (read_varint_octet_spec wire pos byte inside read small)
  rw [ran, UScalar.eq_of_val_eq (vEq.trans valueEq), UScalar.eq_of_val_eq (nEq.trans nextEq)]

public def twoFields : Slice U8 := Slice.from [0#u8, 0#u8] (by scalar_tac)

public def truncated : Slice U8 := Slice.from [2#u8, 0#u8, 1#u8, 0#u8, 0#u8] (by scalar_tac)

private def ackFields : Prefix truncated 0#usize where
  largest := 2#u64
  delay := 0#u64
  count := 1#u64
  first := 0#u64
  afterLargest := 1#usize
  afterDelay := 2#usize
  afterCount := 3#usize
  afterFirst := 4#usize
  largestRead := readOctet truncated 0#usize 1#usize 2#u8 2#u64 (by decide) rfl (by decide) rfl rfl
  delayRead := readOctet truncated 1#usize 2#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl
  countRead := readOctet truncated 2#usize 3#usize 1#u8 1#u64 (by decide) rfl (by decide) rfl rfl
  firstRead := readOctet truncated 3#usize 4#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl

public def timing : AckTiming := ⟨2#u64, 375#u64⟩
public def summary : Summary := ⟨false, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩

private def AllPending (s : PacketSpace) : Prop :=
  ∀ n, tracked s n → s.sent_acknowledged.val.getD (ackSlot s n) false = false ∧
    s.sent_outstanding.val.getD (ackSlot s n) false = true

private theorem recordOne (s : PacketSpace) (ring : Ring s) (room : s.len.val < 128)
    (fresh : s.next.val + 1 < 2 ^ 62) (budget : s.in_flight.val + 32 ≤ U64.max)
    (pending : AllPending s) :
    ∃ t, s.record_sent 1#u64 32#u64 core.num.U64.MAX 0#u64 = ok (some s.next, t) ∧
      Ring t ∧ t.len.val = s.len.val + 1 ∧ t.next.val = s.next.val + 1 ∧
      t.in_flight.val = s.in_flight.val + 32 ∧ AllPending t := by
  obtain ⟨⟨_, next⟩, ran, number, good, flight, len, issued, status⟩ := TableProofs.ok_of_spec
    (record_sent_statuses s ring 1#u64 32#u64 core.num.U64.MAX 0#u64 ⟨room, fresh, budget⟩)
  change Ring next at good
  change next.len.val = s.len.val + 1 at len
  change next.next.val = s.next.val + 1 at issued
  refine ⟨next, number ▸ ran, good, len, issued, flight, ?_⟩
  intro n hn
  obtain ⟨ack, outstanding⟩ := status n hn
  by_cases new : n = s.next.val
  · simpa only [new, ite_true] using And.intro ack outstanding
  · have track : tracked s n := by
      obtain ⟨_, _, before, _⟩ := ring
      obtain ⟨_, _, after, _⟩ := good
      unfold tracked at hn ⊢
      omega
    simpa only [new, ite_false, (pending n track).1, (pending n track).2] using And.intro ack outstanding

private theorem packet_space_start : PacketSpace.new ⦃ s => Ring s ∧ s.len.val = 0 ∧
    s.next = 0#u64 ∧ s.in_flight.val = 0 ∧ AllPending s ⦄ := by
  have reachable := new_space_spec
  unfold PacketSpace.new at reachable ⊢
  simp only [WP.spec_ok] at reachable ⊢
  refine ⟨reachable.1, by simp, by simp, by simp, ?_⟩
  intro n hn
  unfold tracked at hn
  simp at hn

private theorem two_fields_valid : Ranges twoFields 0#usize 2 1 2#usize := by
  exact ⟨0#u64, 0#u64, 1#usize, 2#usize,
    readOctet twoFields 0#usize 1#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl,
    readOctet twoFields 1#usize 2#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl,
    by decide, by decide, rfl⟩

/-- Validation and mutation consume both octets of a legal additional
range. On the same translated starting state with three sent packets,
a truncated ACK is rejected before even its first range is applied. -/
public theorem ack_range_validation_run (streams : Streams) :
    validate_ack_ranges twoFields 0#usize 2#u64 1#u64 = ok (some 2#usize) ∧
    ∃ fresh first second sent,
      PacketSpace.new = ok fresh ∧
      fresh.record_sent 1#u64 32#u64 core.num.U64.MAX 0#u64 = ok (some 0#u64, first) ∧
      first.record_sent 1#u64 32#u64 core.num.U64.MAX 0#u64 = ok (some 1#u64, second) ∧
      second.record_sent 1#u64 32#u64 core.num.U64.MAX 0#u64 = ok (some 2#u64, sent) ∧
      sent.read_ack_frame streams truncated 0#usize false timing summary =
        ok (.Err .FrameEncoding, sent, streams, summary) ∧
      ∃ marked checked,
        sent.read_ranges twoFields 0#usize 2#u64 2#u64 1#u64 summary =
          ok (.Ok 2#usize, marked, checked) ∧
        SameShape marked sent ∧ checked.ranges.val = 2 ∧
        ∀ n, n < 3 →
          (marked.sent_acknowledged.val.getD (ackSlot sent n) false = true ↔ n = 0 ∨ n = 2) ∧
          (marked.sent_outstanding.val.getD (ackSlot sent n) false = true ↔ n = 1) := by
  constructor
  · obtain ⟨r, ran, exactResult, _⟩ := TableProofs.ok_of_spec
      (validate_ack_ranges_spec twoFields 0#usize 2#u64 1#u64 (by decide))
    rw [ran, (exactResult 2#usize).mpr two_fields_valid]
  · obtain ⟨fresh, started, ring, empty, next, flight, freshPending⟩ :=
      TableProofs.ok_of_spec packet_space_start
    obtain ⟨first, sentZero, ringOne, lenOne, nextOne, flightOne, firstPending⟩ :=
      recordOne fresh ring (by omega) (by rw [next]; decide) (by rw [flight]; scalar_tac) freshPending
    have one : first.next = 1#u64 := UScalar.eq_of_val_eq (by rw [nextOne, next]; rfl)
    obtain ⟨second, sentOne, ringTwo, lenTwo, nextTwo, flightTwo, secondPending⟩ :=
      recordOne first ringOne (by omega) (by rw [one]; decide)
        (by rw [flightOne, flight]; scalar_tac) firstPending
    have two : second.next = 2#u64 := UScalar.eq_of_val_eq (by rw [nextTwo, one]; rfl)
    obtain ⟨sent, sentTwo, ringThree, lenThree, nextThree, _, sentPending⟩ :=
      recordOne second ringTwo (by omega) (by rw [two]; decide)
        (by rw [flightTwo, flightOne, flight]; scalar_tac) secondPending
    refine ⟨fresh, first, second, sent, started, next ▸ sentZero, one ▸ sentOne, two ▸ sentTwo,
      ?_, ?_⟩
    · apply read_ack_rejects_bad_ranges _ _ _ _ _ _ _ ackFields (by decide)
      intro stop invalid
      change Ranges truncated 4#usize 2 1 stop at invalid
      obtain ⟨gap, length, gapEnd, lengthEnd, gapRead, lengthRead, _, _, _⟩ := invalid
      have parsedGap := readOctet truncated 4#usize 5#usize 0#u8 0#u64
        (by decide) rfl (by decide) rfl rfl
      rw [parsedGap] at gapRead
      simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at gapRead
      obtain ⟨_, rfl⟩ := gapRead
      have missing : read_varint truncated 5#usize = ok none := by
        unfold read_varint
        exact ite_eq_left (by decide)
      rw [missing] at lengthRead
      simp at lengthRead
    · obtain ⟨⟨result, marked, checked⟩, ran, shape, _, _, _, _, _, _, exactEnd, counted, marks⟩ :=
        TableProofs.ok_of_spec (read_ranges_refines sent ringThree twoFields 0#usize 2#u64 2#u64
          1#u64 summary (by decide) (by decide) (by change 256 ≤ U64.max; scalar_tac)
          (by change 256 ≤ U64.max; scalar_tac) (by change 3 ≤ U64.max; scalar_tac))
      have parsed := (exactEnd 2#usize).mpr two_fields_valid
      change result = .Ok 2#usize at parsed
      have consistent : AckConsistent sent := by
        intro n hn seen
        rw [(sentPending n hn).1] at seen
        contradiction
      refine ⟨marked, checked, by rw [ran, parsed], shape, counted _ parsed, ?_⟩
      intro n bound
      have track : tracked sent n := by
        have whole := ringThree.2.2.1
        have three : sent.next.val = 3 := by rw [nextThree, two]; rfl
        unfold tracked
        omega
      have markedRows := marks _ parsed consistent
      have gap := readOctet twoFields 0#usize 1#usize 0#u8 0#u64
        (by decide) rfl (by decide) rfl rfl
      have len := readOctet twoFields 1#usize 2#usize 0#u8 0#u64
        (by decide) rfl (by decide) rfl rfl
      have covers : ((2#u64 : U64).val ≤ n ∧ n ≤ (2#u64 : U64).val) ∨
          RangesCover twoFields 0#usize (2#u64 : U64).val n (1#u64 : U64).val ↔
          n = 0 ∨ n = 2 := by
        change (2 ≤ n ∧ n ≤ 2) ∨ RangesCover twoFields 0#usize 2 n 1 ↔ _
        simp [RangesCover, gap, len]
        omega
      rw [markedRows.acked n track, markedRows.outstanding n track,
        (sentPending n track).1, (sentPending n track).2, covers]
      simp only [Bool.false_eq_true, false_or, true_and]
      omega

public def countsThenPing : Slice U8 := Slice.from [1#u8, 2#u8, 3#u8, 1#u8] (by scalar_tac)

public def missingCe : Slice U8 :=
  Slice.from [3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8] (by scalar_tac)

private def ecnFields : Prefix missingCe 1#usize where
  largest := 0#u64
  delay := 0#u64
  count := 0#u64
  first := 0#u64
  afterLargest := 2#usize
  afterDelay := 3#usize
  afterCount := 4#usize
  afterFirst := 5#usize
  largestRead := readOctet missingCe 1#usize 2#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl
  delayRead := readOctet missingCe 2#usize 3#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl
  countRead := readOctet missingCe 3#usize 4#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl
  firstRead := readOctet missingCe 4#usize 5#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl

/-- The translated ECN preflight stops before a following PING. With
the CE count missing, the public frame walk refuses an ACK of a real
outstanding packet and preserves the initial flight charge. -/
public theorem ack_ecn_validation_run (streams : Streams) (peer : PeerIds) :
    skip_ecn countsThenPing 0#usize true = ok (some 3#usize) ∧
    ∃ fresh sent,
      PacketSpace.new = ok fresh ∧
      fresh.record_sent 1#u64 32#u64 core.num.U64.MAX 0#u64 = ok (some 0#u64, sent) ∧
      sent.in_flight.val = 32 ∧
      read_frames sent streams peer missingCe 2#u64 375#u64 =
        ok (.Err .FrameEncoding, sent, streams, peer) := by
  constructor
  · obtain ⟨_, ran, tail, _⟩ := TableProofs.ok_of_spec
      (skip_ecn_spec countsThenPing 0#usize true (by decide))
    have valid : EcnTail countsThenPing 0#usize true 3#usize := by
      exact ⟨1#u64, 2#u64, 3#u64, 1#usize, 2#usize,
        readOctet countsThenPing 0#usize 1#usize 1#u8 1#u64 (by decide) rfl (by decide) rfl rfl,
        readOctet countsThenPing 1#usize 2#usize 2#u8 2#u64 (by decide) rfl (by decide) rfl rfl,
        readOctet countsThenPing 2#usize 3#usize 3#u8 3#u64 (by decide) rfl (by decide) rfl rfl⟩
    rw [ran, (tail _).mpr valid]
  · obtain ⟨fresh, started, ring, empty, next, flight, pending⟩ :=
      TableProofs.ok_of_spec packet_space_start
    obtain ⟨sent, sentZero, _, _, _, charged, _⟩ :=
      recordOne fresh ring (by omega) (by rw [next]; decide) (by rw [flight]; scalar_tac) pending
    refine ⟨fresh, sent, started, next ▸ sentZero, by omega, ?_⟩
    have invalid (stop : Usize) : ¬ EcnTail missingCe 5#usize true stop := by
      have read0 := readOctet missingCe 5#usize 6#usize 1#u8 1#u64
        (by decide) rfl (by decide) rfl rfl
      have read1 := readOctet missingCe 6#usize 7#usize 2#u8 2#u64
        (by decide) rfl (by decide) rfl rfl
      have absent : read_varint missingCe 7#usize = ok none := by
        unfold read_varint
        exact ite_eq_left (by decide)
      simp [EcnTail, read0, read1, absent]
    have refused := read_ack_rejects_bad_ecn sent streams missingCe 1#usize timing summary
      ecnFields 5#usize (by decide) rfl invalid
    exact read_frames_first_ack_refusal sent streams peer missingCe true 2#u64 375#u64
      (by decide) rfl .FrameEncoding refused

end QuicAckSyntax.Witness

#print axioms QuicAckSyntax.Witness.ack_range_validation_run
#print axioms QuicAckSyntax.Witness.ack_ecn_validation_run
