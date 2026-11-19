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

public def timing : AckContext := ⟨2#u64, 3#u8, 25#u64, .Confirmed, .Client, .Complete⟩
public def summary : Summary := ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩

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
    s.next = 0#u64 ∧ s.in_flight.val = 0 ∧ s.fin_packets.val = 0 ∧ AllPending s ⦄ := by
  have reachable := new_space_spec
  unfold PacketSpace.new at reachable ⊢
  simp only [WP.spec_ok] at reachable ⊢
  refine ⟨reachable.1, by simp, by simp, by simp, by simp, ?_⟩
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
      sent.read_ack_frame streams truncated 0#usize false summary =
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
  · obtain ⟨fresh, started, ring, empty, next, flight, _, freshPending⟩ :=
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
    · apply read_ack_rejects_bad_ranges _ _ _ _ _ _ ackFields (by decide)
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
    · obtain ⟨⟨result, marked, checked⟩, ran, shape, _, _, _, _, _, _, exactEnd, counted, marks, _⟩ :=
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

public def finPacket : SentStream := ⟨0#u64, 0#u64, 0#u64, true⟩

/-- Starting from the translated empty packet space, send tracking records a
FIN-only stream range. The ACK marks that packet and the translated FIN pass
settles the stream's FIN. The stream table is supplied by the caller. -/
public theorem ack_fin_run (streams : Streams) : ∃ fresh sent marked checked after observed,
    PacketSpace.new = ok fresh ∧
    fresh.record_packet 1#u64 32#u64 finPacket = ok (0#u64, sent) ∧
    sent.mark_range 0#u64 0#u64 summary = ok (marked, checked) ∧
    marked.acknowledge_fins streams checked = ok (after, observed) ∧
    after.send_fin_acknowledged.val.getD 0 false = true ∧
    after.send_fin_pending.val.getD 0 false = false ∧ observed.visited.val = 2 := by
  obtain ⟨fresh, started, ring, empty, next, flight, noFin, _⟩ :=
    TableProofs.ok_of_spec packet_space_start
  obtain ⟨⟨number, sent⟩, sentRun, numberEq, sentRing, len, issued, _, head, _, _, streamRow, _, _,
    fin, ack, finCount, _⟩ := TableProofs.ok_of_spec
    (record_packet_spec fresh 1#u64 32#u64 finPacket ring (by omega) (by rw [next]; decide)
      (by rw [flight]; scalar_tac) (by intro _; rw [noFin]; scalar_tac))
  change sent.len.val = fresh.len.val + 1 at len
  change Ring sent at sentRing
  change number = fresh.next at numberEq
  change sent.next.val = fresh.next.val + 1 at issued
  change sent.head = fresh.head at head
  have issuedOne : sent.next.val = 1 := by rw [issued, next]; rfl
  have sentLen : sent.len.val = 1 := by omega
  have sentBase : sent.base.val = 0 := by have := sentRing.2.2.1; omega
  have slot : (fresh.head.val + fresh.len.val) % 128 = (sent.head.val + 0) % 128 := by
    rw [head, empty]
  have trackedZero : tracked sent 0 := by simp [tracked, sentBase, sentLen]
  have zeroSlot : ackSlot sent 0 = (sent.head.val + 0) % 128 := by simp [ackSlot]
  have initialAck : sent.sent_acknowledged.val.getD (ackSlot sent 0) false = false := by
    simp only [zeroSlot, ← slot, List.getD, ack, Option.getD_some]
  have consistent : AckConsistent sent := by
    intro n track seen
    unfold tracked at track
    have zero : n = 0 := by omega
    subst n
    rw [initialAck] at seen
    contradiction
  obtain ⟨⟨marked, checked⟩, markRun, shape, walk, applyMark⟩ := TableProofs.ok_of_spec
    (mark_range_refines sent sentRing 0#u64 0#u64 summary
      (by change 128 ≤ U64.max; scalar_tac) (by change 128 ≤ U64.max; scalar_tac))
  have marks := applyMark consistent
  change Marks marked sent (fun n => (0 : Nat) ≤ n ∧ n ≤ 0) at marks
  change SameShape marked sent at shape
  have markAck : marked.sent_acknowledged.val.getD ((marked.head.val + 0) % 128) false = true := by
    rw [shape.2.1, ← zeroSlot, marks.acked 0 trackedZero]
    exact Or.inr ⟨le_rfl, le_rfl⟩
  have markLen : marked.len.val = 1 := by rw [shape.1, sentLen]
  have fins := congrArg PacketSpace.sent_fin marks.frame
  change marked.sent_fin = sent.sent_fin at fins
  have streamsOf := congrArg PacketSpace.sent_stream marks.frame
  change marked.sent_stream = sent.sent_stream at streamsOf
  have finBit : marked.sent_fin.val.getD ((marked.head.val + 0) % 128) false = true := by
    rw [shape.2.1, ← slot, fins]
    simp only [List.getD, fin, Option.getD_some]
    rfl
  have owner : (marked.sent_stream.val.getD ((marked.head.val + 0) % 128) 0#u64).val = 0 := by
    rw [shape.2.1, ← slot, streamsOf]
    simp only [List.getD, streamRow, Option.getD_some]
    rfl
  have inspect : checked.visited.val = 1 := by
    have count := walk.1
    change checked.visited.val = 0 + (below sent 1 - below sent 0) at count
    simpa [below, sentBase, sentLen] using count
  have full : marked.fin_packets.val = 1 := by
    have count := congrArg PacketSpace.fin_packets marks.frame
    change marked.fin_packets = sent.fin_packets at count
    rw [count]
    simpa [finPacket, noFin] using finCount
  have notEmpty : marked.fin_packets ≠ 0#usize := by
    intro zero
    rw [zero] at full
    contradiction
  obtain ⟨⟨after, observed⟩, ran, settled, _, visits⟩ := TableProofs.ok_of_spec
    (acknowledge_fins_spec marked streams checked (shape.ring sentRing) (by
      intro i lt
      have zero : i = 0 := by omega
      subst i
      exact fun _ => by rw [owner]; decide) (by
      intro zero
      exact (notEmpty zero).elim) (by rw [inspect, markLen]; scalar_tac))
  have hit : ∃ i, i < marked.len.val ∧ FinAt marked i 0 :=
    ⟨0, by omega, finBit, markAck, owner.symm⟩
  change FinsSettled after streams (fun stream => ∃ i, i < marked.len.val ∧ FinAt marked i stream) at settled
  refine ⟨fresh, sent, marked, checked, after, observed, started, ?_, markRun, ran, ?_, ?_, ?_⟩
  · rw [sentRun, numberEq, next]
  · exact (settled.acknowledged 0 (by decide)).mpr (Or.inr hit)
  · apply Bool.eq_false_iff.mpr
    intro pending
    exact ((settled.pending 0 (by decide)).mp pending).2 hit
  · simpa [notEmpty, markLen, inspect] using visits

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
public theorem ack_ecn_validation_run (streams : Streams) (peer : PeerIds) (link : Link)
    (crypto : Array U8 4096#usize) (recovery : Recovery) :
    skip_ecn countsThenPing 0#usize true = ok (some 3#usize) ∧
    ∃ fresh sent,
      PacketSpace.new = ok fresh ∧
      fresh.record_sent 1#u64 32#u64 core.num.U64.MAX 0#u64 = ok (some 0#u64, sent) ∧
      sent.in_flight.val = 32 ∧
      read_frames sent streams peer link crypto recovery missingCe timing =
        ok (.Err (.Close .FrameEncoding), sent, streams, peer, link, crypto, recovery) := by
  constructor
  · obtain ⟨_, ran, tail, _⟩ := TableProofs.ok_of_spec
      (skip_ecn_spec countsThenPing 0#usize true (by decide))
    have valid : EcnTail countsThenPing 0#usize true 3#usize := by
      exact ⟨1#u64, 2#u64, 3#u64, 1#usize, 2#usize,
        readOctet countsThenPing 0#usize 1#usize 1#u8 1#u64 (by decide) rfl (by decide) rfl rfl,
        readOctet countsThenPing 1#usize 2#usize 2#u8 2#u64 (by decide) rfl (by decide) rfl rfl,
        readOctet countsThenPing 2#usize 3#usize 3#u8 3#u64 (by decide) rfl (by decide) rfl rfl⟩
    rw [ran, (tail _).mpr valid]
  · obtain ⟨fresh, started, ring, empty, next, flight, _, pending⟩ :=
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
    have refused := read_ack_rejects_bad_ecn sent streams missingCe 1#usize summary
      ecnFields 5#usize (by decide) rfl invalid
    exact read_frames_first_ack_refusal sent streams peer link crypto recovery missingCe true timing
      (by decide) rfl .FrameEncoding refused

end QuicAckSyntax.Witness

#print axioms QuicAckSyntax.Witness.ack_range_validation_run
#print axioms QuicAckSyntax.Witness.ack_fin_run
#print axioms QuicAckSyntax.Witness.ack_ecn_validation_run
