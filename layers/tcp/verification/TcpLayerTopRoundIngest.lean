import TcpLayerTopRowSackNative
import TcpLayerTopAckStageGate

/-! # TcpLayerTopRoundIngest: why the fast-recovery round's send count goes to zero on an arrival

The native row ends a fast-recovery round (RFC 5681 section 4.3) in `ep_round_check`: at an
ACK that covers the round's last send (`ep_last_seq`), cumulatively (`ep_round_ack`) or by a
SACK block (`ingest_sack_blocks`), no sooner than `ep_min_until`; or, with SACK repair, at or
after `ep_round_until`. Here each of the three steps is read with its reason, and the two
covering reasons are read on the log as `recoveryAckCovers`, the term of `recoveryRoundBound`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv
open TcpLayerTopRowSackMerge (seqOff)
open TcpLayerTopRowSackNative (specValid)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRoundIngest

section Native

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopAckStageGate (ep_round_check_reason)

/-- **`ep_round_ack` with its reason**: `ep_round_check`, covered when the ACK is past the
round's last send. -/
theorem ep_round_ack_reason {x d : conn.Conn B E} {ack : U64}
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) :
    d = { x with incarnation.send_cold :=
        { x.incarnation.send_cold with ep_seg_sent := d.incarnation.send_cold.ep_seg_sent } } ∧
      (d.incarnation.send_cold.ep_seg_sent = x.incarnation.send_cold.ep_seg_sent ∨
        (d.incarnation.send_cold.ep_seg_sent = 0#u64 ∧
          ((x.incarnation.send_cold.ep_last_seq.val < ack.val ∧
              x.incarnation.send_cold.ep_min_until.val ≤ x.now.val) ∨
            (x.incarnation.congestion.repair = .Sack ∧
              x.incarnation.send_cold.ep_round_until.val < seq.FAR.val ∧
              x.incarnation.send_cold.ep_round_until.val ≤ x.now.val)))) := by
  unfold arrive.Conn.ep_round_ack at h
  obtain ⟨shape, reason⟩ := ep_round_check_reason iR iM eR eM h
  refine ⟨shape, ?_⟩
  rcases reason with kept | ⟨zero, ⟨cov, late⟩ | timed⟩
  · exact Or.inl kept
  · exact Or.inr ⟨zero, Or.inl ⟨by simpa using cov, late⟩⟩
  · exact Or.inr ⟨zero, Or.inr timed⟩

/-- An ACK that stays in recovery keeps the round's timing and can reset its count
only through the round check. -/
theorem recovery_ack_round_frame {row after : conn.Conn B E} {acked ack : U64}
    (run : arrive.Conn.recovery_ack iR iM eR eM row acked ack = ok after)
    (within : ack.val ≤ row.congestion.recover.val) :
    after.send_cold.ep_last_seq = row.send_cold.ep_last_seq ∧
    after.send_cold.ep_round_until = row.send_cold.ep_round_until ∧
    after.send_cold.ep_min_until = row.send_cold.ep_min_until ∧
    (after.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent ∨
      (after.send_cold.ep_seg_sent = 0#u64 ∧
        ((row.send_cold.ep_last_seq.val < ack.val ∧ row.send_cold.ep_min_until.val ≤ row.now.val) ∨
          (row.congestion.repair = .Sack ∧ row.send_cold.ep_round_until.val < seq.FAR.val ∧
            row.send_cold.ep_round_until.val ≤ row.now.val)))) := by
  obtain ⟨count, congestion, repaired, checked, _, repair, stayed, _⟩ :=
    TcpLayerArrive.recovery_ack_steps iR iM eR eM row after acked ack run
  obtain ⟨_, reason⟩ := ep_round_ack_reason checked
  let staged : conn.Conn B E :=
    { row with
      incarnation.congestion := congestion
      incarnation.send_cold := { row.incarnation.send_cold with ep_seg_sent := count } }
  obtain ⟨slow, partialAck, sackAck⟩ :=
    TcpLayerArrive.recovery_acked_cases iR iM eR eM staged repaired repair
  rw [stayed (Nat.not_lt.mpr within)]
  by_cases fast : staged.incarnation.congestion.recovery = .Fast
  · cases mode : staged.incarnation.congestion.repair with
    | Partial =>
      rw [partialAck fast mode]
      exact ⟨rfl, rfl, rfl, reason⟩
    | Sack =>
      obtain ⟨_, _, _, shape, _⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM
        staged repaired (sackAck fast mode)
      rw [shape]
      exact ⟨rfl, rfl, rfl, reason⟩
  · rw [slow fast]
    exact ⟨rfl, rfl, rfl, reason⟩

/-- **The ingest loop's covered flag.** From block `j` on, the loop keeps the send state, and
the flag it returns is set only if it was set, or one of the blocks the spec finds valid
holds `last`. -/
theorem ingest_loop_covered (sending : conn.Sending)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (inspect : Bool)
    (limit : Usize) (last : U64) (hlimit : limit.val ≤ 4)
    (hU : 4294967296 ≤ sending.una.val) (hulim : sending.una.val < seq.LIMIT.val)
    (hUM : sending.una.val ≤ sending.max.val)
    (hspan : sending.max.val - sending.una.val < 2147483648) :
    ∀ k (j : Usize) (runs : assemble.Runs E) (covered learned : Bool)
      (s' : conn.Sending) (runs' : assemble.Runs E) (covered' learned' : Bool),
      limit.val - j.val = k → j.val ≤ limit.val →
      arrive.Conn.ingest_sack_blocks_loop eR eM sending runs sack inspect limit
          last covered j learned = ok (s', runs', covered', learned') →
      s' = sending ∧
        (covered' = true → covered = true ∨
          ∃ blk ∈ (((sack.val.take limit.val).drop j.val).map TcpSegmentRfc.blk).filter
              (specValid sending.una.val sending.max.val),
            sending.una.val + seqOff sending.una.val blk.left ≤ last.val ∧
              last.val < sending.una.val + seqOff sending.una.val blk.right) := by
  intro k
  induction k with
  | zero =>
    intro j runs covered learned s' runs' covered' learned' hk hj h
    have hnot : ¬ (j < limit) := by change ¬ (j.val < limit.val); omega
    rw [arrive.Conn.ingest_sack_blocks_loop] at h
    simp only [hnot, ↓reduceIte] at h
    have e := ok_inj h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, rfl, -⟩ := e
    exact ⟨rfl, fun c => Or.inl c⟩
  | succ k ih =>
    intro j runs covered learned s' runs' covered' learned' hk hj h
    have hjval : j.val < limit.val := by omega
    have hlt : j < limit := hjval
    have hlen4 : sack.val.length = 4 := sack.property
    have hindex : j.val < sack.val.length := by omega
    have hblock : Array.index_usize sack j = ok sack.val[j.val] := by
      unfold Array.index_usize
      simp [List.getElem?_eq_getElem hindex]
    obtain ⟨left, hleft, hleftv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec sending.una sack.val[j.val].left (by
        have : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
        omega))
    obtain ⟨right, hright, hrightv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec sending.una sack.val[j.val].right (by
        have : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
        omega))
    have hone : (1#usize).val = 1 := rfl
    obtain ⟨j', hnext, hnextv⟩ :=
      TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := j) (y := 1#usize) (by
        have : 4 ≤ UScalar.max UScalarTy.Usize := by
          rw [UScalar.max_def]
          rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
        omega))
    have hj' : j'.val = j.val + 1 := by rw [hnextv, hone]
    have hdrop : (sack.val.take limit.val).drop j.val =
        sack.val[j.val] :: (sack.val.take limit.val).drop j'.val := by
      have hlt' : j.val < (sack.val.take limit.val).length := by
        simp only [List.length_take]; omega
      rw [List.drop_eq_getElem_cons hlt', List.getElem_take, hj']
    have hvalid_iff :
        (((left > sending.una) && (left < right)) && (right <= sending.max)) = true ↔
          specValid sending.una.val sending.max.val (TcpSegmentRfc.blk sack.val[j.val]) = true := by
      unfold TcpSegmentRfc.blk
      rw [← TcpLayerTopRowSackNative.block_valid hU hUM hspan sack.val[j.val].left
        sack.val[j.val].right, ← hleftv, ← hrightv]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨a, b, c⟩
      · rintro ⟨a, b, c⟩
        exact ⟨⟨a, b⟩, c⟩
    rw [arrive.Conn.ingest_sack_blocks_loop] at h
    simp only [hlt, ↓reduceIte, hblock, bind_ok, hleft, hright] at h
    by_cases valid : ((left > sending.una) && (left < right)) && (right <= sending.max)
    · have bounds := valid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
      have hUl : sending.una.val < left.val := bounds.1.1
      have hle : left.val < right.val := bounds.1.2
      have hends := TcpLayerTopRowSackNative.block_ends hU sack.val[j.val].left
        sack.val[j.val].right
        ⟨by rw [← hleftv]; exact hUl, by rw [← hleftv, ← hrightv]; exact hle⟩
      have hspec := hvalid_iff.mp valid
      simp only [valid, ↓reduceIte] at h
      obtain ⟨⟨r1, cv1, l1⟩, hin, h⟩ := bind_ok_inv h
      obtain ⟨⟨r2, isNew⟩, -, hin⟩ := bind_ok_inv hin
      simp only [uncurry_apply_pair] at hin
      obtain ⟨⟨b, r3⟩, -, hin⟩ := bind_ok_inv hin
      simp only [uncurry_apply_pair] at hin
      have e := ok_inj hin
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp only [uncurry_apply_pair, hnext, bind_ok] at h
      obtain ⟨hs, hc⟩ := ih j' _ _ _ s' runs' covered' learned' (by omega) (by omega) h
      refine ⟨hs, fun c => ?_⟩
      rw [hdrop, List.map_cons, List.filter_cons_of_pos hspec]
      rcases hc c with now | ⟨blk, hb, b1, b2⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at now
        rcases now with old | ⟨l1, l2⟩
        · exact Or.inl old
        · have l1' : left.val ≤ last.val := l1
          have l2' : last.val < right.val := l2
          refine Or.inr ⟨TcpSegmentRfc.blk sack.val[j.val], List.mem_cons_self, ?_, ?_⟩
          · show sending.una.val +
                seqOff sending.una.val (UInt32.ofNat sack.val[j.val].left.val) ≤ last.val
            rw [← hends.1, ← hleftv]; exact l1'
          · show last.val < sending.una.val +
                seqOff sending.una.val (UInt32.ofNat sack.val[j.val].right.val)
            rw [← hends.2, ← hrightv]; exact l2'
      · exact Or.inr ⟨blk, List.mem_cons_of_mem _ hb, b1, b2⟩
    · have hspec : ¬ specValid sending.una.val sending.max.val
          (TcpSegmentRfc.blk sack.val[j.val]) = true := fun h => valid (hvalid_iff.mpr h)
      simp only [valid, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hnext] at h
      obtain ⟨hs, hc⟩ := ih j' _ _ _ s' runs' covered' learned' (by omega) (by omega) h
      refine ⟨hs, fun c => ?_⟩
      rw [hdrop, List.map_cons, List.filter_cons_of_neg hspec]
      exact hc c

/-- **`ingest_sack_blocks` with its reason.** The step keeps the send state, the congestion
state, the pending resend, the clock and every round field but the send count. The count is
kept, or it is zero on a row in fast recovery and either the repair is by SACK and the clock
is at or past `ep_round_until`, or the clock is at or past `ep_min_until` and one of the
option's blocks that the spec finds valid against SND.UNA and SND.MAX holds the round's last
send. -/
theorem ingest_sack_blocks_reason (x d : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (inspect : Bool) {learned : Bool}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack sack_len inspect = ok (learned, d))
    (hlen : sack_len.val ≤ 4)
    (hU : 4294967296 ≤ x.send.una.val) (hulim : x.send.una.val < seq.LIMIT.val)
    (hUM : x.send.una.val ≤ x.send.max.val)
    (hspan : x.send.max.val - x.send.una.val < 2147483648) :
    d.incarnation.send = x.incarnation.send ∧
      d.incarnation.congestion = x.incarnation.congestion ∧
      d.incarnation.resend = x.incarnation.resend ∧ d.now = x.now ∧
      d.incarnation.send_cold = { x.incarnation.send_cold with
        ep_seg_sent := d.incarnation.send_cold.ep_seg_sent } ∧
      (d.incarnation.send_cold.ep_seg_sent = x.incarnation.send_cold.ep_seg_sent ∨
        (d.incarnation.send_cold.ep_seg_sent = 0#u64 ∧
          x.incarnation.congestion.recovery = .Fast ∧
          ((x.incarnation.congestion.repair = .Sack ∧
              x.incarnation.send_cold.ep_round_until.val < seq.FAR.val ∧
              x.incarnation.send_cold.ep_round_until.val ≤ x.now.val) ∨
            (x.incarnation.send_cold.ep_min_until.val ≤ x.now.val ∧
              ∃ blk ∈ ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
                  (specValid x.send.una.val x.send.max.val),
                x.send.una.val + seqOff x.send.una.val blk.left ≤
                    x.incarnation.send_cold.ep_last_seq.val ∧
                  x.incarnation.send_cold.ep_last_seq.val <
                    x.send.una.val + seqOff x.send.una.val blk.right)))) := by
  have hfour : (4#usize).val = 4 := rfl
  have hcv : (UScalar.cast UScalarTy.Usize sack_len).val = sack_len.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have hb : sack_len.val < 256 := sack_len.hBounds
    rcases System.Platform.numBits_eq with hn | hn <;>
      simp only [UScalarTy.numBits, hn, Nat.reducePow] <;> omega
  unfold arrive.Conn.ingest_sack_blocks at h
  simp only [lift, bind_ok] at h
  obtain ⟨limit, hlimitRes, h⟩ := bind_ok_inv h
  have hlimv : limit.val = sack_len.val := by
    split at hlimitRes
    · rw [← ok_inj hlimitRes]; exact hcv
    · rename_i hgt
      exfalso
      apply hgt
      show (UScalar.cast UScalarTy.Usize sack_len).val ≤ (4#usize).val
      rw [hcv, hfour]
      exact hlen
  have h0 : (0#usize).val = 0 := rfl
  obtain ⟨⟨s1, r1, cv, lr⟩, hloop, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hs1, hcov⟩ := ingest_loop_covered x.incarnation.send sack inspect limit
    x.incarnation.send_cold.ep_last_seq (by omega) hU hulim hUM hspan
    limit.val 0#usize x.sacked false false s1 r1 cv lr (by rw [h0]; simp) (Nat.zero_le _) hloop
  subst hs1
  obtain ⟨⟨rc, b⟩, hrb, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hrc : rc = x.incarnation.congestion.recovery ∧
      (b = true → x.incarnation.congestion.recovery = .Fast) := by
    cases hr : x.incarnation.congestion.recovery <;> rw [hr] at hrb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> exact ⟨rfl, by simp⟩
  obtain ⟨rfl, hfast⟩ := hrc
  obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
  obtain ⟨self2, hself2, h⟩ := bind_ok_inv h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM self1 _ hself2
  split at hself1
  · rename_i hb
    obtain ⟨shape, reason⟩ := ep_round_check_reason iR iM eR eM hself1
    rw [shape]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    rcases reason with kept | ⟨zero, ⟨cov, late⟩ | ⟨sackRepair, late⟩⟩
    · exact Or.inl kept
    · refine Or.inr ⟨zero, hfast hb, Or.inr ⟨late, ?_⟩⟩
      rcases hcov cov with f | found
      · cases f
      · rw [← hlimv]
        simpa only [h0, List.drop_zero] using found
    · exact Or.inr ⟨zero, hfast hb, Or.inl ⟨sackRepair, late⟩⟩
  · rw [← ok_inj hself1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩

end Native

/-! ## The covering reasons on the log -/

section Log

variable {Message : Type}

private theorem outstanding_between (st : SndState) (U N Y : Nat)
    (hiss : st.iss.isSome = true) (hU : st.una = UInt32.ofNat U) (hN : st.nxt = UInt32.ofNat N)
    (hle : U ≤ Y) (hlt : Y < N) (hspan : N - U < 4294967296) :
    outstanding st (UInt32.ofNat Y) = true := by
  unfold outstanding
  rw [Bool.and_eq_true]
  refine ⟨hiss, ?_⟩
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq, hU, hN, UInt32.toNat_sub]
  simp only [UInt32.toNat_ofNat', Nat.reducePow]
  omega

/-- **A cumulative ACK past a position covers it.** A processed ACK that takes SND.UNA from
`U` to `U'`, past the outstanding position `L`, covers `L` as `recoveryAckCovers` reads it. -/
theorem recoveryAckCovers_of_ack {a : Agreed} {tr : List (Entry Message)} {x : Rx}
    {U M U' L : Nat}
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna : (sndState a (proj tr)).una = UInt32.ofNat U)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (huna' : (sndState a (proj tr ++ [.received x])).una = UInt32.ofNat U')
    (hUL : U ≤ L) (hLM : L < M) (hLU' : L < U') (hU'M : U' ≤ M)
    (hspan : M - U < 2147483648) :
    recoveryAckCovers a tr x (UInt32.ofNat L) = true := by
  have hout := outstanding_between _ U M L hiss huna hnxt hUL hLM (by omega)
  have hlt : lt32 (UInt32.ofNat L) (UInt32.ofNat U') = true := by
    rw [TcpProtoSpec.SendStream.lt32_iff, UInt32.toNat_sub, TcpLayerArrive.ofNat32,
      TcpLayerArrive.ofNat32]
    simp only [Nat.reducePow]
    omega
  unfold recoveryAckCovers
  simp only [hact, hack, hout, huna', hlt, beq_self_eq_true, Bool.and_self, Bool.true_or]

/-- **A SACK block over a position covers it.** On a SACK connection, a processed ACK at or
below SND.NXT whose option carries a block the spec finds valid against SND.UNA `U` and
SND.NXT `M`, and whose span from `U` holds the outstanding position `L`, covers `L` as
`recoveryAckCovers` reads it. -/
theorem recoveryAckCovers_of_block {a : Agreed} {tr : List (Entry Message)} {x : Rx}
    {U M L : Nat} {blk : SackBlock}
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna : (sndState a (proj tr)).una = UInt32.ofNat U)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (hsack : sackAgreed (proj tr) = true)
    (hackle : le32 x.seg.header.ack (UInt32.ofNat M) = true)
    (hUL : U ≤ L) (hLM : L < M) (hspan : M - U < 2147483648)
    (hmem : blk ∈ x.seg.sackValues.flatten.filter (specValid U M))
    (h1 : U + seqOff U blk.left ≤ L) (h2 : L < U + seqOff U blk.right) :
    recoveryAckCovers a tr x (UInt32.ofNat L) = true := by
  have hout := outstanding_between _ U M L hiss huna hnxt hUL hLM (by omega)
  obtain ⟨hin, hv⟩ := List.mem_filter.mp hmem
  have hv' := hv
  simp only [specValid, Bool.and_eq_true] at hv'
  obtain ⟨⟨⟨v1, -⟩, -⟩, v4⟩ := hv'
  have hholds : blk.holds (UInt32.ofNat L) = true := by
    simp only [specValid, Bool.and_eq_true, TcpProtoSpec.SendStream.lt32_iff,
      TcpProtoSpec.SendStream.le32_iff, UInt32.toNat_sub, TcpLayerArrive.ofNat32] at hv
    rw [TcpLayerTopRowSackMerge.seqOff_eq] at h1 h2
    unfold SackBlock.holds
    rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq, UInt32.toNat_sub,
      TcpLayerArrive.ofNat32]
    have hl : blk.left.toNat < 4294967296 := blk.left.toBitVec.isLt
    have hr : blk.right.toNat < 4294967296 := blk.right.toBitVec.isLt
    simp only [Nat.reducePow] at hv ⊢
    omega
  have hany : (x.seg.sackValues.flatten.any fun b =>
      lt32 (UInt32.ofNat U) b.left && le32 b.right (UInt32.ofNat M) &&
        b.holds (UInt32.ofNat L)) = true := by
    rw [List.any_eq_true]
    exact ⟨blk, hin, by simp only [v1, v4, hholds, Bool.and_self]⟩
  unfold recoveryAckCovers
  simp only [hact, hack, hout, huna, hnxt, hsack, hackle, hany, beq_self_eq_true, Bool.and_self,
    Bool.or_true]

end Log

end TcpLayerTopRoundIngest
