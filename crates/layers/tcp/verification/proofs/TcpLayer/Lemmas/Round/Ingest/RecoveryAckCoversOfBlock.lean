import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants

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

open TcpLayerTopAckStageGate (ep_round_check_reason ep_round_ack_reason)

/-- **`ingest_sack_blocks` with its reason.** The step keeps the send state but SND.NXT, the congestion
state, the pending resend, the clock and every round field but the send count. The count is
kept, or it is zero on a row in fast recovery and either the repair is by SACK and the clock
is at or past `ep_round_until`, or the clock is at or past `ep_min_until` and one of the
option's blocks that the spec finds valid against SND.UNA and SND.MAX holds the round's last
send. -/
theorem ingest_sack_blocks_reason (x d : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (inspect : Bool) (newUna : U64) {learned : Bool}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack sack_len inspect newUna = ok (learned, d))
    (hlen : sack_len.val ≤ 4)
    (hU : 4294967296 ≤ x.send.una.val) (hulim : x.send.una.val < seq.LIMIT.val)
    (hUM : x.send.una.val ≤ x.send.max.val)
    (hspan : x.send.max.val - x.send.una.val < 2147483648) :
    d.incarnation.send = { x.incarnation.send with next := d.incarnation.send.next } ∧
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
  obtain ⟨-, fold, skip, refresh⟩ := (TcpEffect.ingest_sack_blocks_effect iR iM eR eM x sack sack_len inspect newUna _).mp h
  rename_i pruned r covered moved
  obtain ⟨_⟩ := (TcpEffect.skip_sacked_effect iR iM eR eM _ _).mp skip
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
  have over := fun yes => (TcpLayerTopRowSackNative.ingest_fold_covered fold hU hulim
    (by rw [TcpEffect.greater_val]; exact Nat.le_max_left _ _) hUM hspan yes).resolve_left Bool.false_ne_true
  rw [TcpEffect.ingestSackLimit_val hlen] at over
  by_cases fast : x.incarnation.congestion.recovery = .Fast
  · have round : arrive.Conn.ep_round_check iR iM eR eM { x with sacked := r } covered =
        ok (TcpEffect.ingestSackRound x r covered) := by
      rw [TcpEffect.ingestSackRound_fast r covered fast, TcpEffect.ep_round_check_eq]
    obtain ⟨shape, reason⟩ := ep_round_check_reason iR iM eR eM round
    refine ⟨?_, ?_, ?_, ?_, ?_, reason.imp_right fun ⟨zero, why⟩ => ⟨zero, fast,
      why.symm.imp_right fun ⟨covers, late⟩ => ⟨late, over covers⟩⟩⟩ <;> rw [shape]
  · rw [TcpEffect.ingestSackRound_not_fast r covered fast]
    exact ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl⟩

end Native

section Log

variable {Message : Type}

/-! ## The covering reasons on the log -/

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
