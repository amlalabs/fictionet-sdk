import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveTextNoDataSpec
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwSpec

/-! # Phase 3 (close): pure RFC helpers and total Aeneas `*_spec` lemmas for non-reopen `TIME-WAIT` arrivals

1. Pure RFC helpers:
   * `receiveState_isSome_iff_peerSyn_of_valid`: under `ValidTraceUntimed`,
     `(receiveState a p).isSome = (peerSyn p).isSome`.
   * `peerFinSeq_eq_next_sub_one`: once `rs.finDone = true`, `peerFinSeq a p = some (rs.next - 1)`.
   * `acceptable_false_of_finSeq_eq_prev`: a FIN with `finSeqOf seg = rcvNxt - 1` is never acceptable.
   * `finSeqOf_eq_prev_iff_lifted`: connects `time_wait_again`'s `lifted + text + 1 = recv.next`
     with `finSeqOf seg = UInt32.ofNat recv.next.val - 1`.
   * `lift_seq_le_lastAckSent_iff_le32`: aligns Rust's `lift_seq recv.next seg.seq ≤ last_ack_sent`
     with `TcpProtoSpec.le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat last_ack_sent.val)` on
     acceptable segments.
   * `ackAction_tw_iff`: aligns `arrive_ack`'s `ack < low || ack > max` check in `TimeWait`
     (`una = max`) with `TcpProtoSpec.ackAction true false`.
2. Total Aeneas `*_spec` lemmas for non-reopen `TimeWait` arrivals:
   * `owe_challenge_ack_spec`, `paws_rejects_fields_spec`, `paws_rejects_spec`,
     `arrive_text_tw_spec`. The arrival itself runs through
     `TcpLayerTopCloseArriveSyncSpec` (`arrive_open_with_reduce_spec`,
     `arrive_open_general_with_sync_spec`, `arrive_reset_sync_spec`, `note_timestamp_spec`).
-/

/-! ## Section 1: Pure RFC helpers -/

/-- A FIN whose sequence position equals `rcvNxt - 1` is never acceptable under Table 6. -/
theorem acceptable_false_of_finSeq_eq_prev {seg : Segment} {rcvNxt : UInt32} {w : Nat}
    (hf : seg.header.flags.fin = true) (hsyn : seg.header.flags.syn = false)
    (hdata : seg.data.length ≤ 65535) (hw : w ≤ 1073741824)
    (heq : finSeqOf seg = rcvNxt - 1) :
    acceptable rcvNxt w seg = false := by
  have hlen : seg.segLen = seg.data.length + 1 := by
    unfold Segment.segLen; simp [hsyn, hf]
  have hlen_ne : seg.segLen ≠ 0 := by omega
  have hfin_seq : finSeqOf seg = seg.header.seq + UInt32.ofNat seg.data.length := by
    unfold finSeqOf; rw [hlen]; simp
  have hsz : UInt32.size = 4294967296 := rfl
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hseq_lt : seg.header.seq.toNat < 4294967296 := seg.header.seq.toNat_lt
  have hrn_lt : rcvNxt.toNat < 4294967296 := rcvNxt.toNat_lt
  have hend_eq : seg.header.seq + UInt32.ofNat seg.segLen - 1 = rcvNxt - 1 := by
    rw [← heq, hfin_seq, hlen]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega), h1]
    omega
  unfold acceptable
  simp only [hlen_ne, ↓reduceIte]
  by_cases hw0 : w = 0
  · simp [hw0]
  · simp only [hw0, ↓reduceIte, TcpLayerAcceptable.inRange32_eq, hend_eq, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, Nat.not_lt]
    have hprev_tn : (rcvNxt - 1).toNat = (rcvNxt.toNat + 4294967295) % 4294967296 := by
      rw [UInt32.toNat_sub, h1]; omega
    have hfin_tn : (seg.header.seq + UInt32.ofNat seg.data.length).toNat =
        (seg.header.seq.toNat + seg.data.length) % 4294967296 := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
    have heq_tn : (seg.header.seq.toNat + seg.data.length) % 4294967296 =
        (rcvNxt.toNat + 4294967295) % 4294967296 := by
      rw [← hfin_tn, ← hprev_tn, ← hfin_seq, heq]
    constructor
    · omega
    · rw [hprev_tn]; omega

/-- Equivalence between `time_wait_again`'s lifted FIN check (`lifted + text + 1 = next`)
and `restartsTimeWait`'s wire FIN check (`finSeqOf seg = UInt32.ofNat next.val - 1`). -/
theorem finSeqOf_eq_prev_iff_lifted {seg : Segment} {next lifted : U64} {sg_seq : U32} {text : Usize}
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < seq.LIMIT.val)
    (hf : seg.header.flags.fin = true) (hsyn : seg.header.flags.syn = false)
    (hdata : seg.data.length ≤ 65535)
    (hseq : seg.header.seq.toNat = sg_seq.val) (htext : seg.data.length = text.val)
    (hlift : seq.lift_seq next sg_seq = ok lifted) :
    lifted.val + text.val + 1 = next.val ↔ finSeqOf seg = UInt32.ofNat next.val - 1 := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hsz : UInt32.size = 4294967296 := rfl
  obtain ⟨l', hl', hlv⟩ := ok_of_spec (lift_seq_spec next sg_seq (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_seq.val < 4294967296 := by scalar_tac
  have hfin_seq : finSeqOf seg = seg.header.seq + UInt32.ofNat seg.data.length := by
    unfold finSeqOf Segment.segLen; simp [hsyn, hf]
  have hfin_tn : (finSeqOf seg).toNat = (sg_seq.val + text.val) % 4294967296 := by
    rw [hfin_seq, UInt32.toNat_add, hseq, htext, UInt32.toNat_ofNat_of_lt' (by omega)]
  have hprev_tn : (UInt32.ofNat next.val - 1).toNat = (next.val % 4294967296 + 4294967295) % 4294967296 := by
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hn : (UInt32.ofNat next.val).toNat = next.val % 4294967296 := by simp
    rw [UInt32.toNat_sub, hn, h1]; omega
  rw [hlv]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  constructor
  · intro heq
    apply UInt32.toNat_inj.mp
    rw [hfin_tn, hprev_tn]
    split at heq <;> omega
  · intro heq
    have htn := congrArg UInt32.toNat heq
    rw [hfin_tn, hprev_tn] at htn
    split <;> omega

/-- On an acceptable segment (with `las ≤ next` and `next + w - las ≤ 2^30`),
`lift_seq next seg.seq ≤ last_ack_sent` is identical to `le32 seg.seq (UInt32.ofNat las)`. -/
theorem lift_seq_le_lastAckSent_iff_le32 {seg : Segment} {next las pos : U64} {sg_seq : U32} {w : Nat}
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < seq.LIMIT.val)
    (hW : w ≤ 1073741824) (hL : seg.segLen ≤ 65537)
    (hLas1 : las.val ≤ next.val) (hLas2 : next.val + w - las.val ≤ 1073741824)
    (hAcc : acceptable (UInt32.ofNat next.val) w seg = true)
    (hseq : seg.header.seq.toNat = sg_seq.val)
    (hlift : seq.lift_seq next sg_seq = ok pos) :
    decide (pos.val ≤ las.val) = le32 seg.header.seq (UInt32.ofNat las.val) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨l', hl', hlv⟩ := ok_of_spec (lift_seq_spec next sg_seq (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_seq.val < 4294967296 := by scalar_tac
  have hlayer := TcpLayerAcceptable.layerOk_eq next.val w sg_seq.val seg.segLen
    hB hsg_lt hW (by omega) seg hseq rfl
  rw [hAcc] at hlayer
  have hpos_bounds : next.val - 65537 ≤ pos.val ∧ pos.val ≤ next.val + w := by
    rw [hlv]
    unfold TcpLayerAcceptable.layerOk at hlayer
    by_cases hL0 : seg.segLen = 0
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp [hW0] at hlayer
      · simp only [hW0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hlayer
        rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hpos_mod : pos.val % 4294967296 = sg_seq.val := by
    rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have hsub_tn : (UInt32.ofNat las.val - seg.header.seq).toNat =
      (las.val % 4294967296 + 4294967296 - sg_seq.val) % 4294967296 := by
    have h1 : (UInt32.ofNat las.val).toNat = las.val % 4294967296 := by simp
    rw [UInt32.toNat_sub, h1, hseq]; omega
  by_cases hle : pos.val ≤ las.val
  · rw [decide_eq_true hle]
    symm; rw [le32_iff_sub_lt, hsub_tn]
    omega
  · rw [decide_eq_false hle]
    symm
    cases h : le32 seg.header.seq (UInt32.ofNat las.val)
    · rfl
    · exfalso
      have hlt := (le32_iff_sub_lt _ _).mp h
      rw [hsub_tn] at hlt
      omega

/-- Exact alignment between `arrive_ack`'s RFC 5961 §5.2 window check in `TimeWait` (`una = max`)
and `TcpProtoSpec.ackAction true false`. -/
theorem ackAction_tw_iff {una maxW ack : U64} {sg_ack : U32} {s_ack : UInt32}
    (hU : 4294967296 ≤ una.val) (hU2 : una.val < seq.LIMIT.val)
    (hM : maxW.val < 1073741824)
    (hack : s_ack.toNat = sg_ack.val)
    (hlift : seq.lift_seq una sg_ack = ok ack) :
    ackAction true false (UInt32.ofNat una.val) (UInt32.ofNat una.val) maxW.val s_ack =
      if (ack.val < una.val - maxW.val ∨ ack.val > una.val) then .replyAck else .process := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hsz : UInt32.size = 4294967296 := rfl
  obtain ⟨l', hl', hlv⟩ := ok_of_spec (lift_seq_spec una sg_ack (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_ack.val < 4294967296 := by scalar_tac
  have huna_tn : (UInt32.ofNat una.val).toNat = una.val % 4294967296 := by simp
  have hlow_tn : (UInt32.ofNat una.val - UInt32.ofNat maxW.val).toNat =
      (una.val % 4294967296 + 4294967296 - maxW.val) % 4294967296 := by
    rw [UInt32.toNat_sub, huna_tn, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hsub1_tn : (s_ack - (UInt32.ofNat una.val - UInt32.ofNat maxW.val)).toNat =
      (sg_ack.val + 4294967296 - (una.val % 4294967296 + 4294967296 - maxW.val) % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, hack, hlow_tn]; omega
  have hsub2_tn : (UInt32.ofNat una.val - s_ack).toNat =
      (una.val % 4294967296 + 4294967296 - sg_ack.val) % 4294967296 := by
    rw [UInt32.toNat_sub, huna_tn, hack]; omega
  have hle_iff : (le32 (UInt32.ofNat una.val - UInt32.ofNat maxW.val) s_ack = true ∧
      le32 s_ack (UInt32.ofNat una.val) = true) ↔
      ¬ (ack.val < una.val - maxW.val ∨ ack.val > una.val) := by
    rw [le32_iff_sub_lt, le32_iff_sub_lt, hsub1_tn, hsub2_tn, hlv]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  unfold ackAction
  by_cases hbad : ack.val < una.val - maxW.val ∨ ack.val > una.val
  · simp only [hbad, ↓reduceIte]
    have hnot : ¬ (le32 (UInt32.ofNat una.val - UInt32.ofNat maxW.val) s_ack = true ∧
        le32 s_ack (UInt32.ofNat una.val) = true) := fun h => hle_iff.mp h hbad
    simp [hnot]
  · simp only [hbad, ↓reduceIte]
    have hok := hle_iff.mpr hbad
    simp [hok.1, hok.2]

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem arrive_text_tw_spec (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.incarnation.state = conn.State.TimeWait) (hrfin : c.incarnation.recv.fin = true)
    (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = true →
        ∃ tm : conn.Timers,
          c' = { c with
            incarnation.state := conn.State.TimeWait
            changed := true
            incarnation.ack_owed := true
            incarnation.timers := tm
            incarnation.keep_alive_at := seq.FAR
            incarnation.user_timeout_at := seq.FAR
            incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
          tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
          tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
          tm.wake = tm.time_wait) ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = false → c' = c) := by
  obtain ⟨c', h, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_text_no_data_spec iR iM eR eM
    c seg bytes (Or.inr (Or.inr (Or.inr hstate))) hrfin hrx_lim
  exact ⟨c', h, fun hfin => (hon hfin).1 hstate, hoff⟩

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveTwSpec.arrive_text_tw_spec

end TcpLayerTopCloseArriveTwSpec
