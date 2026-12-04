import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList

/-! # TcpLayerTopTimersRowEmitResidualCongCount: the round across one logged send

`cong_sync`'s round conjuncts (`RoundLast`, `RoundSync`) after one `.sent` entry, from the
native round step: a send with sequence space in fast recovery counts one more segment and
becomes the round's last send. The premises are the round's budget gate (a send the round
counts goes only below the budget) and that no send whose round is still open occupies a
position the send raised SND.MAX over. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

section CongCount

variable {a : Agreed} {tr : List (Entry Msg)}

theorem roundCount_snoc (e : Entry Msg) (i : Nat) :
    roundCount a (tr ++ [e]) i = roundCount a tr i +
      (if (decide (i ≤ tr.length) && episodeDataSend a (tr ++ [e]) tr.length &&
          !partialAckResend a (tr ++ [e]) tr.length) = true then 1 else 0) := by
  unfold roundCount
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.length_append]
  congr 1
  · congr 1
    apply List.filter_congr
    intro k hk
    have hk' := List.mem_range.mp hk
    rw [episodeDataSend_append_lt hk', partialAckResend_append_lt hk']
  · simp only [List.filter_cons, List.filter_nil]
    split <;> simp_all

theorem roundCount_of_length_le {i : Nat} (h : tr.length ≤ i) : roundCount a tr i = 0 := by
  unfold roundCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro k hk
  have := List.mem_range.mp hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and]
  intro hik
  omega

theorem episodeDataSend_snoc_sent (s : Tx) (n : SendMore) :
    episodeDataSend a (tr ++ [.sent s n]) tr.length =
      (streamSend a (proj tr) s.seg && decide (0 < s.seg.segLen) &&
        (lossEpisode a tr).1.isSome) := by
  unfold episodeDataSend
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    List.take_left' rfl]

/-- **The round conjuncts across one send.** -/
theorem round_part_after_send {s : Tx} {n : SendMore} {ep : LossEpisode}
    {una max max' sent sent' budget lastSeq lastSeq' seq : Nat}
    (hep : (lossEpisode a tr).1 = some ep)
    (h1 : sent > 0 → lastSeq < max ∧ RoundLast a tr lastSeq)
    (h2 : RoundSync a tr ep una max sent budget)
    (hmax : max ≤ max')
    (hseq : s.seg.header.seq = UInt32.ofNat seq)
    (hseq_lt : 0 < s.seg.segLen → seq < max')
    (hstream : 0 < s.seg.segLen → streamSend a (proj tr) s.seg = true)
    (hcount : 0 < s.seg.segLen → sent ≤ sent' ∧ (sent < budget → sent' = sent + 1) ∧
      lastSeq' = seq)
    (hkeep : ¬ 0 < s.seg.segLen → sent' = sent ∧ lastSeq' = lastSeq)
    (hgate : episodeDataSend a (tr ++ [.sent s n]) tr.length = true →
      partialAckResend a (tr ++ [.sent s n]) tr.length = false → sent < budget)
    (hwrap : ∀ i z m, i < tr.length → tr[i]? = some (.sent z m) →
      streamSend a (proj (tr.take i)) z.seg = true →
      (lossEpisode a (tr.take i)).1 = some ep →
      (∀ k, i ≤ k → k ≤ tr.length → (lossEpisode a (tr.take k)).1.isSome = true) →
      RoundOpen a tr i →
      ∀ y, max ≤ y → y < max' → occupies z.seg (UInt32.ofNat y) = false) :
    (sent' > 0 → lastSeq' < max' ∧ RoundLast a (tr ++ [.sent s n]) lastSeq') ∧
      RoundSync a (tr ++ [.sent s n]) ep una max' sent' budget := by
  have hds : episodeDataSend a (tr ++ [.sent s n]) tr.length =
      (streamSend a (proj tr) s.seg && decide (0 < s.seg.segLen) &&
        (lossEpisode a tr).1.isSome) := episodeDataSend_snoc_sent s n
  have hepS : (lossEpisode a tr).1.isSome = true := by rw [hep]; rfl
  refine ⟨fun hpos => ?_, ?_⟩
  · by_cases hlen : 0 < s.seg.segLen
    · obtain ⟨-, -, hls⟩ := hcount hlen
      refine ⟨by rw [hls]; exact hseq_lt hlen, tr.length, s, n, by simp, by simp,
        by rw [hds, hstream hlen, hepS]; simp [hlen], fun k hk hk2 => ?_,
        by rw [hls]; exact hseq⟩
      simp only [List.length_append, List.length_singleton] at hk2
      omega
    · obtain ⟨hs, hls⟩ := hkeep hlen
      rw [hs] at hpos
      obtain ⟨hlt, hlast⟩ := h1 hpos
      rw [hls]
      refine ⟨by omega, hlast.append_quiet fun k hk => ?_⟩
      by_cases hk' : k = tr.length
      · subst hk'
        rw [hds]; simp [hlen]
      · unfold episodeDataSend
        rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)]
  · intro i z m hi hget hss hepi hcont hocc hopen
    simp only [List.length_append, List.length_singleton] at hi
    rw [roundCount_snoc]
    by_cases hil : i < tr.length
    · rw [List.getElem?_append_left hil] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hil)] at hss hepi
      have hcont' := RoundSync.cont_of_append hcont
      have hopen' : RoundOpen a tr i := hopen.of_append
      obtain ⟨y, hy1, hy2, hy3⟩ := hocc
      have hy : y < max := by
        by_contra hge
        have := hwrap i z m hil hget hss hepi hcont' hopen' y (by omega) hy2
        rw [hy3] at this; cases this
      obtain ⟨c1, c2⟩ := h2 i z m hil hget hss hepi hcont' ⟨y, hy1, hy, hy3⟩ hopen'
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        have hlt := hgate hc.1.2 hc.2
        have hlen : 0 < s.seg.segLen := by
          have := hc.1.2; rw [hds] at this
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1.2
        have := (hcount hlen).2.1 hlt
        omega
      · by_cases hlen : 0 < s.seg.segLen
        · have := (hcount hlen).1; omega
        · have := (hkeep hlen).1; omega
    · have hieq : i = tr.length := by omega
      subst hieq
      rw [roundCount_of_length_le (Nat.le_refl _)]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        have hlt := hgate hc.1.2 hc.2
        have hlen : 0 < s.seg.segLen := by
          have := hc.1.2; rw [hds] at this
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1.2
        have := (hcount hlen).2.1 hlt
        omega
      · omega

/-- A segment with sequence space that starts at or past SND.UNA (when it carries text) and
at or below SND.MAX is not a keep-alive form: it is a stream send. -/
theorem streamSend_of_span {a : Agreed} {p : List Event} {seg : Segment} {una max seqN : Nat}
    (hu : (sndState a p).una = UInt32.ofNat una) (hn : (sndState a p).nxt = UInt32.ofNat max)
    (hum : una ≤ max) (hspan : max - una < 4294967296)
    (hrst : seg.header.flags.rst = false)
    (hseq : seg.header.seq = UInt32.ofNat seqN) (hle : seqN ≤ max)
    (hge : 0 < seg.data.length → una ≤ seqN)
    (hlen : 0 < seg.segLen) : streamSend a p seg = true := by
  unfold streamSend
  rw [hrst]
  cases hk : keepAliveForm (sndState a p) seg
  · rfl
  · exfalso
    unfold keepAliveForm at hk
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, heq⟩, -⟩, hsyn⟩, hfin⟩, -⟩, -⟩, hs⟩, -⟩ := hk
    have hdl : 0 < seg.data.length := by
      unfold Segment.segLen at hlen; rw [hsyn, hfin] at hlen; simpa using hlen
    have h1 := hge hdl
    rw [hu, hn] at heq
    have heqv := congrArg UInt32.toNat heq
    simp only [UInt32.toNat_ofNat'] at heqv
    have hum' : una = max := by omega
    subst hum'
    have hsn : seqN = una := by omega
    subst hsn
    rw [hseq, hn] at hs
    generalize UInt32.ofNat seqN = x at hs
    have h2 := congrArg UInt32.toNat hs
    rw [UInt32.toNat_sub] at h2
    have := x.toNat_lt
    simp only [UInt32.toNat_one] at h2
    omega

end CongCount

end TcpLayerTopTimersRowEmitResidual
