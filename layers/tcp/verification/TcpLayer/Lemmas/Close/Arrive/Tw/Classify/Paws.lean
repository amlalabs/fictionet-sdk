import TcpProtoSpec.Progress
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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArriveTwClassify: the PAWS verdict and the CE reduction -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

variable {offers : Bool}

theorem tw_paws_rxEff {Bf Rn : Type}
    {row c1 : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (hps_some : (peerSyn inc.proto).isSome = true)
    (hts_ok_stamps : tsOkNow inc.agreed inc.proto =
      (match row.agreed.stamps with | .On => true | .Off => false))
    (hc1_pres : TwPreserved row c1 now1)
    (hnow_le : row.now.val ≤ now1.val)
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hstmp_s : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (hfl_rst : segSpec.header.flags.rst = ((seg.flags &&& arrive.RST) != 0#u8))
    (hseq_s : segSpec.header.seq = UInt32.ofNat seg.seq.val)
    (hts_sync : row.agreed.stamps = conn.Stamps.On →
      ∀ tc0, tsState inc.agreed inc.proto = some tc0 →
        tc0.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc0.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc0.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc0.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val))
    (h2g : TwPre2GHyp row inc seg segSpec)
    (act : RxAction) :
    (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)).1 = twVerdW row c1 seg segSpec ∧
    (row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) = some tc →
        match seg.stamps with
        | none =>
          tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
          tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
        | some (v, _) =>
          if ((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
          then
            tc.st.tsRecent = UInt32.ofNat v.val ∧
            tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
            tc.lastRecordMs = now1.val ∧
            tc.st.tsRecentValid = true
          else
            tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
            tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
            tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
            (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) := by
  have hps_none : (peerSyn inc.proto).isNone = false := by
    cases h : peerSyn inc.proto <;> simp [h] at hps_some ⊢
  have htsStep_eq : tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) =
      (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)).2 := by
    unfold tsState; rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  cases hst : row.agreed.stamps with
  | Off =>
    have hpaws_f : twPawsBool c1 seg = false := by
      dsimp only [twPawsBool]; rw [hc1_pres.agreed, hst]; split <;> rfl
    have hts_f : tsOkNow inc.agreed inc.proto = false := by rw [hts_ok_stamps, hst]
    refine ⟨?_, fun h => by cases h⟩
    unfold rxEffect; rw [hps_none]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases tsState inc.agreed inc.proto <;> simp [hts_f, twVerdW, hpaws_f, twMkRx] <;> rfl
  | On =>
    have hts_t : tsOkNow inc.agreed inc.proto = true := by rw [hts_ok_stamps, hst]
    obtain ⟨tc0, htc0⟩ : ∃ tc0, tsState inc.agreed inc.proto = some tc0 := by
      have h := h2g.ts_isSome hst
      cases h0 : tsState inc.agreed inc.proto with
      | none => rw [h0] at h; cases h
      | some tc0 => exact ⟨tc0, rfl⟩
    obtain ⟨htc_r, htc_las, htc_lr, htc_inv⟩ := hts_sync hst tc0 htc0
    have htsVal_eq : twTsVal inc segSpec = seg.stamps.map (fun p => UInt32.ofNat p.1.val) := by
      dsimp only [twTsVal]; rw [hts_t]; simp only [↓reduceIte]
      exact tsValues_head_eq hrep hstmp_s
    have hlt_le : ∀ a b : UInt32, lt32 a b = true → le32 b a = false := by
      intro a b hlt
      cases hl : le32 b a
      · rfl
      · exfalso
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at hlt
        unfold TcpProtoSpec.Before.lt32 at hlt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        unfold le32 at hl
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at hl
        unfold TcpProtoSpec.Before.lt32 at hl
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hl
        rcases hl with heq | hl
        · rw [heq, UInt32.sub_self, UInt32.toNat_zero] at hlt; omega
        · have h1 := a.toNat_lt
          have h2 := b.toNat_lt
          rw [UInt32.toNat_sub] at hlt hl; omega
    obtain ⟨st1, hst1⟩ : ∃ st1 : TsState, st1 =
        (if twInv row seg segSpec now1 then { tc0.st with tsRecentValid := false } else tc0.st) := ⟨_, rfl⟩
    obtain ⟨recd, hrecd⟩ : ∃ recd : Bool, recd =
        ((act == .process) && !segSpec.header.flags.syn && segSpec.header.flags.ack &&
          pawsRecords st1 segSpec (twTsVal inc segSpec) (twInWin row segSpec)) := ⟨_, rfl⟩
    have hrx_unfold : rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto
          (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) =
        ((paws st1 segSpec (twTsVal inc segSpec) (twInWin row segSpec)).1,
         some { st := if recd then (paws st1 segSpec (twTsVal inc segSpec) (twInWin row segSpec)).2 else st1,
                lastSegmentMs := now1.val,
                lastRecordMs := if recd then now1.val else tc0.lastRecordMs }) := by
      subst hst1 hrecd
      unfold rxEffect
      rw [hps_none, htc0, hts_t, h2g.paws_enabled]
      rfl
    have hst1_r : st1.tsRecent = UInt32.ofNat row.ts_recent.val := by
      rw [hst1]; split <;> exact htc_r
    have hst1_las : st1.lastAckSent = UInt32.ofNat row.last_ack_sent.val := by
      rw [hst1]; split <;> exact htc_las
    have hst1_inv : st1.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val := by
      rw [hst1]; split
      · next hinv =>
        intro _
        dsimp only [twInv] at hinv; rw [hst] at hinv
        split at hinv
        · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hinv
          exact hinv.2
        · cases hinv
      · intro hv; have := htc_inv hv; omega
    have hst1_valid : ((seg.flags &&& arrive.RST) != 0#u8) = false → seg.stamps.isSome = true →
        tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val → st1.tsRecentValid = false := by
      intro hrst hsome hidle
      have hinv : twInv row seg segSpec now1 = true := by
        dsimp only [twInv]; rw [hst]
        cases hsp : seg.stamps with
        | none => rw [hsp] at hsome; cases hsome
        | some _ => simp [hfl_rst, hrst, hidle]
      rw [hst1, hinv]; rfl
    have hpaws_c1 : twPawsBool c1 seg =
        if ((seg.flags &&& arrive.RST) != 0#u8) then false
        else match seg.stamps with
          | some (v, _) => lt32 (UInt32.ofNat v.val) (UInt32.ofNat row.ts_recent.val) &&
              decide (now1.val - row.recv_cold.ts_recent_at.val ≤ tsIdleLimitMs)
          | none => false := by
      dsimp only [twPawsBool]
      rw [hc1_pres.agreed, hst, hc1_pres.now, hc1_pres.recv_cold, hc1_pres.ts_recent]
      cases seg.stamps <;> rfl
    rw [htsStep_eq, hrx_unfold]
    refine ⟨?_, fun _ tc htc => ?_⟩
    · -- the verdict
      dsimp only
      unfold twVerdW paws
      rw [hpaws_c1, hfl_rst]
      cases hrst : ((seg.flags &&& arrive.RST) != 0#u8)
      · cases hsp : seg.stamps with
        | none =>
          have htsV : twTsVal inc segSpec = none := by rw [htsVal_eq, hsp]; rfl
          simp only [htsV, Bool.false_eq_true, ↓reduceIte]
        | some pr =>
          rcases pr with ⟨v, echo⟩
          have htsV : twTsVal inc segSpec = some (UInt32.ofNat v.val) := by rw [htsVal_eq, hsp]; rfl
          simp only [htsV, hst1_r, Bool.false_eq_true, ↓reduceIte]
          by_cases hidle : tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val
          · have hv := hst1_valid hrst (by rw [hsp]; rfl) hidle
            have hnle : decide (now1.val - row.recv_cold.ts_recent_at.val ≤ tsIdleLimitMs) = false :=
              decide_eq_false (by omega)
            simp only [hv, hnle, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            cases twInWin row segSpec
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split <;> rfl
          · have hv : st1.tsRecentValid = true := by
              cases h : st1.tsRecentValid
              · exact absurd (hst1_inv h) hidle
              · rfl
            have hle : decide (now1.val - row.recv_cold.ts_recent_at.val ≤ tsIdleLimitMs) = true :=
              decide_eq_true (by omega)
            simp only [hv, hle, Bool.true_and, Bool.and_true]
            cases lt32 (UInt32.ofNat v.val) (UInt32.ofNat row.ts_recent.val) <;>
              cases twInWin row segSpec
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split <;> rfl
            · simp only [↓reduceIte]
            · simp only [↓reduceIte]
      · simp only [Bool.false_eq_true, ↓reduceIte]
    · -- the timestamp state
      obtain rfl := Option.some.inj htc
      dsimp only
      have hrec_t : recd = true →
          ((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
            segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
            ∃ v echo, seg.stamps = some (v, echo) ∧
              (st1.tsRecentValid = false ∨ le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true) ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true := by
        intro hr
        rw [hrecd] at hr
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hr
        obtain ⟨⟨⟨hact, hsyn⟩, hack⟩, hpr⟩ := hr
        unfold pawsRecords at hpr
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hpr
        obtain ⟨hrst_s, hpr⟩ := hpr
        have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := by rw [← hfl_rst]; exact hrst_s
        cases hsp : seg.stamps with
        | none =>
          have htsV : twTsVal inc segSpec = none := by rw [htsVal_eq, hsp]; rfl
          rw [htsV] at hpr; cases hpr
        | some pr =>
          rcases pr with ⟨v, echo⟩
          have htsV : twTsVal inc segSpec = some (UInt32.ofNat v.val) := by rw [htsVal_eq, hsp]; rfl
          rw [htsV] at hpr
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hpr
          obtain ⟨⟨hval, hinw⟩, hle⟩ := hpr
          refine ⟨hrst, hact, hsyn, hack, v, echo, rfl, ?_, hinw, ?_⟩
          · rw [hst1_r] at hval; exact hval
          · rw [← hseq_s, ← hst1_las]; exact hle
      have hrec_f : recd = false → ¬ (((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
            segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
            ∃ v echo, seg.stamps = some (v, echo) ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val) ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true) := by
        rintro hr ⟨hrst, hact, hsyn, hack, v, echo, hsp, hts, hinw, hle⟩
        have htsV : twTsVal inc segSpec = some (UInt32.ofNat v.val) := by rw [htsVal_eq, hsp]; rfl
        rw [hrecd] at hr
        unfold pawsRecords at hr
        rw [htsV] at hr
        rcases hts with h | h
        · simp [hst1_r, h, hinw, hst1_las, hseq_s, hle, hact, hsyn, hack, hfl_rst, hrst] at hr
        · simp [hst1_valid hrst (by rw [hsp]; rfl) h, hinw, hst1_las, hseq_s, hle, hact, hsyn, hack,
            hfl_rst, hrst] at hr
      have hpr2 : recd = true → ∀ v echo, seg.stamps = some (v, echo) →
          (paws st1 segSpec (twTsVal inc segSpec) (twInWin row segSpec)).2 =
            { st1 with tsRecent := UInt32.ofNat v.val, tsRecentValid := true } := by
        intro hr v echo hsp
        obtain ⟨hrst, -, -, -, v', echo', hsp', hval, hinw, hle⟩ := hrec_t hr
        rw [hsp] at hsp'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp')
        have htsV : twTsVal inc segSpec = some (UInt32.ofNat v.val) := by rw [htsVal_eq, hsp]; rfl
        have hrst_s : segSpec.header.flags.rst = false := by rw [hfl_rst, hrst]
        unfold paws
        rw [htsV, hrst_s, hinw]
        have hnrej : (st1.tsRecentValid && lt32 (UInt32.ofNat v.val) st1.tsRecent) = false := by
          rcases hval with h | h
          · rw [h]; rfl
          · rw [hst1_r]
            cases hl : lt32 (UInt32.ofNat v.val) (UInt32.ofNat row.ts_recent.val)
            · simp
            · rw [hlt_le _ _ hl] at h; cases h
        have hcond : ((!st1.tsRecentValid || le32 st1.tsRecent (UInt32.ofNat v.val)) &&
            le32 segSpec.header.seq st1.lastAckSent) = true := by
          rw [hst1_r, hst1_las, hseq_s, hle]
          rcases hval with h | h
          · rw [h]; rfl
          · rw [h]; simp
        simp only [hnrej, hcond, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      cases hsp : seg.stamps with
      | none =>
        have hr : recd = false := by
          cases h : recd
          · rfl
          · obtain ⟨-, -, -, -, v, echo, hsp', -⟩ := hrec_t h; rw [hsp] at hsp'; cases hsp'
        simp only [hr, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hst1_r, hst1_las, htc_lr, hst1_inv⟩
      | some pr =>
        rcases pr with ⟨v, echo⟩
        dsimp only
        cases hr : recd
        · have hnc := hrec_f hr
          have hnot : ¬ (((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) :=
            fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => hnc ⟨h1, h2, h3, h4, v, echo, hsp, h7, h5, h6⟩
          simp only [hnot, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hst1_r, hst1_las, htc_lr, hst1_inv⟩
        · obtain ⟨h1, h2, h3, h4, v', echo', hsp', hval, h5, h6⟩ := hrec_t hr
          rw [hsp] at hsp'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp')
          have h7 : le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
              tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val :=
            hval.elim (fun h => Or.inr (hst1_inv h)) Or.inl
          have hyes : ((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val) := ⟨h1, h2, h3, h4, h5, h6, h7⟩
          rw [hpr2 hr v echo hsp]
          simp only [hyes, and_self, ↓reduceIte, hst1_las, and_true]

/-- `arrive_open_with` on a row that does not discard the segment is `arrive_open_general_with` with
the SACK blocks and CE bit it passes on; a CE mark on an ECN row is passed on. -/
theorem tw_reduce_ce {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ce twOffers : Bool)
    (ordinary : TcpLayerTier1.timeWaitDonorDiscards c seg twOffers = false)
    (hp3 : c.state ≠ conn.State.Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (hns : c.state ≠ conn.State.SynReceived) :
    ∃ (sk : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (skl : U8) (ce' : Bool),
      arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ce twOffers =
        arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sk skl ce' ∧
      (ce = true → c.agreed.ecn = conn.Ecn.On → ce' = true) ∧ (ce' = true → ce = true) := by
  have hred := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec iR iM eR eM
    c decoded seg bytes ce twOffers
    ordinary hp3 hns
  dsimp only at hred
  refine ⟨_, _, _, hred, fun hce hecn => ?_, fun hce' => ?_⟩
  · simp [hce, hecn]
  · revert hce'; split <;> simp

end TcpLayerTopCloseArriveTwClassify
