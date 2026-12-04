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
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Close.Arrive.Tw.Spec.ArriveTextTwSpec
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArriveTwClassify: the ACK branch on Timestamps and the Timestamps of a non-processed segment -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

theorem tw_branch_ack_ts {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' cX cTs : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hsyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hack_f : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (hx_ag : cX.agreed = c1.agreed) (hx_recv : cX.recv = c1.recv)
    (hx_tsr : cX.ts_recent = c1.ts_recent) (hx_rc : cX.recv_cold = c1.recv_cold)
    (hx_las : cX.last_ack_sent = c1.last_ack_sent) (hx_now : cX.now = c1.now)
    (hts_spec :
      if twInWin row segSpec && (match cX.agreed.stamps with | .On => true | .Off => false) then
        arrive.Conn.note_timestamp
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          cX seg = ok cTs
      else cTs = cX) :
    TwTsSummary row c1 cX cTs now1 inc dg net bytes seg segSpec rs := by
  have hsyn_s : segSpec.header.flags.syn = false := by rw [env.hfl_syn, hsyn_f]
  have hack_s : segSpec.header.flags.ack = true := by rw [env.hfl_ack, hack_f]
  have hx_tsr_row : cX.ts_recent = row.ts_recent := hx_tsr.trans env.hc1_pres.ts_recent
  have hx_las_row : cX.last_ack_sent = row.last_ack_sent := hx_las.trans env.hc1_pres.last_ack_sent
  have hx_rc_row : cX.recv_cold = row.recv_cold := hx_rc.trans env.hc1_pres.recv_cold
  have hx_now1 : cX.now = now1 := hx_now.trans env.hc1_pres.now
  have hx_st_row : cX.agreed.stamps = row.agreed.stamps := by rw [hx_ag, env.hc1_pres.agreed]
  -- `cTs = cX` and the RFC leaves the timestamp pair as it was
  have hsame : cTs = cX →
      (row.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .process)]) = some tc →
          tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
          tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) →
      TwTsSummary row c1 cX cTs now1 inc dg net bytes seg segSpec rs := by
    intro hc hts
    subst hc
    refine ⟨TwCoreEq.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hon tc htc => ?_⟩
    rw [hx_tsr_row, hx_las_row, hx_rc_row, hx_now1]
    exact hts (hx_st_row ▸ hon) tc htc
  cases hst_x : cX.agreed.stamps with
  | Off =>
    rw [hst_x] at hts_spec
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hts_spec
    exact hsame hts_spec (fun h => by rw [← hx_st_row, hst_x] at h; cases h)
  | On =>
    have hst_row : row.agreed.stamps = conn.Stamps.On := by rw [← hx_st_row]; exact hst_x
    cases hinw : twInWin row segSpec
    · rw [hinw] at hts_spec
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hts_spec
      refine hsame hts_spec (fun _ tc htc => ?_)
      have h := (env.hpaws_rxEff .process).2 hst_row tc htc
      cases hsp : seg.stamps with
      | none => rw [hsp] at h; exact h
      | some pr =>
        rcases pr with ⟨v, echo⟩
        rw [hsp] at h
        simp only [hinw, Bool.false_eq_true, false_and, and_false, ↓reduceIte] at h
        exact h
    · rw [hinw, hst_x] at hts_spec
      simp only [Bool.and_self, ↓reduceIte] at hts_spec
      have hx_rxl : cX.recv.next.val < seq.LIMIT.val := by rw [hx_recv]; exact env.hc1_rxl
      obtain ⟨cTs', hnt, hnt_eq⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cX seg hx_rxl
      rw [hts_spec] at hnt; obtain rfl := Result.ok_injective hnt
      obtain ⟨tc0, htc0⟩ : ∃ tc0, tsState inc.agreed inc.proto = some tc0 := by
        have h := env.h2g.ts_isSome hst_row
        cases h0 : tsState inc.agreed inc.proto with
        | none => rw [h0] at h; cases h
        | some tc0 => exact ⟨tc0, rfl⟩
      obtain ⟨hlas_le, hedge_las⟩ := env.hts_las_sync hst_row tc0 htc0
      cases hsp : seg.stamps with
      | none =>
        rw [hsp] at hnt_eq
        refine hsame hnt_eq (fun _ tc htc => ?_)
        have h := (env.hpaws_rxEff .process).2 hst_row tc htc
        rw [hsp] at h; exact h
      | some pr =>
        rcases pr with ⟨v, echo⟩
        rw [hsp] at hnt_eq
        obtain ⟨pos, hlift, hcTs_eq⟩ := hnt_eq
        have hseq_tn : segSpec.header.seq.toNat = seg.seq.val := by
          rw [env.hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using seg.seq.hBounds)]
        have hL_le : segSpec.segLen ≤ 65537 := by
          rw [env.hsegLen_eq]
          have h1 : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
          have h2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
          have := env.htext_le; omega
        have hlift_row : seq.lift_seq row.recv.next seg.seq = ok pos := by
          rw [← env.hc1_pres.recv, ← hx_recv]; exact hlift
        have hle_eq : decide (pos.val ≤ row.last_ack_sent.val) =
            le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) := by
          rw [← env.hseq_s]
          have := env.hnxt_edge
          exact lift_seq_le_lastAckSent_iff_le32 env.hB env.hrx_lim env.hW_le hL_le hlas_le (by omega) hinw hseq_tn hlift_row
        have hupd_eq : (decide (pos.val ≤ cX.last_ack_sent.val) &&
            (TcpProtoSpec.le32 (UInt32.ofNat cX.ts_recent.val) (UInt32.ofNat v.val) ||
              decide (TcpProtoSpec.tsIdleLimitMs < cX.now.val - cX.recv_cold.ts_recent_at.val))) =
            (le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) &&
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) ||
                decide (tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val))) := by
          rw [hx_las_row, hx_tsr_row, hx_now1, hx_rc_row, hle_eq]
        rw [hupd_eq] at hcTs_eq
        have hcond_iff : (le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) &&
            (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) ||
              decide (tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val))) = true ↔
            (((seg.flags &&& arrive.RST) != 0#u8) = false ∧ RxAction.process = RxAction.process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hrst_f, hsyn_s, hack_s, hinw,
            true_and]
        cases hupd : (le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) &&
            (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) ||
              decide (tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)))
        · rw [hupd] at hcTs_eq
          simp only [Bool.false_eq_true, ↓reduceIte] at hcTs_eq
          refine hsame hcTs_eq (fun _ tc htc => ?_)
          have h := (env.hpaws_rxEff .process).2 hst_row tc htc
          rw [hsp] at h
          have hn : ¬ (((seg.flags &&& arrive.RST) != 0#u8) = false ∧ RxAction.process = RxAction.process ∧
              segSpec.header.flags.syn = false ∧ segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)) := by
            rw [← hcond_iff, hupd]; decide
          dsimp only at h
          split at h
          · next hc => exact absurd hc hn
          · exact h
        · rw [hupd] at hcTs_eq
          simp only [↓reduceIte] at hcTs_eq
          subst hcTs_eq
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ tc htc => ?_⟩
          have h := (env.hpaws_rxEff .process).2 hst_row tc htc
          rw [hsp] at h
          have hy := (hcond_iff.mp hupd)
          dsimp only at h
          split at h
          rotate_left
          · next hc => exact absurd hy hc
          dsimp only
          rw [hx_las_row, hx_now1]
          exact ⟨h.1, h.2.1, h.2.2.1, fun hv => by rw [h.2.2.2] at hv; cases hv⟩

/-- On an arrival whose action is not `.process` the RFC leaves the timestamp pair as it was. -/
theorem tw_ts_non_proc {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (act : RxAction) (hact : act ≠ .process) :
    row.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs act)]) = some tc →
      tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
      tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val) := by
  intro hst tc htc
  have h := (env.hpaws_rxEff act).2 hst tc htc
  cases hsp : seg.stamps with
  | none => rw [hsp] at h; exact h
  | some pr =>
    rcases pr with ⟨v, echo⟩
    rw [hsp] at h
    simp only [hact, false_and, and_false, ↓reduceIte] at h
    exact h

end TcpLayerTopCloseArriveTwClassify
