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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Close.Arrive.Tw.Spec.ArriveTextTwSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopCloseArriveTwClassify: the rejected-segment branch -/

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

variable {M Bf Rn Rw Ow : Type}

theorem tw_branch_rej
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hmiss_f : twMiss c1 seg = false)
    (hrej : twPawsBool c1 seg = true ∨ twInWin row segSpec = false)
    (hno_zw : twPawsBool c1 seg = false → ¬ (twRcvWnd row = 0 ∧ segSpec.header.flags.syn = false ∧
      segSpec.header.seq = twRcvNxt row ∧ segSpec.header.flags.urg = true))
    (h1_paws : twPawsBool c1 seg = true → c2 = { c1 with owes := true, incarnation.ack_owed := true })
    (h1_oob : twPawsBool c1 seg = false →
      arrive.Conn.time_wait_again
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { c1 with owes := true, incarnation.ack_owed := true } seg.flags seg.seq seg.text = ok c2) :
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec := by
  obtain ⟨hnr_core, hnr_mw, hnr_ch, hnr_tsr, hnr_tsra, hnr_ece, hnr_ow, hnr_ao,
    hnr_tim, hnr_twf, hnr_kaa, hnr_uta⟩ :
      TwCoreEq c1 c1 ∧ c1.send.max_window = c1.send.max_window ∧ c1.challenge = c1.challenge ∧
      c1.ts_recent = c1.ts_recent ∧ c1.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at ∧
      c1.ecn.ece_owed = c1.ecn.ece_owed ∧ c1.owes = c1.owes ∧ c1.ack_owed = c1.ack_owed ∧
      c1.timers = c1.timers ∧ c1.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
      c1.keep_alive_at = c1.keep_alive_at ∧ c1.user_timeout_at = c1.user_timeout_at :=
    ⟨TwCoreEq.refl c1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  cases hpaws : twPawsBool c1 seg
  · -- CASE 1c: `pawsBool = false, inWin = false, rst = false` → `.replyAck` + `time_wait_again`
    have hinw_f : twInWin row segSpec = false := hrej.elim (fun h => by rw [hpaws] at h; cases h) id
    have htw_ag := h1_oob hpaws
    set nr1 : conn.Conn Bf Rn := { c1 with owes := true, incarnation.ack_owed := true }
    have hnr1_core : TwCoreEq c1 nr1 := hnr_core.with_owes_ack true true
    have hnr_rx_lim : nr1.recv.next.val < seq.LIMIT.val := by rw [hnr1_core.recv]; exact env.hc1_rxl
    obtain ⟨c2_t, htw_t, hfires_t, hfires_f⟩ := time_wait_again_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      nr1 seg.flags seg.seq seg.text hnr_rx_lim env.htext_le
    rw [htw_ag] at htw_t; obtain rfl := Result.ok_injective htw_t
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) := by
      unfold ActionOk
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, reduceCtorEq, false_and, false_or, ↓reduceIte, twVerd, hmiss_f, twVerdW, hpaws, hinw_f]
      refine Or.inr ?_
      have hno_urg : ¬ (twRcvWnd row = 0 ∧ segSpec.header.flags.syn = false ∧
          segSpec.header.seq = twRcvNxt row ∧ segSpec.header.flags.urg = true) := hno_zw hpaws
      simp only [hno_urg, ↓reduceIte]
      exact Or.inl trivial
    have hnr1_st : nr1.state = conn.State.TimeWait := hnr1_core.state.trans env.hc1_st
    have hnr1_rfin : nr1.recv.fin = true := by rw [hnr1_core.recv]; exact env.hc1_rfin
    have hnr1_rnext : nr1.recv.next = row.recv.next := by rw [hnr1_core.recv, env.hc1_pres.recv]
    have hfires_iff : (nr1.state = conn.State.TimeWait ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = true ∧
        ((seg.flags &&& arrive.SYN) != 0#u8) = false ∧
        nr1.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq nr1.recv.next seg.seq = ok lifted ∧
          lifted.val + seg.text.val + 1 = nr1.recv.next.val) ↔
        restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) = true := by
      unfold restartsTimeWait
      dsimp only [twMkRx, twRcvNxt, Rx.seg, dgArrival, twVerd, twVerdW]
      rw [hmiss_f, hpaws, hinw_f, hrst_s, env.hpf_eq, env.hfl_fin, env.hfl_syn, hnr1_st, hnr1_rfin, hnr1_rnext]
      have hv_ne : (PawsVerdict.outsideWindow != PawsVerdict.rejectSendAck) = true := rfl
      have ha_eq : (RxAction.replyAck == RxAction.replyAck) = true := rfl
      have ha_np : (RxAction.replyAck == RxAction.process) = false := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hv_ne, ha_eq, ha_np, Bool.not_false, Bool.and_true,
        Bool.false_or, Bool.true_and, beq_iff_eq, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true']
      have hseq_tn : segSpec.header.seq.toNat = seg.seq.val := by
        rw [env.hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using seg.seq.hBounds)]
      constructor
      · rintro ⟨_, hf, hs, _, lifted, hlift, hsum⟩
        refine ⟨hf, hs, ?_⟩
        symm
        exact (finSeqOf_eq_prev_iff_lifted env.hB env.hrx_lim (by rw [env.hfl_fin, hf]) (by rw [env.hfl_syn, hs])
          (by have := env.htxt_s; have := env.htext_le; omega) hseq_tn env.htxt_s.symm hlift).mp hsum
      · rintro ⟨hf, hs, heq⟩
        obtain ⟨lifted, hlift, _⟩ := ok_of_spec (lift_seq_spec row.recv.next seg.seq (by
          have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          have := env.hrx_lim; omega))
        exact ⟨trivial, hf, hs, trivial, lifted, hlift,
          (finSeqOf_eq_prev_iff_lifted env.hB env.hrx_lim (by rw [env.hfl_fin, hf]) (by rw [env.hfl_syn, hs])
            (by have := env.htxt_s; have := env.htext_le; omega) hseq_tn env.htxt_s.symm hlift).mpr heq.symm⟩
    refine env.hfinish_stay .replyAck (Or.inr (Or.inl rfl)) (Or.inr (by decide)) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
    by_cases hfir : nr1.state = conn.State.TimeWait ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = true ∧
        ((seg.flags &&& arrive.SYN) != 0#u8) = false ∧
        nr1.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq nr1.recv.next seg.seq = ok lifted ∧
          lifted.val + seg.text.val + 1 = nr1.recv.next.val
    · obtain ⟨tm, hc2_eq, htm1, htm2, htm3, htm4, htm5, htm6⟩ := hfires_t hfir
      have hnr1_now : nr1.now = now1 := hnr1_core.now.trans env.hc1_pres.now
      rw [hnr1_now] at htm5
      have hrtw_t : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) = true :=
        hfires_iff.mp hfir
      obtain ⟨htw_ex', hwk'⟩ := env.htw_restarted .replyAck tm (Or.inr (by decide)) hrtw_t
        htm1 htm2 htm3 htm4 htm5 htm6
      subst hc2_eq
      have hcore := hnr1_core.with_tw_again hnr1_st tm (decide (nr1.now.val + 2 * mslMs = seq.FAR.val))
      exact env.hmk_stay .replyAck hcore
        (by rw [env.hmw_non_proc .replyAck (by decide)]; exact (congrArg (fun x => x.val) hnr_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
        (by dsimp only [nr1]; rw [hnr_mw, env.hc1_pres.send]; exact env.hmaxw_le)
        (by dsimp only [nr1]; rw [hnr_ch, env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
        (by simp only [nr1, hnr_ece])
        (fun hce hece => by dsimp only [nr1]; rw [hnr_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc .replyAck (by decide) hce hece)
        (fun hst tc htc => by
          have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hcore.agreed, env.hc1_pres.agreed] at hst; exact hst
          have h := env.hts_unchanged .replyAck (by decide) hst0 tc htc
          dsimp only [nr1]; rw [hnr_tsr, hnr_tsra, hnr_core.last_ack_sent, hnr_core.now,
            env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
        (fun _ => rfl) (env.howed_of_owes_true .replyAck rfl) (fun _ => rfl)
        (Or.inr htm1) (Or.inr ⟨htm2, rfl, rfl⟩) (Or.inr htm3)
        (by dsimp only; rw [hnr1_now]; exact htw_ex') ⟨htm4, rfl, rfl⟩ hwk'
        (by decide) (fun _ => rfl)
        (Or.inl env.hc1_pres.challenge)
    · have hc2_eq : c2 = nr1 := hfires_f hfir
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) = false :=
        Bool.eq_false_iff.mpr (fun h => hfir (hfires_iff.mpr h))
      subst hc2_eq
      exact env.hmk_stay .replyAck hnr1_core
        (by rw [env.hmw_non_proc .replyAck (by decide)]; exact (congrArg (fun x => x.val) hnr_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
        (by dsimp only [nr1]; rw [hnr_mw, env.hc1_pres.send]; exact env.hmaxw_le)
        (by dsimp only [nr1]; rw [hnr_ch, env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
        (by simp only [nr1, hnr_ece])
        (fun hce hece => by dsimp only [nr1]; rw [hnr_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc .replyAck (by decide) hce hece)
        (fun hst tc htc => by
          have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hnr1_core.agreed, env.hc1_pres.agreed] at hst; exact hst
          have h := env.hts_unchanged .replyAck (by decide) hst0 tc htc
          dsimp only [nr1]; rw [hnr_tsr, hnr_tsra, hnr_core.last_ack_sent, hnr_core.now,
            env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
        (fun _ => rfl) (env.howed_of_owes_true .replyAck rfl) (fun _ => rfl)
        (Or.inl (congrArg conn.Timers.retransmit hnr_tim))
        (Or.inl (congrArg conn.Timers.ack hnr_tim))
        (Or.inl (congrArg conn.Timers.persist hnr_tim))
        (by dsimp only [nr1]; rw [hnr_tim, hnr_twf]; exact env.htw_unchanged .replyAck (Or.inr (by decide)) hrtw_f)
        ⟨by dsimp only [nr1]; rw [hnr_tim]; exact env.hc1_idle.1,
         by dsimp only [nr1]; rw [hnr_kaa]; exact env.hc1_idle.2.1,
         by dsimp only [nr1]; rw [hnr_uta]; exact env.hc1_idle.2.2.1⟩
        (by dsimp only [nr1]; rw [hnr_tim]; exact env.hc1_step.wake_eq)
        (by decide) (fun _ => rfl)
        (Or.inl env.hc1_pres.challenge)
  · -- CASE 1b: `pawsBool = true, rst = false` → `.replyAck`
    have hc2_eq : c2 = { c1 with owes := true, incarnation.ack_owed := true } := h1_paws hpaws
    have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) := by
      unfold ActionOk
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, twVerd, hmiss_f, twVerdW, hpaws]
      exact Or.inr (by simp)
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .replyAck) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, twVerd, twVerdW]; rw [hmiss_f, hpaws]; simp
    refine env.hfinish_stay .replyAck (Or.inr (Or.inl rfl)) (Or.inr (by decide)) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
    subst hc2_eq
    exact env.hmk_stay .replyAck (hnr_core.with_owes_ack true true)
      (by rw [env.hmw_non_proc .replyAck (by decide)]; exact (congrArg (fun x => x.val) hnr_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
      (by dsimp only; rw [hnr_mw, env.hc1_pres.send]; exact env.hmaxw_le)
      (by dsimp only; rw [hnr_ch, env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
      (by simp only [hnr_ece])
      (fun hce hece => by dsimp only; rw [hnr_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc .replyAck (by decide) hce hece)
      (fun hst tc htc => by
        have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hnr_core.agreed, env.hc1_pres.agreed] at hst; exact hst
        have h := env.hts_unchanged .replyAck (by decide) hst0 tc htc
        dsimp only; rw [hnr_tsr, hnr_tsra, hnr_core.last_ack_sent, hnr_core.now,
          env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
      (fun _ => rfl) (env.howed_of_owes_true .replyAck rfl) (fun _ => rfl)
      (Or.inl (congrArg conn.Timers.retransmit hnr_tim))
      (Or.inl (congrArg conn.Timers.ack hnr_tim))
      (Or.inl (congrArg conn.Timers.persist hnr_tim))
      (by dsimp only; rw [hnr_tim, hnr_twf]; exact env.htw_unchanged .replyAck (Or.inr (by decide)) hrtw_f)
      ⟨by dsimp only; rw [hnr_tim]; exact env.hc1_idle.1,
       by dsimp only; rw [hnr_kaa]; exact env.hc1_idle.2.1,
       by dsimp only; rw [hnr_uta]; exact env.hc1_idle.2.2.1⟩
      (by dsimp only; rw [hnr_tim]; exact env.hc1_step.wake_eq)
      (by decide) (fun _ => rfl)
      (Or.inl env.hc1_pres.challenge)

end TcpLayerTopCloseArriveTwClassify
