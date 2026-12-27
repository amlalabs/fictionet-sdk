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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.SentAcks.SentAcksSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopCloseArriveTwClassify: the RST branch -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

variable {offers : Bool}

private theorem rst_window_iff {base pos : U64} {s : U32} {W : Nat}
    (hB : 4294967296 ≤ base.val) (hlim : base.val < 2 ^ 62) (hW : W ≤ 1073741824)
    (hlift : seq.lift_seq base s = ok pos) (hne : pos ≠ base) :
    (base.val < pos.val ∧ pos.val < base.val + W) ↔
      rstInCurrentWindow 0 W ((UInt32.ofNat s.val - UInt32.ofNat base.val).toNat : Int) := by
  obtain ⟨p0, hp0, hp0v⟩ := ok_of_spec (lift_seq_spec base s hlim)
  rw [hlift] at hp0; obtain rfl := Result.ok_injective hp0
  have hs_lt : s.val < 4294967296 := s.hBounds
  have hne_v : pos.val ≠ base.val := fun h => hne (UScalar.eq_of_val_eq h)
  have hiw := TcpLayerAcceptable.in_win base.val W s.val hB hs_lt hW
  have hd : (UInt32.ofNat s.val - UInt32.ofNat base.val).toNat = TcpLayerAcceptable.dist base.val s.val := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    unfold TcpLayerAcceptable.dist; omega
  rw [hd]; unfold rstInCurrentWindow
  rw [hp0v] at hne_v ⊢
  constructor
  · rintro ⟨h1, h2⟩
    have := hiw.mp ⟨Nat.le_of_lt h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨_, h2⟩
    have := hiw.mpr (by omega)
    exact ⟨by omega, this.2⟩

variable {M Bf Rn Rw Ow : Type}

theorem tw_branch_rst
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv deviceMtu mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs offers)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (h2_rst : arrive.Conn.arrive_reset
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c1 seg.seq = ok c2) :
    TwBranchResult deviceMtu config key row c1 c' now1 inc dg net bytes segSpec offers := by
  have hrst_s : segSpec.header.flags.rst = true := by rw [env.hfl_rst, hrst_f]
  have hpaws_f : twPawsBool c1 seg = false := by dsimp only [twPawsBool]; rw [hrst_f]; rfl
  obtain ⟨hnr_core, hnr_mw, hnr_ch, hnr_tsr, hnr_tsra, hnr_ece, hnr_ow, hnr_ao,
    hnr_tim, hnr_twf, hnr_kaa, hnr_uta⟩ :
      TwCoreEq c1 c1 ∧ c1.send.max_window = c1.send.max_window ∧ c1.challenge = c1.challenge ∧
      c1.ts_recent = c1.ts_recent ∧ c1.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at ∧
      c1.ecn.ece_owed = c1.ecn.ece_owed ∧ c1.owes = c1.owes ∧ c1.ack_owed = c1.ack_owed ∧
      c1.timers = c1.timers ∧ c1.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
      c1.keep_alive_at = c1.keep_alive_at ∧ c1.user_timeout_at = c1.user_timeout_at :=
    ⟨TwCoreEq.refl c1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnr_st : c1.state = conn.State.TimeWait := env.hc1_st
  have hnr_rxl : c1.recv.next.val < seq.LIMIT.val := env.hc1_rxl
  have hnr_rnext : c1.recv.next = row.recv.next := by rw [env.hc1_pres.recv]
  have hnr_W : c1.recv.edge.val - c1.recv.next.val = row.recv.edge.val - row.recv.next.val := by
    rw [env.hc1_pres.recv]
  obtain ⟨pos, hpos, c2_r', har', hpos_eq, _, hpos_out⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c1 seg.seq (by
        change c1.state ≠ .SynReceived
        rw [hnr_st]
        exact conn.State.noConfusion) (congrArg TcpLayerReset.closeReport hnr_st) hnr_rxl (by rw [hnr_W]; exact env.hW_le)
  rw [h2_rst] at har'; obtain rfl := Result.ok_injective har'
  have hpos_row : seq.lift_seq row.recv.next seg.seq = ok pos := by rw [← hnr_rnext]; exact hpos
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hpos_iff : pos = c1.recv.next ↔ segSpec.header.seq = twRcvNxt row := by
    dsimp only [twRcvNxt]
    rw [hnr_rnext, env.hseq_s]
    have := env.hrx_lim
    exact lift_seq_eq_base_iff env.hB (by omega) hpos_row
  have hwin_iff : pos ≠ c1.recv.next →
      ((c1.recv.next.val < pos.val ∧ pos.val < c1.recv.next.val + (c1.recv.edge.val - c1.recv.next.val)) ↔
        rstInCurrentWindow 0 (twRcvWnd row) ((segSpec.header.seq - twRcvNxt row).toNat : Int)) := by
    intro hne
    rw [hnr_W, hnr_rnext]
    dsimp only [twRcvWnd, twRcvNxt]
    rw [env.hseq_s]
    have := env.hrx_lim
    exact rst_window_iff env.hB (by omega) env.hW_le hpos_row (by rw [← hnr_rnext]; exact hne)
  have hverd_ne : ∀ v, twVerd row c1 seg segSpec = v → v ≠ .rejectSendAck ∧ v ≠ .dropMissingTs := by
    intro v hv; rw [← hv]; dsimp only [twVerd, twVerdW]
    cases twInWin row segSpec <;> simp [hpaws_f]
  by_cases hseq_eq : pos = c1.recv.next
  · -- CASE 2a-i: exact-seq `<RST>` → `.reset` + `TwResetRel`
    obtain ⟨cm_r, hc2r_eq, hdef0, hsound_r⟩ := hpos_eq hseq_eq
    have hc'_eq : c' = c2 := env.hce_f
    have hseq_exact : segSpec.header.seq = twRcvNxt row := hpos_iff.mp hseq_eq
    have hact_ok : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .reset) := by
      unfold ActionOk
      rw [env.hrst_echo_acc .reset]
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, reduceCtorEq, false_and, ↓reduceIte]
      refine Or.inr ?_
      obtain ⟨hv1, hv2⟩ := hverd_ne _ rfl
      simp only [hv1, hv2, ↓reduceIte, tcpLocalConfigOf, true_and]
      unfold SyncedActionOk
      have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hph_nsr, hrst_s, ne_eq, hseq_exact,
        relistens, not_true_eq_false, and_false, Bool.false_and, Bool.false_eq_true, reduceCtorEq,
        false_and, true_and, and_true, ↓reduceIte]
    have hnr_reset : c1.reset = conn.Reset.None := hnr_core.reset.trans env.hc1_reset
    refine ⟨twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .reset, rfl, rfl, rfl, Or.inr (fun h => by cases h),
      env.hmk_recvOk .reset (Or.inr (fun h => by cases h)) (fun h => by cases h) hact_ok,
      agreedOk_snoc_tw_settled (Or.inr (fun h => by cases h)) env.h2g.crossing_settled env.hAg0,
      ⟨rs, env.hrs, rfl, env.hrs_fd⟩,
      twMkRx_policy_read row c1 now1 inc dg net bytes seg segSpec rs offers .reset,
      Or.inr ⟨rfl, ?_⟩⟩
    rw [hc'_eq, hc2r_eq]
    exact
      { state := rfl,
        now := hnr_core.now.trans env.hc1_pres.now,
        generation := hnr_core.generation.trans env.hc1_pres.generation,
        owes := by rw [hnr_reset]; rfl,
        reset := hnr_reset,
        timers := rfl,
        cold_def0 := hdef0,
        cold_sound := by rw [← hc2r_eq]; exact hsound_r,
        send_buf := by dsimp only; rw [hnr_core.send_buf, env.hc1_pres.send_buffer],
        recv_buf := hnr_core.recv_buffer.trans env.hc1_pres.recv_buffer,
        recv_fin := congrArg (·.fin) (hnr_core.recv.trans env.hc1_pres.recv),
        orphaned := hnr_core.orphaned.trans env.hc1_pres.orphaned,
        ended := by
          have una := hnr_core.send_una.trans (congrArg (·.una) env.hc1_pres.send)
          have iss := hnr_core.send_iss.trans (congrArg (·.iss) env.hc1_pres.send)
          unfold conn.Conn.send at una iss
          dsimp only
          unfold TcpLayerReset.endReason
          rw [una, iss],
        recv_early := by dsimp only; rw [hnr_core.early, env.hc1_pres.early],
        sacked := by dsimp only; rw [hnr_core.sacked, env.hc1_pres.sacked],
        recv_next := hnr_rnext,
        recv_edge := by rw [hnr_core.recv, env.hc1_pres.recv],
        send_fin := rfl,
        send_iss := hnr_core.send_iss.trans (congrArg (·.iss) env.hc1_pres.send),
        send_max := hnr_core.send_max.trans (congrArg (·.max) env.hc1_pres.send),
        send_cold := hnr_core.send_cold.trans env.hc1_pres.send_cold,
        ack_delay_ms := hnr_core.ack_delay_ms.trans env.hc1_pres.ack_delay_ms,
        challenge := hnr_ch.trans env.hc1_pres.challenge,
        settings := hnr_core.settings.trans env.hc1_pres.settings,
        keep_alive_ms := hnr_core.keep_alive_ms.trans env.hc1_pres.keep_alive_ms,
        user_timeout_ms := hnr_core.user_timeout_ms.trans env.hc1_pres.user_timeout_ms,
        idle := hnr_core.idle.trans env.hc1_pres.idle,
        keep_alive_at := rfl,
        user_timeout_at := rfl,
        keep_alive_owed := rfl,
        reopen_tw_far := rfl,
        rtt_config := hnr_core.rtt_config.trans env.hc1_pres.rtt_config,
        reports := by dsimp only; rw [hnr_core.reports, env.hc1_pres.reports]; rfl,
        retrans := congrArg (fun r : conn.RetransLimits => { r with first_handoff := .None })
          (hnr_core.retrans.trans env.hc1_pres.retrans),
        next_rtt_config := hnr_core.next_rtt_config.trans env.hc1_pres.next_rtt_config,
        flight := congrArg TcpEffect.flightCleared env.hc1_pres.flight }
  · by_cases hin : c1.recv.next.val < pos.val ∧ pos.val < c1.recv.next.val + (c1.recv.edge.val - c1.recv.next.val)
    swap
    · -- out-of-window `<RST>` → `.dropSilent`, row unchanged
      have hc2_eq : c2 = c1 := hpos_out hseq_eq hin
      have hne_seq : segSpec.header.seq ≠ twRcvNxt row := fun h => hseq_eq (hpos_iff.mpr h)
      have hrst_win_f : ¬ rstInCurrentWindow 0 (twRcvWnd row)
          ((segSpec.header.seq - twRcvNxt row).toNat : Int) := fun h => hin ((hwin_iff hseq_eq).mpr h)
      have hact_ok : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
          (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .dropSilent) := by
        unfold ActionOk
        rw [env.hrst_echo_acc .dropSilent]
        simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, reduceCtorEq, false_and, ↓reduceIte]
        refine Or.inr ?_
        obtain ⟨hv1, hv2⟩ := hverd_ne _ rfl
        simp only [hv1, hv2, ↓reduceIte, tcpLocalConfigOf, true_and]
        unfold SyncedActionOk
        rw [effectiveRcvWnd_eq_of_sentAcksBounded env.h2g.sentAcks_bounded]
        simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, Bool.true_and,
          Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true,
          ne_eq, hne_seq, hrst_win_f, not_false_eq_true, ↓reduceIte, and_self]
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .dropSilent) = false := by
        unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [hrst_s]; simp
      refine env.hfinish_stay .dropSilent (Or.inl rfl) (Or.inr (by decide)) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
      subst hc2_eq
      exact env.hmk_stay .dropSilent hnr_core
        (by rw [env.hmw_non_proc .dropSilent (by decide)]; exact (congrArg (fun x => x.val) hnr_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
        (by rw [hnr_mw, env.hc1_pres.send]; exact env.hmaxw_le)
        (by rw [hnr_ch, env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
        (by rw [hnr_ece])
        (fun hce on hece => by rw [hnr_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc .dropSilent (by decide) hce on hece)
        (fun hst tc htc => by
          have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hnr_core.agreed, env.hc1_pres.agreed] at hst; exact hst
          have h := env.hts_unchanged .dropSilent (by decide) hst0 tc htc
          rw [hnr_tsr, hnr_tsra, hnr_core.last_ack_sent, hnr_core.now,
            env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
        (fun h => hnr_ow.trans h)
        (env.howed_of_dropSilent (fun h => hnr_ow.trans (env.hc1_step.owes_mono h)) (by rw [hnr_core.cold_mask]; exact env.hc1_def))
        (fun h => hnr_ao.trans h)
        (Or.inl (congrArg conn.Timers.retransmit hnr_tim))
        (Or.inl (congrArg conn.Timers.ack hnr_tim))
        (Or.inl (congrArg conn.Timers.persist hnr_tim))
        (by rw [hnr_tim, hnr_twf]; exact env.htw_unchanged .dropSilent (Or.inr (by decide)) hrtw_f)
        ⟨by rw [hnr_tim]; exact env.hc1_idle.1,
         by rw [hnr_kaa]; exact env.hc1_idle.2.1,
         by rw [hnr_uta]; exact env.hc1_idle.2.2.1⟩
        (by rw [hnr_tim]; exact env.hc1_step.wake_eq)
        (by decide) (fun h => by cases h)
        (Or.inl env.hc1_pres.challenge)
        (fun rb k => by
          have hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
              (twMkRx row c2 now1 inc dg net bytes seg segSpec rs offers .dropSilent) = false := by
            unfold TcpProtoSpec.invalidAckPaceEligible
            cases hre : rstEchoAccepted (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
                (twMkRx row c2 now1 inc dg net bytes seg segSpec rs offers .dropSilent)
            · simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, hre]
            · rw [effectiveRcvWnd_eq_of_sentAcksBounded env.h2g.sentAcks_bounded]
              simp [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, hre,
                hrst_win_f]
          rw [TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
          simp only [TcpProtoSpec.invalidAckAtStep, hel, Bool.false_eq_true, ↓reduceIte,
            env.hc1_pres.recv_cold]
          exact env.hinv_sync rb k)
    -- CASE 2a-ii: in-window non-exact `<RST>` → challenge ACK
    obtain ⟨challenged, run, sent, ch, frame, _, _, hch_le', available, hpaced, hunpaced⟩ :=
      TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c1
    have native := TcpLayerTopCloseArriveSyncSpec.arrive_reset_runs_challenge
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c1 seg.seq pos
      hnr_rxl (by rw [hnr_W]; exact env.hW_le) hpos hin
    rw [h2_rst, run, bind_ok, frame] at native
    have hc2_eq := Result.ok_injective native
    have hch_lim_eq : c2.settings.challenge_limit = c1.settings.challenge_limit := by
      rw [hc2_eq]
      split_ifs <;> rfl
    set invAt : U64 := if TcpEffect.invalidAckWithinPace c1 then c1.incarnation.recv_cold.invalid_ack_at else c1.now
    set c2_r : conn.Conn Bf Rn :=
      { c1 with incarnation := { c1.incarnation with
        ack_owed := if sent then true else c1.ack_owed,
        challenge := ch,
        recv_cold := { c1.incarnation.recv_cold with invalid_ack_at := invAt } } }
    have hc2r_eq : c2_r =
      { c1 with incarnation := { c1.incarnation with
        ack_owed := if sent then true else c1.ack_owed,
        challenge := ch,
        recv_cold := { c1.incarnation.recv_cold with invalid_ack_at := invAt } } } := rfl
    have hseq_ne : segSpec.header.seq ≠ twRcvNxt row := fun h => hseq_eq (hpos_iff.mpr h)
    set actCh : RxAction := if sent then .replyAck else .dropSilent
    have hact_in : actCh = .dropSilent ∨ actCh = .replyAck ∨ actCh = .process := by
      dsimp only [actCh]; cases sent <;> simp
    have hact_ne_proc : actCh ≠ .process := by dsimp only [actCh]; cases sent <;> decide
    have hrst_win_t : rstInCurrentWindow 0 (twRcvWnd row)
        ((segSpec.header.seq - twRcvNxt row).toNat : Int) := (hwin_iff hseq_eq).mp hin
    have hact_ok : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh) := by
      unfold ActionOk
      rw [env.hrst_echo_acc actCh]
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, reduceCtorEq, false_and, ↓reduceIte]
      refine Or.inr ?_
      obtain ⟨hv1, hv2⟩ := hverd_ne _ rfl
      simp only [hv1, hv2, ↓reduceIte, tcpLocalConfigOf, true_and]
      unfold SyncedActionOk ChallengeOk
      rw [effectiveRcvWnd_eq_of_sentAcksBounded env.h2g.sentAcks_bounded]
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, ne_eq, hseq_ne,
        Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and,
        and_false, and_true, ↓reduceIte, not_false_eq_true, and_self]
      cases sent <;>
        simp [actCh, twChallengeSuppressed, twReplyPaced, hrst_s, hseq_ne, hrst_win_t, ← available]
      all_goals exact hrst_win_t
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival]; rw [hrst_s]; simp
    have hch_bound : ch.count.val ≤ c1.settings.challenge_limit.val :=
      hch_le' (by
        change c1.challenge.count.val ≤ c1.settings.challenge_limit.val
        rw [env.hc1_pres.challenge, env.hc1_pres.settings]
        exact env.hch_le0)
    have hc2r_core : TwCoreEq c1 c2_r := by
      rw [hc2r_eq]
      exact hnr_core.with_challenge (if sent = true then true else c1.ack_owed) ch invAt
    have hc2_core_all : TwCoreEq c1 c2 ∧
        c2.send.max_window = c1.send.max_window ∧ c2.challenge = ch ∧
        c2.ts_recent = c1.ts_recent ∧ c2.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at ∧
        c2.ecn.ece_owed = c1.ecn.ece_owed ∧ c2.timers = c1.timers ∧
        c2.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
        c2.keep_alive_at = c1.keep_alive_at ∧ c2.user_timeout_at = c1.user_timeout_at ∧
        c2.incarnation.recv_cold.invalid_ack_at = invAt := by
      by_cases hao : c2_r.ack_owed = true
      · have hc2_is : c2 = { c2_r with owes := true } := by rw [hc2_eq]; simp only [hao, ↓reduceIte]
        rw [hc2_is]
        refine ⟨hc2r_core.with_owes true, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hc2_is : c2 = c2_r := by rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]
        rw [hc2_is]
        refine ⟨hc2r_core, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hc2_core, hc2_mw, hc2_ch, hc2_tsr, hc2_tsra, hc2_ece, hc2_tim, hc2_twf, hc2_kaa, hc2_uta, hc2_inv⟩ := hc2_core_all
    have hc2_owes_true_of_sent : sent = true → c2.owes = true := by
      intro hs
      have ha : c2_r.ack_owed = true := by
        show (if sent = true then true else c1.ack_owed) = true; simp only [hs, ↓reduceIte]
      rw [hc2_eq]; simp only [ha, ↓reduceIte]
    have hc2_owes_mono : c1.owes = true → c2.owes = true := by
      intro ho
      by_cases hao : c2_r.ack_owed = true
      · rw [hc2_eq]; simp only [hao, ↓reduceIte]
      · rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]; rw [hc2r_eq]
        exact hnr_ow.trans ho
    have hc2_ack_mono : c1.ack_owed = true → c2.ack_owed = true := by
      intro ha
      have hc2r_ao : c2_r.ack_owed = true := by
        rw [hc2r_eq]; dsimp only
        cases sent
        · exact hnr_ao.trans ha
        · rfl
      rw [hc2_eq]
      simp only [hc2r_ao, ↓reduceIte, conn.Conn.ack_owed]
    have hc2_owed_r : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh)]) ≠ [] →
        (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
        RowReadyOrDeferred c2 := by
      cases hs : sent
      · have hact_eq : actCh = .dropSilent := by simp [actCh, hs]
        rw [hact_eq]
        exact env.howed_of_dropSilent (fun h => hc2_owes_mono (env.hc1_step.owes_mono h))
          (by rw [hc2_core.cold_mask]; exact env.hc1_def)
      · exact env.howed_of_owes_true actCh (hc2_owes_true_of_sent hs)
    refine env.hfinish_stay actCh hact_in (Or.inr hact_ne_proc) (fun h => absurd h hact_ne_proc) hact_ok ?_ (fun h => absurd h hact_ne_proc)
    exact env.hmk_stay actCh hc2_core
      (by rw [env.hmw_non_proc actCh hact_ne_proc, hc2_mw, env.hc1_pres.send])
      (by rw [hc2_mw, env.hc1_pres.send]; exact env.hmaxw_le)
      (by rw [hc2_ch, hch_lim_eq]; exact hch_bound)
      hc2_ece
      (fun hce on hece => by rw [hc2_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actCh hact_ne_proc hce on hece)
      (fun hst tc htc => by
        have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hc2_core.agreed, env.hc1_pres.agreed] at hst; exact hst
        have h := env.hts_unchanged actCh hact_ne_proc hst0 tc htc
        rw [hc2_tsr, hc2_tsra, hc2_core.last_ack_sent, hc2_core.now,
          env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
      hc2_owes_mono hc2_owed_r hc2_ack_mono
      (Or.inl (congrArg conn.Timers.retransmit hc2_tim))
      (Or.inl (congrArg conn.Timers.ack hc2_tim))
      (Or.inl (congrArg conn.Timers.persist hc2_tim))
      (by rw [hc2_tim, hc2_twf]; exact env.htw_unchanged actCh (Or.inr hact_ne_proc) hrtw_f)
      ⟨by rw [hc2_tim]; exact env.hc1_idle.1, by rw [hc2_kaa]; exact env.hc1_idle.2.1, by rw [hc2_uta]; exact env.hc1_idle.2.2.1⟩
      (by rw [hc2_tim]; exact env.hc1_step.wake_eq)
      hact_ne_proc (fun hrep => by
          cases hs : sent
          · simp [actCh, hs] at hrep
          · have ha : c2_r.ack_owed = true := by rw [hc2r_eq]; simp [hs]
            rw [hc2_eq]
            simp only [ha, ↓reduceIte, conn.Conn.ack_owed])
      (by
        by_cases hp : TcpEffect.invalidAckWithinPace c1 = true
        · exact Or.inl (by rw [hc2_ch, hpaced hp]; exact env.hc1_pres.challenge)
        · obtain ⟨hch_start, hch_used⟩ := hunpaced (Bool.eq_false_iff.mpr hp)
          exact Or.inr ⟨c1, env.hc1_pres.challenge, env.hc1_pres.settings, env.hc1_pres.now,
            (by rw [hc2_ch]; exact hch_start), (by rw [hc2_ch, hch_used, ← available]),
            fun hav rb k => by
              have hs : sent = true := available.trans hav
              obtain ⟨hv1, hv2⟩ := hverd_ne _ rfl
              unfold challengeAnswered
              simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, actCh, hs, hv1, hv2, hrst_s,
                tcpLocalConfigOf]⟩)
      (by
        have hrc1 : c1.incarnation.recv_cold = row.incarnation.recv_cold := env.hc1_pres.recv_cold
        exact TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := c1) (row' := c2) (inc := inc)
          (fun _ rb' k' => by rw [hrc1]; exact env.hinv_sync rb' k')
          (by rw [env.hc1_st]; trivial) (by rw [env.hc1_pres.now]; exact env.hnow1_lt_far)
          (by simp [twMkRx, env.hc1_pres.now])
          (fun rb' k' => by
            have hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu k') inc.agreed inc.proto
                (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh) = true := by
              have hecho : rstEchoAccepted (tcpLocalConfigOf rb' deviceMtu k') inc.agreed inc.proto
                  (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh) = true := by
                simpa [rstEchoAccepted, tcpLocalConfigOf] using env.hrst_echo_acc actCh
              have hne_b : (segSpec.header.seq != twRcvNxt row) = true := by simp [hseq_ne]
              unfold TcpProtoSpec.invalidAckPaceEligible
              rw [hecho, effectiveRcvWnd_eq_of_sentAcksBounded env.h2g.sentAcks_bounded]
              have hother : actCh ≠ .reopen ∧ actCh ≠ .replyRst := by
                dsimp only [actCh]; cases sent <;> decide
              simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, hact_ne_proc, hother.1, hother.2, hrst_s,
                tcpLocalConfigOf, hne_b]
              exact decide_eq_true hrst_win_t
            rw [hel, Bool.true_and, hc2_inv]
            dsimp only [invAt]
            cases TcpEffect.invalidAckWithinPace c1 <;> rfl))

end TcpLayerTopCloseArriveTwClassify
