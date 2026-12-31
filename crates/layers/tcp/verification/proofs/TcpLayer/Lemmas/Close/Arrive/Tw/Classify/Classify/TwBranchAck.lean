import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Classify.TwBranchAckGo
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Data.General.Env.Acked
import TcpLayer.Lemmas.Arrive.AckReach
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveTextNoDataSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.AckTs
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Classify.TwMkStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Paws
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rej
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rst
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.SentAcks.SentAcksSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Tw.Spec.ArriveTextTwSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwOweTail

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

variable {M Bf Rn Rw Ow : Type}

theorem tw_branch_ack
    {mem : memory.Memory M Bf Rn Rw Ow} {config : RowPlaces} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv deviceMtu mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs offers)
    (hgate : ∀ act, SyncedActionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) act →
      ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act))
    (hfin_prev : segSpec.header.flags.syn = false → segSpec.header.flags.fin = true →
      finSeqOf segSpec ≠ UInt32.ofNat row.recv.next.val - 1)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (pawsAccepts : twPawsBool c1 seg = false)
    (hinw_or_zw : twInWin row segSpec = true ∨
      (decide (twRcvWnd row = 0) && !segSpec.header.flags.syn &&
        ((decide (segSpec.header.seq = twRcvNxt row) &&
            (segSpec.header.flags.ack || segSpec.header.flags.urg)) ||
          (decide (segSpec.header.seq = twRcvNxt row + 1) && segSpec.header.flags.ack))) = true)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (hce_of : TcpEffect.ceOf dg.traffic_class = true → c1.agreed.ecn = conn.Ecn.On → ce = true)
    (hce_to : ce = true → TcpEffect.ceOf dg.traffic_class = true)
    (h2_syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true →
      arrive.Conn.arrive_open_syn
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c1 seg = ok c2)
    (h2_noack : ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = false → c2 = c1)
    (h2_ack : ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ∃ step c2a,
        arrive.Conn.arrive_ack_with
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c1 seg sack sack_len = ok (step, c2a) ∧
        ((step = arrive.Step.Drop ∧
          c2 = { c2a with owes := if c2a.ack_owed then true else c2a.owes }) ∨
         (step = arrive.Step.Go ∧
          ∃ c3 c4 c5 c6,
            alive.Conn.heard
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              c2a c2a.now = ok c3 ∧
            (if twInWin row segSpec && (match c3.agreed.stamps with | .On => true | .Off => false)
             then arrive.Conn.note_timestamp
               mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
               mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
               c3 seg = ok c4
             else c4 = c3) ∧
            (let es := if (match c4.agreed.ecn with | .On => true | .Off => false) &&
                          ((seg.flags &&& arrive.CWR) != 0#u8)
                       then { c4.ecn with ece_owed := false } else c4.ecn
             if ce && twInWin row segSpec && (match c4.agreed.ecn with | .On => true | .Off => false) then
               ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
                 (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                 ColdMaskSound c5 ∧
                 (cm5.val &&& conn.COLD_LIMITED.val) = (c4.cold_mask.val &&& conn.COLD_LIMITED.val)
             else c5 = { c4 with incarnation.ecn := es }) ∧
            arrive.Conn.arrive_text
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              c5 seg bytes = ok c6 ∧
            c2 = twOweTail (twInWin row segSpec) seg c6))) :
    TwBranchResult deviceMtu config key row c1 c' now1 inc dg net bytes segSpec offers := by
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  have hts_c1 : ∀ act, act ≠ .process → c1.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c1.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c1.last_ack_sent.val ∧
        tc.lastRecordMs = c1.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c1.now.val - c1.recv_cold.ts_recent_at.val) := by
    intro act hact hst tc htc
    rw [env.hc1_pres.agreed] at hst
    rw [env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]
    exact tw_ts_non_proc env act hact hst tc htc
  cases hsyn_f : ((seg.flags &&& arrive.SYN) != 0#u8)
  · have hsyn_s : segSpec.header.flags.syn = false := by rw [env.hfl_syn, hsyn_f]
    have hnsyn_seg : segSpec.isSyn = false := env.hseg_isSyn_f hsyn_f
    cases hack_f : ((seg.flags &&& arrive.ACK) != 0#u8)
    · -- `rst = false, syn = false, ack = false` → `.dropSilent`
      have hack_s : segSpec.header.flags.ack = false := by rw [env.hfl_ack, hack_f]
      have hc2_eq : c2 = c1 := h2_noack hsyn_f hack_f
      have hact_ok : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
          (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .dropSilent) := by
        apply hgate
        unfold SyncedActionOk
        simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, hsyn_s, hack_s,
          TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.hph_sync,
          Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true, ↓reduceIte]
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .dropSilent) = false := by
        unfold restartsTimeWait; dsimp only [twMkRx]; simp
      refine env.hfinish_stay .dropSilent (Or.inl rfl) (Or.inl hnsyn_seg) (fun h => by cases h) hact_ok ?_ (fun h => absurd h (by decide))
      subst c2
      exact env.hmk_stay .dropSilent (TwCoreEq.refl c1)
        (by rw [env.hmw_non_proc .dropSilent (by decide), env.hc1_pres.send])
        (by rw [env.hc1_pres.send]; exact env.hmaxw_le)
        (by rw [env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
        rfl
        (fun hce' on hece => by rw [env.hc1_pres.ecn_ece]; exact env.hece_non_proc .dropSilent (by decide) hce' on hece)
        (hts_c1 .dropSilent (by decide)) id
        (env.howed_of_dropSilent (fun h => env.hc1_step.owes_mono h) env.hc1_def)
        id (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (env.htw_unchanged .dropSilent (Or.inl hnsyn_seg) hrtw_f)
        ⟨env.hc1_idle.1, env.hc1_idle.2.1, env.hc1_idle.2.2.1⟩
        env.hc1_step.wake_eq
        (by decide) (fun h => by cases h)
        (Or.inl env.hc1_pres.challenge)
        (fun rb k => by
          have hnot_oow : (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
              (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .dropSilent)) = false := by
            rcases hinw_or_zw with h | h
            · simp [h]
            · have hzw_b : TcpProtoSpec.zeroWindowAllowed
                  (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .dropSilent) = true := by
                unfold TcpProtoSpec.zeroWindowAllowed
                simpa [twMkRx, Rx.seg, dgArrival, Bool.and_eq_true, Bool.or_eq_true,
                  beq_iff_eq, decide_eq_true_eq] using h
              simp [hzw_b]
          have hvr : (twVerd row c1 seg segSpec == .rejectSendAck) = false := by
            unfold twVerd twVerdW; rw [pawsAccepts]
            cases twInWin row segSpec <;> rfl
          have hvm : (twVerd row c1 seg segSpec == .dropMissingTs) = false := by
            unfold twVerd twVerdW; rw [pawsAccepts]
            cases twInWin row segSpec <;> rfl
          have hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
              (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .dropSilent) = false := by
            have hact_p : (RxAction.dropSilent == .process) = false := rfl
            have hact_f : (RxAction.dropSilent == .reopen ||
                RxAction.dropSilent == .replyRst) = false := rfl
            have hinit_f : segSpec.isInitialSyn = false := env.hseg_isInitSyn_f hsyn_f
            unfold TcpProtoSpec.invalidAckPaceEligible
            dsimp only
            change (if !(phase inc.agreed inc.proto == Phase.synReceived || phase inc.agreed inc.proto == Phase.synchronized) then false
              else if RxAction.dropSilent == .process then _
              else if RxAction.dropSilent == .reopen || RxAction.dropSilent == .replyRst then false
              else if segSpec.header.flags.rst then _
              else if twVerd row c1 seg segSpec == .dropMissingTs then false
              else if passiveSynRetry inc.agreed inc.proto _ then _
              else if timeWait inc.agreed inc.proto && segSpec.isInitialSyn && (tcpLocalConfigOf rb deviceMtu k).rfc6191 &&
                  !rfc6191Honor _ inc.agreed inc.proto segSpec &&
                  RxAction.dropSilent == .dropSilent &&
                  !(twChallengeSuppressed row c1 seg segSpec .dropSilent ||
                    twReplyPaced row c1 seg segSpec .dropSilent) then false
              else if twVerd row c1 seg segSpec == .rejectSendAck ||
                  (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
                    (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .dropSilent)) then _
              else if segSpec.header.flags.syn then _
              else if !segSpec.header.flags.ack then false
              else _) = false
            rw [env.hph_sync, hact_p, hact_f, hrst_s, hvm, hinit_f, hvr, hnot_oow, hsyn_s, hack_s,
              TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.hph_sync]
            simp only [beq_self_eq_true, reduceCtorEq, Bool.or_true, Bool.true_or, Bool.false_or,
              Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and, Bool.true_and,
              Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          rw [TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
          simp only [TcpProtoSpec.invalidAckAtStep, hel, Bool.false_eq_true, ↓reduceIte,
            env.hc1_pres.recv_cold]
          exact env.hinv_sync rb k)
    · exact tw_branch_ack_go env hgate hfin_prev hrst_f pawsAccepts hinw_or_zw hsyn_f hack_f sack sack_len ce hce_of hce_to
        (h2_ack hsyn_f hack_f)
  · -- `rst = false, syn = true` → RFC 5961 challenge ACK
    have hsyn_s : segSpec.header.flags.syn = true := by rw [env.hfl_syn, hsyn_f]
    obtain ⟨challenged, run, sent, ch, frame, _, _, hch_le', available, hpaced, hunpaced⟩ :=
      TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c1
    have native := TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_runs_challenge
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c1 seg (by
        change c1.state ≠ .SynReceived
        rw [env.hc1_st]
        exact conn.State.noConfusion)
    rw [h2_syn hsyn_f, run, bind_ok, frame] at native
    have hc2'_eq := Result.ok_injective native
    set invAt : U64 := if TcpEffect.invalidAckWithinPace c1 then c1.incarnation.recv_cold.invalid_ack_at else c1.now
    set c3_ch : conn.Conn Bf Rn :=
      { c1 with incarnation := { c1.incarnation with
          ack_owed := if sent then true else c1.ack_owed,
          challenge := ch,
          recv_cold := { c1.incarnation.recv_cold with invalid_ack_at := invAt } } } with hc3_def
    have hc2_eq : c2 = if c3_ch.ack_owed then { c3_ch with owes := true } else c3_ch := hc2'_eq
    set actCh : RxAction := if sent then .replyAck else .dropSilent
    have hact_in : actCh = .dropSilent ∨ actCh = .replyAck ∨ actCh = .process := by
      dsimp only [actCh]; cases sent <;> simp
    have hact_ne_proc : actCh ≠ .process := by dsimp only [actCh]; cases sent <;> decide
    have hact_ok : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh) := by
      apply hgate
      unfold SyncedActionOk ChallengeOk
      simp only [twMkRx, Rx.seg, dgArrival, tcpLocalConfigOf, env.hph_sync, hrst_s, hsyn_s,
        Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, true_and, and_false, and_true,
        ↓reduceIte, and_self]
      cases sent <;>
        simp [actCh, twChallengeSuppressed, hrst_s, hsyn_s, pawsAccepts, ← available,
          relistens, env.hph_sync]
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, Rx.seg, dgArrival, actCh]
      rw [hsyn_s]; cases sent <;> simp
    have hch_bound : ch.count.val ≤ c1.settings.challenge_limit.val :=
      hch_le' (by
        change c1.challenge.count.val ≤ c1.settings.challenge_limit.val
        rw [env.hc1_pres.challenge, env.hc1_pres.settings]
        exact env.hch_le0)
    have hc3_core : TwCoreEq c1 c3_ch :=
      (TwCoreEq.refl c1).with_challenge (if sent = true then true else c1.ack_owed) ch invAt
    have hc2_core_all : TwCoreEq c1 c2 ∧
        c2.send.max_window = c1.send.max_window ∧ c2.challenge = ch ∧
        c2.ts_recent = c1.ts_recent ∧ c2.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at ∧
        c2.ecn.ece_owed = c1.ecn.ece_owed ∧ c2.timers = c1.timers ∧
        c2.incarnation.tw_at_far = c1.incarnation.tw_at_far ∧
        c2.keep_alive_at = c1.keep_alive_at ∧ c2.user_timeout_at = c1.user_timeout_at ∧
        c2.incarnation.recv_cold.invalid_ack_at = invAt := by
      by_cases hao : c3_ch.ack_owed = true
      · have hc2_is : c2 = { c3_ch with owes := true } := by rw [hc2_eq]; simp only [hao, ↓reduceIte]
        rw [hc2_is]
        exact ⟨hc3_core.with_owes true, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hc2_is : c2 = c3_ch := by rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]
        rw [hc2_is]
        exact ⟨hc3_core, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hc2_core, hc2_mw, hc2_ch, hc2_tsr, hc2_tsra, hc2_ece, hc2_tim, hc2_twf, hc2_kaa, hc2_uta, hc2_inv⟩ := hc2_core_all
    have hc2_owes_true_of_sent : sent = true → c2.owes = true := by
      intro hs
      have ha : c3_ch.ack_owed = true := by rw [hc3_def]; simp only [hs, ↓reduceIte]
      rw [hc2_eq]; simp only [ha, ↓reduceIte]
    have hc2_owes_mono : c1.owes = true → c2.owes = true := by
      intro ho
      by_cases hao : c3_ch.ack_owed = true
      · rw [hc2_eq]; simp only [hao, ↓reduceIte]
      · rw [hc2_eq]; simp only [hao, Bool.false_eq_true, ↓reduceIte]; exact ho
    have hc2_ack_mono : c1.ack_owed = true → c2.ack_owed = true := by
      intro ha
      have hc3_ao : c3_ch.ack_owed = true := by
        rw [hc3_def]; dsimp only
        cases sent
        · exact ha
        · rfl
      rw [hc2_eq]; simp only [hc3_ao, ↓reduceIte, conn.Conn.ack_owed]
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
      (by rw [hc2_ch, hc2_core.settings]; exact hch_bound)
      hc2_ece
      (fun hce on hece => by rw [hc2_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actCh hact_ne_proc hce on hece)
      (fun hst tc htc => by
        rw [hc2_core.agreed] at hst
        have h := hts_c1 actCh hact_ne_proc hst tc htc
        rw [hc2_tsr, hc2_tsra, hc2_core.last_ack_sent, hc2_core.now]; exact h)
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
          · have ha : c3_ch.ack_owed = true := by rw [hc3_def]; simp [hs]
            rw [hc2_eq]; simp only [ha, ↓reduceIte, conn.Conn.ack_owed])
      (by
        by_cases hp : TcpEffect.invalidAckWithinPace c1 = true
        · exact Or.inl (by rw [hc2_ch, hpaced hp]; exact env.hc1_pres.challenge)
        · obtain ⟨hch_start, hch_used⟩ := hunpaced (Bool.eq_false_iff.mpr hp)
          exact Or.inr ⟨c1, env.hc1_pres.challenge, env.hc1_pres.settings, env.hc1_pres.now,
            (by rw [hc2_ch]; exact hch_start), (by rw [hc2_ch, hch_used, ← available]),
            fun hav rb k => by
              have hs : sent = true := available.trans hav
              have hv1 : twVerd row c1 seg segSpec ≠ .rejectSendAck := by
                dsimp only [twVerd, twVerdW]; rw [pawsAccepts]
                cases twInWin row segSpec <;> simp
              have hv2 : twVerd row c1 seg segSpec ≠ .dropMissingTs := by
                dsimp only [twVerd, twVerdW]; rw [pawsAccepts]
                cases twInWin row segSpec <;> simp
              unfold challengeAnswered
              simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, actCh, hs, hv1, hv2, hrst_s, hsyn_s,
                tcpLocalConfigOf, relistens]⟩)
      (by
        have hrc1 : c1.incarnation.recv_cold = row.incarnation.recv_cold := env.hc1_pres.recv_cold
        exact TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := c1) (row' := c2) (inc := inc)
          (fun _ rb' k' => by rw [hrc1]; exact env.hinv_sync rb' k')
          (by rw [env.hc1_st]; trivial) (by rw [env.hc1_pres.now]; exact env.hnow1_lt_far)
          (by simp [twMkRx, env.hc1_pres.now])
          (fun rb k => by
            have hact_p : (actCh == .process) = false := by
              dsimp only [actCh]; cases sent <;> rfl
            have hact_f : (actCh == .reopen || actCh == .replyRst) = false := by
              dsimp only [actCh]; cases sent <;> rfl
            have hnot_oow : (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
                (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh)) = false := by
              rcases hinw_or_zw with h | h
              · simp [h]
              · simp [hsyn_s] at h
            have hvr : (twVerd row c1 seg segSpec == .rejectSendAck) = false := by
              unfold twVerd twVerdW; rw [pawsAccepts]
              cases twInWin row segSpec <;> rfl
            have hvm : (twVerd row c1 seg segSpec == .dropMissingTs) = false := by
              unfold twVerd twVerdW; rw [pawsAccepts]
              cases twInWin row segSpec <;> rfl
            have hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
                (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh) = true := by
              have hdrop_th : (actCh == .dropSilent && !(twChallengeSuppressed row c1 seg segSpec actCh ||
                  twReplyPaced row c1 seg segSpec actCh)) = false := by
                cases hs : sent
                · simp [actCh, hs, twChallengeSuppressed, hrst_s, hsyn_s, pawsAccepts, ← available]
                · simp [actCh, hs]
              have hkill : ∀ offered : Bool, (timeWait inc.agreed inc.proto && segSpec.isInitialSyn &&
                  !rfc6191Honor offered inc.agreed inc.proto segSpec &&
                  (actCh == .dropSilent) &&
                  !(twChallengeSuppressed row c1 seg segSpec actCh ||
                    twReplyPaced row c1 seg segSpec actCh)) = false := by
                intro offered
                rw [Bool.and_assoc _ (actCh == .dropSilent), hdrop_th, Bool.and_false]
              unfold TcpProtoSpec.invalidAckPaceEligible
              dsimp only
              change (if !(phase inc.agreed inc.proto == Phase.synReceived || phase inc.agreed inc.proto == Phase.synchronized) then false
                else if actCh == .process then _
                else if actCh == .reopen || actCh == .replyRst then false
                else if segSpec.header.flags.rst then _
                else if twVerd row c1 seg segSpec == .dropMissingTs then false
                else if passiveSynRetry inc.agreed inc.proto _ then _
                else if timeWait inc.agreed inc.proto && segSpec.isInitialSyn && (tcpLocalConfigOf rb deviceMtu k).rfc6191 &&
                    !rfc6191Honor _ inc.agreed inc.proto segSpec &&
                    actCh == .dropSilent &&
                    !(twChallengeSuppressed row c1 seg segSpec actCh ||
                      twReplyPaced row c1 seg segSpec actCh) then false
                else if twVerd row c1 seg segSpec == .rejectSendAck ||
                    (!twInWin row segSpec && !TcpProtoSpec.zeroWindowAllowed
                      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actCh)) then _
                else if segSpec.header.flags.syn then
                  !relistens inc.agreed inc.proto &&
                    (tcpLocalConfigOf rb deviceMtu k).rfc5961Syn
                else _) = true
              rw [env.hph_sync, hact_p, hact_f, hrst_s, hvm, hvr, hnot_oow, hsyn_s,
                TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.hph_sync]
              have hph_nsr : (Phase.synchronized == Phase.synReceived) = false := rfl
              simp only [tcpLocalConfigOf, relistens, env.hph_sync, hph_nsr, Bool.true_and,
                Bool.and_true, Bool.false_or, Bool.or_true,
                Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                beq_self_eq_true, reduceCtorEq, hkill]
            rw [hel, Bool.true_and, hc2_inv]
            dsimp only [invAt]
            cases TcpEffect.invalidAckWithinPace c1 <;> rfl))

end TcpLayerTopCloseArriveTwClassify
