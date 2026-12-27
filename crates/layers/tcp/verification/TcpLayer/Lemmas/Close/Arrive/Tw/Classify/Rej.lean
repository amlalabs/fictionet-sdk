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
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.InvalidAckPaced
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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

variable {offers : Bool}

variable {M Bf Rn Rw Ow : Type}

theorem tw_branch_rej
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv deviceMtu mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs offers)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hrej : twPawsBool c1 seg = true ∨ twInWin row segSpec = false)
    (hno_zw : twPawsBool c1 seg = false →
      (decide (twRcvWnd row = 0) && !segSpec.header.flags.syn &&
        ((decide (segSpec.header.seq = twRcvNxt row) &&
            (segSpec.header.flags.ack || segSpec.header.flags.urg)) ||
          (decide (segSpec.header.seq = twRcvNxt row + 1) && segSpec.header.flags.ack))) = false)
    (h1_paws : twPawsBool c1 seg = true →
      let lenNat : Nat := seg.text.val +
        (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
      let pl : U64 :=
        if ((seg.flags &&& arrive.SYN) != 0#u8) && TcpEffect.isSyncedNonTw c1.incarnation.state then 0#u64
        else UScalar.mk (BitVec.ofNat 64 lenNat)
      c2 = TcpEffect.oowAckRow c1 pl)
    (h1_oob : twPawsBool c1 seg = false →
      let lenNat : Nat := seg.text.val +
        (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
      let pl : U64 :=
        if ((seg.flags &&& arrive.SYN) != 0#u8) && TcpEffect.isSyncedNonTw c1.incarnation.state then 0#u64
        else UScalar.mk (BitVec.ofNat 64 lenNat)
      arrive.Conn.time_wait_again
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpEffect.oowAckRow c1 pl) seg.flags seg.seq seg.text = ok c2) :
    TwBranchResult deviceMtu config key row c1 c' now1 inc dg net bytes segSpec offers := by
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  let lenNat : Nat := seg.text.val +
    (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
    (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
  let pl : U64 :=
    if ((seg.flags &&& arrive.SYN) != 0#u8) && TcpEffect.isSyncedNonTw c1.incarnation.state then 0#u64
    else UScalar.mk (BitVec.ofNat 64 lenNat)
  have hpl_val : pl.val = lenNat := by
    have htw_s : TcpEffect.isSyncedNonTw c1.incarnation.state = false := by
      change TcpEffect.isSyncedNonTw c1.state = false
      rw [env.hc1_st]; rfl
    dsimp only [pl]
    rw [htw_s, Bool.and_false]
    simp only [Bool.false_eq_true, ↓reduceIte, UScalar.val, BitVec.toNat_ofNat]
    have htl := env.htext_le
    exact Nat.mod_eq_of_lt (by dsimp only [lenNat]; split_ifs <;> omega)
  have hempty_eq : (!decide (pl > 0#u64)) =
      (segSpec.data.isEmpty && !segSpec.header.flags.syn && !segSpec.header.flags.fin) := by
    have hgt_iff : (pl > 0#u64) ↔ 0 < lenNat := by
      show 0 < pl.val ↔ _; rw [hpl_val]
    have hdata_empty : segSpec.data.isEmpty = decide (seg.text.val = 0) := by
      cases hd : segSpec.data with
      | nil =>
        have h0 : seg.text.val = 0 := by rw [env.htxt_s, hd]; rfl
        simp [h0]
      | cons _ _ =>
        have hpos : seg.text.val ≠ 0 := by rw [env.htxt_s, hd]; simp
        simp [hpos]
    rw [env.hfl_syn, env.hfl_fin, hdata_empty]
    by_cases hpos : pl > 0#u64
    · have hlen : 0 < lenNat := hgt_iff.mp hpos
      rw [decide_eq_true hpos, Bool.not_true]
      symm
      by_contra h
      have ht : (decide (seg.text.val = 0) && !((seg.flags &&& arrive.SYN) != 0#u8) &&
          !((seg.flags &&& arrive.FIN) != 0#u8)) = true := by
        cases h0 : (decide (seg.text.val = 0) && !((seg.flags &&& arrive.SYN) != 0#u8) &&
          !((seg.flags &&& arrive.FIN) != 0#u8)) <;> simp_all
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht
      dsimp only [lenNat] at hlen
      rw [ht.1.1, ht.1.2, ht.2] at hlen
      simp at hlen
    · have hlen : lenNat = 0 := by have := mt hgt_iff.mpr hpos; omega
      rw [decide_eq_false hpos, Bool.not_false]
      dsimp only [lenNat] at hlen
      have ht0 : seg.text.val = 0 := by omega
      have hsy0 : ((seg.flags &&& arrive.SYN) != 0#u8) = false := by
        cases h : ((seg.flags &&& arrive.SYN) != 0#u8) <;> simp_all
      have hfi0 : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by
        cases h : ((seg.flags &&& arrive.FIN) != 0#u8) <;> simp_all
      simp [ht0, hsy0, hfi0]
  set nr1 : conn.Conn Bf Rn := TcpEffect.oowAckRow c1 pl
  set isEmpty : Bool := !decide (pl > 0#u64)
  set suppressed : Bool := isEmpty && TcpEffect.invalidAckWithinPace c1
  set actRej : RxAction := if suppressed then .dropSilent else .replyAck
  have hact_in : actRej = .dropSilent ∨ actRej = .replyAck ∨ actRej = .process := by
    dsimp only [actRej]; cases suppressed <;> simp
  have hact_ne_proc : actRej ≠ .process := by dsimp only [actRej]; cases suppressed <;> decide
  have hnr1_core : TwCoreEq c1 nr1 := by
    have hf := TcpEffect.oowAckRow_frame c1 pl
    change nr1 = _ at hf
    rw [hf]
    exact ((TwCoreEq.refl c1).with_owes_ack nr1.owes nr1.incarnation.ack_owed).with_invalid_ack_at
      nr1.incarnation.recv_cold.invalid_ack_at
  have hnr1_eq_of_sup : suppressed = true → nr1 = c1 := by
    intro hsup
    simp only [suppressed, isEmpty, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hsup
    simp [nr1, TcpEffect.oowAckRow, TcpEffect.invalidAckPacedRow, hsup.1, hsup.2]
  have hnr1_owes_ack_of_nsup : suppressed = false → nr1.owes = true ∧ nr1.incarnation.ack_owed = true := by
    intro hnsup
    by_cases hpos : pl > 0#u64
    · simp [nr1, TcpEffect.oowAckRow, TcpEffect.invalidAckPacedRow, hpos]
    · have hnp : TcpEffect.invalidAckWithinPace c1 = false := by
        cases hp : TcpEffect.invalidAckWithinPace c1
        · rfl
        · exfalso; simp [suppressed, isEmpty, hpos, hp] at hnsup
      simp [nr1, TcpEffect.oowAckRow, TcpEffect.invalidAckPacedRow, hpos, hnp]
  have hnr1_inv : nr1.incarnation.recv_cold.invalid_ack_at =
      if isEmpty && !TcpEffect.invalidAckWithinPace c1 then c1.now
      else c1.incarnation.recv_cold.invalid_ack_at :=
    TcpEffect.oowAckRow_invalid_ack_at c1 pl
  have hnr1_owes_mono : c1.owes = true → nr1.owes = true := TcpEffect.oowAckRow_owes_mono c1 pl
  have hnr1_ack_mono : c1.ack_owed = true → nr1.ack_owed = true := TcpEffect.oowAckRow_ack_mono c1 pl
  have hnr1_f : nr1 = { c1 with
      owes := nr1.owes,
      incarnation.ack_owed := nr1.incarnation.ack_owed,
      incarnation.recv_cold.invalid_ack_at := nr1.incarnation.recv_cold.invalid_ack_at } :=
    TcpEffect.oowAckRow_frame c1 pl
  have hnr1_tsr : nr1.ts_recent = c1.ts_recent := by rw [hnr1_f]
  have hnr1_tsra : nr1.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at := by rw [hnr1_f]
  have hnr1_mw : nr1.send.max_window = c1.send.max_window := by rw [hnr1_f]
  have hnr1_ch : nr1.challenge = c1.challenge := by rw [hnr1_f]
  have hnr1_ece : nr1.ecn.ece_owed = c1.ecn.ece_owed := by rw [hnr1_f]
  have hnr1_tim : nr1.timers = c1.timers := by rw [hnr1_f]
  have hnr1_twf : nr1.incarnation.tw_at_far = c1.incarnation.tw_at_far := by rw [hnr1_f]
  have hnr1_kaa : nr1.keep_alive_at = c1.keep_alive_at := by rw [hnr1_f]
  have hnr1_uta : nr1.user_timeout_at = c1.user_timeout_at := by rw [hnr1_f]
  have hrc1 : c1.incarnation.recv_cold = row.incarnation.recv_cold := env.hc1_pres.recv_cold
  have hsync_nr1 : ∀ (hel_all : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) = isEmpty),
      ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed
          (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej)]) with
      | none => nr1.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => nr1.incarnation.recv_cold.invalid_ack_at.val = t := by
    intro hel_all
    exact TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := c1) (row' := nr1) (inc := inc)
      (fun _ rb' k' => by rw [hrc1]; exact env.hinv_sync rb' k')
      (by rw [env.hc1_st]; trivial) (by rw [env.hc1_pres.now]; exact env.hnow1_lt_far)
      (by simp [twMkRx, env.hc1_pres.now])
      (fun rb' k' => by rw [hel_all rb' k']; exact hnr1_inv)
  have hwp_cfg : TcpEffect.invalidAckWithinPace c1 =
      TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto now1.val := by
    have h := TcpLayerTopInv.invalidAckWithinPace_eq_paced (row := c1) (inc := inc)
      (fun _ => fun rb' k' => by rw [hrc1]; exact env.hinv_sync rb' k')
      (by rw [env.hc1_st]; trivial) (by rw [env.hc1_pres.now]; exact env.hnow1_lt_far)
      config.receive_bytes key rfl
    rwa [env.hc1_pres.now] at h
  have hretry : ∀ y : Rx, passiveSynRetry inc.agreed inc.proto y = false := fun y =>
    TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized inc.agreed inc.proto y env.hph_sync
  have hact_f : (actRej == .process || actRej == .reopen || actRej == .replyRst) = false := by
    dsimp only [actRej]; cases suppressed <;> rfl
  cases hpaws : twPawsBool c1 seg
  · -- CASE 1c: `pawsBool = false, inWin = false, rst = false` → `.replyAck` (or `.dropSilent` when paced) + `time_wait_again`
    have hinw_f : twInWin row segSpec = false := hrej.elim (fun h => by rw [hpaws] at h; cases h) id
    have htw_ag := h1_oob hpaws
    have hnr_rx_lim : nr1.recv.next.val < seq.LIMIT.val := by rw [hnr1_core.recv]; exact env.hc1_rxl
    obtain ⟨c2_t, htw_t, hfires_t, hfires_f⟩ := time_wait_again_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      nr1 seg.flags seg.seq seg.text hnr_rx_lim env.htext_le
    rw [htw_ag] at htw_t; obtain rfl := Result.ok_injective htw_t
    have hact_ok : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) := by
      unfold ActionOk
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, reduceCtorEq, false_and, false_or, ↓reduceIte, twVerd, twVerdW, hpaws, hinw_f]
      refine Or.inr ?_
      have hno_urg : ¬ (twRcvWnd row = 0 ∧ segSpec.header.flags.syn = false ∧
          segSpec.header.seq = twRcvNxt row ∧ segSpec.header.flags.urg = true) := by
        intro ⟨hw0, hsy0, hsq0, hurg⟩
        have h := hno_zw hpaws
        simp [hw0, hsy0, hsq0, hurg] at h
      simp only [hno_urg, ↓reduceIte]
      left
      simp only [env.htw_proto, Bool.not_true, Bool.and_false, Bool.false_or,
        ← hempty_eq, ← hwp_cfg]
      cases hs : suppressed
      · simp [actRej, suppressed, hs, hretry]
      · simp [actRej, suppressed, hs, hretry]
    have hel_oob : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
        TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
          (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) = isEmpty := by
      intro rb k
      have hzw_f : TcpProtoSpec.zeroWindowAllowed (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) = false :=
        hno_zw hpaws
      unfold TcpProtoSpec.invalidAckPaceEligible
      rw [hzw_f]
      cases hsup : suppressed
      · have har : actRej = .replyAck := by simp [actRej, hsup]
        simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, env.htw_proto, hact_f, hretry, har, hrst_s,
          twVerd, twVerdW, hpaws, hinw_f, ← hempty_eq]
      · have he : isEmpty = true := by simp [suppressed] at hsup; exact hsup.1
        have har : actRej = .dropSilent := by simp [actRej, hsup]
        have hsy : segSpec.header.flags.syn = false := by
          have := hempty_eq.symm.trans he
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          exact this.1.2
        have hni : segSpec.isInitialSyn = false := by simp [Segment.isInitialSyn, Segment.isSyn, hsy]
        simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, env.htw_proto, hact_f, hretry, har, hrst_s, hni,
          twVerd, twVerdW, hpaws, hinw_f, ← hempty_eq]
    have hnr1_st : nr1.state = conn.State.TimeWait := hnr1_core.state.trans env.hc1_st
    have hnr1_rfin : nr1.recv.fin = true := by rw [hnr1_core.recv]; exact env.hc1_rfin
    have hnr1_rnext : nr1.recv.next = row.recv.next := by rw [hnr1_core.recv, env.hc1_pres.recv]
    have hfin_implies_nsup : ((seg.flags &&& arrive.FIN) != 0#u8) = true → suppressed = false := by
      intro hfin_b
      have hlen_pos : 0 < lenNat := by dsimp only [lenNat]; rw [hfin_b]; simp
      have hpl_pos : pl > 0#u64 := by show 0 < pl.val; rw [hpl_val]; exact hlen_pos
      simp [suppressed, isEmpty, hpl_pos]
    have hfires_iff : (nr1.state = conn.State.TimeWait ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = true ∧
        ((seg.flags &&& arrive.SYN) != 0#u8) = false ∧
        nr1.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq nr1.recv.next seg.seq = ok lifted ∧
          lifted.val + seg.text.val + 1 = nr1.recv.next.val) ↔
        restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) = true := by
      unfold restartsTimeWait
      dsimp only [twMkRx, twRcvNxt, Rx.seg, dgArrival, twVerd, twVerdW]
      rw [hpaws, hinw_f, hrst_s, env.hpf_eq, env.hfl_fin, env.hfl_syn, hnr1_st, hnr1_rfin, hnr1_rnext]
      have hv_ne : (PawsVerdict.outsideWindow != PawsVerdict.rejectSendAck) = true := rfl
      have hrep_np : (RxAction.replyAck == RxAction.process) = false := rfl
      have hact_np_b : (actRej == RxAction.process) = false := by
        dsimp only [actRej]; cases suppressed <;> rfl
      have hseq_tn : segSpec.header.seq.toNat = seg.seq.val := by
        rw [env.hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using seg.seq.hBounds)]
      constructor
      · rintro ⟨_, hf, hs, _, lifted, hlift, hsum⟩
        have hns := hfin_implies_nsup hf
        have hact_r : actRej = .replyAck := by simp [actRej, hns]
        simp only [hact_r, hf, hs, hv_ne, hrep_np, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.and_true, Bool.false_or, Bool.true_and, beq_self_eq_true, beq_iff_eq, Option.some.injEq]
        symm
        exact (finSeqOf_eq_prev_iff_lifted env.hB env.hrx_lim (by rw [env.hfl_fin, hf]) (by rw [env.hfl_syn, hs])
          (by have := env.htxt_s; have := env.htext_le; omega) hseq_tn env.htxt_s.symm hlift).mp hsum
      · intro hrtw
        simp only [Bool.false_eq_true, ↓reduceIte, hv_ne, hact_np_b, Bool.false_or,
          Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.some.injEq] at hrtw
        obtain ⟨⟨hf, _⟩, ⟨⟨⟨_, hs⟩, _⟩, heq⟩⟩ := hrtw
        obtain ⟨lifted, hlift, _⟩ := ok_of_spec (lift_seq_spec row.recv.next seg.seq (by
          have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          have := env.hrx_lim; omega))
        exact ⟨rfl, hf, hs, rfl, lifted, hlift,
          (finSeqOf_eq_prev_iff_lifted env.hB env.hrx_lim (by rw [env.hfl_fin, hf]) (by rw [env.hfl_syn, hs])
            (by have := env.htxt_s; have := env.htext_le; omega) hseq_tn env.htxt_s.symm hlift).mpr heq.symm⟩
    refine env.hfinish_stay actRej hact_in (Or.inr hact_ne_proc) (fun h => absurd h hact_ne_proc) hact_ok ?_ (fun h => absurd h hact_ne_proc)
    by_cases hfir : nr1.state = conn.State.TimeWait ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = true ∧
        ((seg.flags &&& arrive.SYN) != 0#u8) = false ∧
        nr1.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq nr1.recv.next seg.seq = ok lifted ∧
          lifted.val + seg.text.val + 1 = nr1.recv.next.val
    · have hns := hfin_implies_nsup hfir.2.1
      have hact_r : actRej = .replyAck := by simp [actRej, hns]
      obtain ⟨hnr_ow_t, hnr_ao_t⟩ := hnr1_owes_ack_of_nsup hns
      obtain ⟨tm, hc2_eq, htm1, htm2, htm3, htm4, htm5, htm6⟩ := hfires_t hfir
      have hnr1_now : nr1.now = now1 := hnr1_core.now.trans env.hc1_pres.now
      rw [hnr1_now] at htm5
      have hrtw_t : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) = true :=
        hfires_iff.mp hfir
      obtain ⟨htw_ex', hwk'⟩ := env.htw_restarted actRej tm (Or.inr hact_ne_proc) hrtw_t
        htm1 htm2 htm3 htm4 htm5 htm6
      subst hc2_eq
      have hcore := hnr1_core.with_tw_again hnr1_st tm (decide (nr1.now.val + 2 * mslMs = seq.FAR.val))
      exact env.hmk_stay actRej hcore
        (by rw [env.hmw_non_proc actRej hact_ne_proc]; exact (congrArg (fun x => x.val) hnr1_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
        (by dsimp only; rw [hnr1_mw, env.hc1_pres.send]; exact env.hmaxw_le)
        (by dsimp only; rw [hnr1_ch, env.hc1_pres.challenge, hnr1_core.settings, env.hc1_pres.settings]; exact env.hch_le0)
        (by dsimp only; exact hnr1_ece)
        (fun hce on hece => by dsimp only; rw [hnr1_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actRej hact_ne_proc hce on hece)
        (fun hst tc htc => by
          have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hcore.agreed, env.hc1_pres.agreed] at hst; exact hst
          have h := env.hts_unchanged actRej hact_ne_proc hst0 tc htc
          dsimp only; rw [hnr1_tsr, hnr1_tsra, hnr1_core.last_ack_sent, hnr1_core.now,
            env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
        (fun _ => hnr_ow_t) (env.howed_of_owes_true actRej hnr_ow_t) (fun _ => hnr_ao_t)
        (Or.inr htm1) (Or.inr ⟨htm2, hnr_ao_t, hnr_ow_t⟩) (Or.inr htm3)
        (by dsimp only; rw [hnr1_now]; exact htw_ex') ⟨htm4, rfl, rfl⟩ hwk'
        hact_ne_proc (fun _ => hnr_ao_t)
        (Or.inl (hnr1_ch.trans env.hc1_pres.challenge))
        (hsync_nr1 hel_oob)
    · have hc2_eq : c2 = nr1 := hfires_f hfir
      have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) = false :=
        Bool.eq_false_iff.mpr (fun h => hfir (hfires_iff.mpr h))
      subst hc2_eq
      have howed_nr1 : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej)]) ≠ [] →
          (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) → RowReadyOrDeferred nr1 := by
        cases hsup : suppressed
        · exact env.howed_of_owes_true actRej (hnr1_owes_ack_of_nsup hsup).1
        · have hact_d : actRej = .dropSilent := by simp [actRej, hsup]
          rw [hact_d]
          exact env.howed_of_dropSilent (fun h => hnr1_owes_mono (env.hc1_step.owes_mono h))
            (by rw [hnr1_core.cold_mask]; exact env.hc1_def)
      exact env.hmk_stay actRej hnr1_core
        (by rw [env.hmw_non_proc actRej hact_ne_proc]; exact (congrArg (fun x => x.val) hnr1_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
        (by rw [hnr1_mw, env.hc1_pres.send]; exact env.hmaxw_le)
        (by rw [hnr1_ch, env.hc1_pres.challenge, hnr1_core.settings, env.hc1_pres.settings]; exact env.hch_le0)
        hnr1_ece
        (fun hce on hece => by rw [hnr1_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actRej hact_ne_proc hce on hece)
        (fun hst tc htc => by
          have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hnr1_core.agreed, env.hc1_pres.agreed] at hst; exact hst
          have h := env.hts_unchanged actRej hact_ne_proc hst0 tc htc
          rw [hnr1_tsr, hnr1_tsra, hnr1_core.last_ack_sent, hnr1_core.now,
            env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
        hnr1_owes_mono howed_nr1 hnr1_ack_mono
        (Or.inl (congrArg conn.Timers.retransmit hnr1_tim))
        (Or.inl (congrArg conn.Timers.ack hnr1_tim))
        (Or.inl (congrArg conn.Timers.persist hnr1_tim))
        (by rw [hnr1_tim, hnr1_twf]; exact env.htw_unchanged actRej (Or.inr hact_ne_proc) hrtw_f)
        ⟨by rw [hnr1_tim]; exact env.hc1_idle.1,
         by rw [hnr1_kaa]; exact env.hc1_idle.2.1,
         by rw [hnr1_uta]; exact env.hc1_idle.2.2.1⟩
        (by rw [hnr1_tim]; exact env.hc1_step.wake_eq)
        hact_ne_proc (fun hrep => by
          cases hsup : suppressed
          · exact (hnr1_owes_ack_of_nsup hsup).2
          · simp [actRej, hsup] at hrep)
        (Or.inl (hnr1_ch.trans env.hc1_pres.challenge))
        (hsync_nr1 hel_oob)
  · -- CASE 1b: `pawsBool = true, rst = false` → `.replyAck` (or `.dropSilent` when paced)
    have hc2_eq : c2 = nr1 := h1_paws hpaws
    have hact_ok : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) := by
      unfold ActionOk
      simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, twVerd, twVerdW, hpaws]
      refine Or.inr ?_
      simp only [env.htw_proto, Bool.not_true, Bool.and_false, Bool.false_or,
        ← hempty_eq, ← hwp_cfg]
      cases hs : suppressed
      · simp [actRej, suppressed, hs, hretry]
      · simp [actRej, suppressed, hs, hretry]
    have hel_paws : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
        TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
          (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) = isEmpty := by
      intro rb k
      unfold TcpProtoSpec.invalidAckPaceEligible
      cases hsup : suppressed
      · have har : actRej = .replyAck := by simp [actRej, hsup]
        simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, env.htw_proto, hact_f, hretry, har, hrst_s,
          twVerd, twVerdW, hpaws, ← hempty_eq]
      · have he : isEmpty = true := by simp [suppressed] at hsup; exact hsup.1
        have har : actRej = .dropSilent := by simp [actRej, hsup]
        have hsy : segSpec.header.flags.syn = false := by
          have := hempty_eq.symm.trans he
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          exact this.1.2
        have hni : segSpec.isInitialSyn = false := by simp [Segment.isInitialSyn, Segment.isSyn, hsy]
        simp [twMkRx, Rx.seg, dgArrival, env.hph_sync, env.htw_proto, hact_f, hretry, har, hrst_s, hni,
          twVerd, twVerdW, hpaws, ← hempty_eq]
    have hrtw_f : restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej) = false := by
      unfold restartsTimeWait; dsimp only [twMkRx, twVerd, twVerdW]; rw [hpaws]; simp [hact_ne_proc]
    refine env.hfinish_stay actRej hact_in (Or.inr hact_ne_proc) (fun h => absurd h hact_ne_proc) hact_ok ?_ (fun h => absurd h hact_ne_proc)
    subst hc2_eq
    have howed_nr1 : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers actRej)]) ≠ [] →
        (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) → RowReadyOrDeferred nr1 := by
      cases hsup : suppressed
      · exact env.howed_of_owes_true actRej (hnr1_owes_ack_of_nsup hsup).1
      · have hact_d : actRej = .dropSilent := by simp [actRej, hsup]
        rw [hact_d]
        exact env.howed_of_dropSilent (fun h => hnr1_owes_mono (env.hc1_step.owes_mono h))
          (by rw [hnr1_core.cold_mask]; exact env.hc1_def)
    exact env.hmk_stay actRej hnr1_core
      (by rw [env.hmw_non_proc actRej hact_ne_proc]; exact (congrArg (fun x => x.val) hnr1_mw).trans (congrArg (fun s => s.max_window.val) env.hc1_pres.send))
      (by rw [hnr1_mw, env.hc1_pres.send]; exact env.hmaxw_le)
      (by rw [hnr1_ch, env.hc1_pres.challenge, hnr1_core.settings, env.hc1_pres.settings]; exact env.hch_le0)
      hnr1_ece
      (fun hce on hece => by rw [hnr1_ece, env.hc1_pres.ecn_ece]; exact env.hece_non_proc actRej hact_ne_proc hce on hece)
      (fun hst tc htc => by
        have hst0 : row.agreed.stamps = conn.Stamps.On := by rw [hnr1_core.agreed, env.hc1_pres.agreed] at hst; exact hst
        have h := env.hts_unchanged actRej hact_ne_proc hst0 tc htc
        rw [hnr1_tsr, hnr1_tsra, hnr1_core.last_ack_sent, hnr1_core.now,
          env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]; exact h)
      hnr1_owes_mono howed_nr1 hnr1_ack_mono
      (Or.inl (congrArg conn.Timers.retransmit hnr1_tim))
      (Or.inl (congrArg conn.Timers.ack hnr1_tim))
      (Or.inl (congrArg conn.Timers.persist hnr1_tim))
      (by rw [hnr1_tim, hnr1_twf]; exact env.htw_unchanged actRej (Or.inr hact_ne_proc) hrtw_f)
      ⟨by rw [hnr1_tim]; exact env.hc1_idle.1,
       by rw [hnr1_kaa]; exact env.hc1_idle.2.1,
       by rw [hnr1_uta]; exact env.hc1_idle.2.2.1⟩
      (by rw [hnr1_tim]; exact env.hc1_step.wake_eq)
      hact_ne_proc (fun hrep => by
        cases hsup : suppressed
        · exact (hnr1_owes_ack_of_nsup hsup).2
        · simp [actRej, hsup] at hrep)
      (Or.inl (hnr1_ch.trans env.hc1_pres.challenge))
      (hsync_nr1 hel_paws)

end TcpLayerTopCloseArriveTwClassify
