import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstAdvCutReactionOk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.React.Cong.RecordBounds
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest)
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row
  ece_bit)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact quietReact_reaction quietReact_react
  quietReaction_quiet lossSuffix_quiet react_kept react_frame procInc_cons_split reads_kept
  QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_ts_sample w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoEceCut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **`ReactionStep` and the fast-retransmit latch of an ESTABLISHED quiet ACK with an ECN-Echo
cut** (SEG.ACK below SND.UNA, or at it and not the third duplicate ACK; recovery state kept):
for any receive tail that keeps the send and congestion state, the agreement and the
retransmission timer of the row `c2` the ACK check left and takes the tail's ECN steps. The cut
moves `reduced_until` (`same_ack_ecn_row_tail`, the guard fails), so the reaction is the
record the ACK check left and `cwndReduced` (`quietReaction_of_ru_ne`); its step is
`same_ack_record_step` with `cwndReduced` caused by the processed ECN-Echo in a window not yet
reduced (`eceCut_facts`), and no fast recovery starts (`not_entersFastRecovery_of_quiet`). -/
theorem quiet_cut_step_and_latch_tail
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hiu : c.send.iss.val < c.send.una.val) (hrfin : c.recv.fin = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion)
    (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit) (est2 : c2.state = c.state)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hcut : eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (∀ q, rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
          m]) = true →
      c.congestion.recovery = .Fast) := by
  intro rs
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hnf : c.congestion.recovery ≠ .Fast := fun hf =>
    TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hf hcut
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hrb := open_go_records_bundle (now := c.now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by rcases hest with e | e | e <;> simp [IsOpenDataState, e])) hcs_nm
    hmatch0 hrec hnet hsyn
  let x0 := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) [] none
  obtain ⟨-, -, -, -, -, -, hcutRow, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row_tail (x := x0) (bufLaw laws)
      (runsLaw laws) env hseg hgo hest hkf1 hnoadv vsend tagr tecn sameTimer est2
  obtain ⟨-, hdataEnd, -⟩ := hcutRow hcut
  have hru : c'.ecn.reduced_until ≠ c.ecn.reduced_until := by
    intro same
    apply hcut.2
    right; right
    rw [← same]; exact hdataEnd
  have hrs_eq : rs = Entry.congestion c.now.val
      ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩ ::
        optCwnd true c.now.val := by
    show quietReaction c c' c.now.val (decide (eceCut c sg)) = _
    rw [decide_eq_true hcut, TcpLayerTopEceCutReaction.quietReaction_of_ru_ne hru, vcong]
  obtain ⟨net', -, -, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  obtain ⟨hece, hmay, hred⟩ := TcpLayerTopEceCutReaction.eceCut_facts (seg := arv.segment)
    hmatch0 hrec.records.2.1 hft (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
    (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv
      (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0))
    rfl rfl rfl
    (TcpLayerTopReducedWindowCut.sentNew_le_of_trace (net := net') htr hmatch0 hft
      (Nat.lt_of_lt_of_le hiu env.una_le_max) env.una_le_max env.flight_le)
    hseg hcut
  have notEnter : ∀ q, entersFastRecovery inc.agreed (entries inc.log)
      (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) = false :=
    fun q => not_entersFastRecovery_of_quiet env hmatch0 hrec.records.1 hft hiu hestL hseg rfl hack hsyn
      hquietc hnf
  refine ⟨fun q optUrg => ?_, fun q _ hfr => ?_⟩
  · rw [hrs_eq]
    have hsmssCap : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
          (entries inc.log ++
            [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
              (ce && ecnOn c) q none) m]) := by
      simpa [headEs, optEntry] using hrb.smss_cap hestL hrr (ce && ecnOn c) none none none q
    intro offer handed
    refine TcpLayerTopDataGeneralGoReactCong.same_ack_record_step (config.receive_bytes (slotRecordId at_ c)) key net
      (optUrg := optUrg) (reduced := true)
      (bufLaw laws) (runsLaw laws) env hmatch0 hiu hgo hseg rfl hack hsyn
      hnoadv (fun h hf ⟨a, b, g⟩ =>
        hquietc h ⟨a, b, g, TcpLayerTopDataGeneralGoReact.fin_bne_false hseg hf⟩) hrecKept htime
      (fun _ henter => by rw [notEnter q] at henter; cases henter)
      (fun _ => ?_) hsmssCap
    set xq := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none with hxq
    obtain ⟨h1, h2, h3, h4⟩ := TcpLayerTopEceCutReaction.canReduce_of_row
      (x := xq)
      hmatch0 rfl (fun h => by
        rw [lastAck_takesText_receive hmatch0 hest hrfin] at h
        cases h)
    have hproj : proj (entries inc.log ++ Entry.received xq m ::
          optEntry optUrg (fun n => Entry.report xq.t (.urgent n))) =
        inc.proto ++ [Event.received xq] := by
      rw [show entries inc.log ++ Entry.received xq m ::
            optEntry optUrg (fun n => Entry.report xq.t (.urgent n)) =
          (entries inc.log ++ [Entry.received xq m]) ++
            optEntry optUrg (fun n => Entry.report xq.t (.urgent n)) by simp,
        (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix inc.agreed _ xq.t optUrg).1,
        TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received]
      rfl
    dsimp only
    rw [hproj]
    refine ⟨h1, h2, h3, h4, Or.inr ⟨inc.proto, xq, rfl, rfl⟩, (entries inc.log).length, by simp, ?_,
      Or.inr (Or.inr (Or.inr ⟨xq, m, ?_, rfl, hece, ?_, ?_⟩))⟩
    · intro k hk hk2 t' heq
      obtain ⟨d, rfl⟩ : ∃ d, k = (entries inc.log).length + 1 + d :=
        ⟨k - (entries inc.log).length - 1, by omega⟩
      rw [show ∀ (a : Entry Msg) (o r : List (Entry Msg)),
          entries inc.log ++ a :: o ++ r = entries inc.log ++ a :: (o ++ r) from
            fun a o r => by simp,
        List.getElem?_append_right (by omega),
        show (entries inc.log).length + 1 + d - (entries inc.log).length = d + 1 by omega,
        List.getElem?_cons_succ] at heq
      have hmem2 := List.mem_of_getElem? heq
      cases optUrg <;> simp [optEntry] at hmem2
    · rw [show ∀ (a : Entry Msg) (o r : List (Entry Msg)),
          entries inc.log ++ a :: o ++ r = entries inc.log ++ a :: (o ++ r) from
            fun a o r => by simp,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · rw [List.take_append_of_le_length (by simp), TcpLayerTopDataProcTail.take_append_head_react]
      exact hmay
    · rw [List.take_append_of_le_length (by simp), TcpLayerTopDataProcTail.take_append_head_react]
      exact hred
  · exfalso
    unfold fastRetransmitRecord at hfr
    rw [show entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) m] =
        entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) m ::
            [] from rfl,
      TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ [] rfl (fun _ he => nomatch he)] at hfr
    dsimp only at hfr
    rw [TcpLayerTopDataProcTail.take_append_head_react, notEnter q] at hfr
    cases hfr

#print axioms quiet_cut_step_and_latch_tail

/-- `quiet_cut_step_and_latch_tail` on an ESTABLISHED row (ISS < SND.UNA from
`RowsInv.syn_una_iss_sync`, no received FIN). -/
theorem est_quiet_cut_step_and_latch_tail
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hest : c.state = .Established)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion)
    (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit) (est2 : c2.state = c.state)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hcut : eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (∀ q, rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
          m]) = true →
      c.congestion.recovery = .Fast) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hiu : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  exact quiet_cut_step_and_latch_tail (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0
    hrec env hnow hseg hnet hrr (Or.inl hest)
    (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hiu
    (hRows.est_recv_fin at_ c hslot hest) hsyn hack hnoadv hgo vsend vcong tagr tecn sameTimer
    est2 hquietc hrecKept hcut

#print axioms est_quiet_cut_step_and_latch_tail

/-- **`ReactionStep` and the fast-retransmit latch of an ESTABLISHED quiet ACK with an ECN-Echo
cut** (SEG.ACK below SND.UNA, or at it and not the third duplicate ACK; recovery state kept):
`quiet_cut_step_and_latch_tail` with the receive tail's facts
(`go_slice_ack_view_with_retransmit`, `go_slice_ecn_tail`). -/
theorem est_quiet_cut_step_and_latch
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hiu : c.send.iss.val < c.send.una.val) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hcut : eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (∀ q, rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
          m]) = true →
      c.congestion.recovery = .Fast) := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega)
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  have est2' : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env hest hgo
      posLift).trans (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  exact quiet_cut_step_and_latch_tail (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm
    hmatch0 hrec env hnow hseg hnet hrr hest hkf1 hiu hrfin hsyn hack hnoadv hgo vsend vcong tagr tecn
    sameTimer est2' hquietc hrecKept hcut

#print axioms est_quiet_cut_step_and_latch

end TcpLayerTopDataArriveOtherGoEceCut
