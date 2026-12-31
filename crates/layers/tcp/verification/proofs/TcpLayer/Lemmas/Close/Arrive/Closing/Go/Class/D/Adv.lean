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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassAEcn
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassBAdvOut
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstAdvCutReactionOk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncSliceCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuiltKeyless

/-! # Class D on an advancing ACK (`TcpLayerTopCloseArriveClosingGoClassDAdv`)

An advancing ACK (SND.UNA < SEG.ACK) on a CLOSE-WAIT, CLOSING or LAST-ACK row, both rows
outside fast recovery, with the ECN-Echo cut (`eceCut`, RFC 3168 section 6.1.2): `handle_ece`
lowers cwnd and ssthresh, and `advance_una_cold` with ECN-Echo keeps cwnd (no growth on the
ACK), so the receive records a congestion state at most the old one, then `cwndReduced`.

* `TcpLayerTopCloseArriveClosingGoClassDAdv.classD_adv_out`: the record that does not raise cwnd
  adds nothing to the growth budgets (`adv_cut_reaction_ok_core`, either controller), then
  `cwndReduced` (`adv_reaction_ece_cut`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveClosingGoClassDAdv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopCloseArriveClosingGoClasses

section Classes

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws (config.places (slotRecordId at_ c)) key cookieKey deviceMtu s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf (runsLaw laws) c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- **Not LAST-ACK with our FIN acknowledged after an advancing ACK** on the Go path: a LAST-ACK
row whose ACK covers our FIN closes, which `Go` excludes (`close_go_keep_any`: TIME-WAIT is
entered only from CLOSING), so SND.UNA after the arrival (the lifted ACK, `adv_tail`) stays at
or below our FIN (`fin_sent_iff`, `state_flags_snoc_process_open_nofin`). -/
theorem adv_lastAck_ofa (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val) :
    lastAck inc.agreed (inc.proto ++ [.received X]) = true →
      ourFinAcked inc.agreed (inc.proto ++ [.received X]) = false := by
  intro hla
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hrfin := ctx_recv_fin H
  obtain ⟨rs1, hrs1, -, hrfd, -, hpf, -⟩ := H.match0.rcv_sync hft hnss
  rw [H.env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  obtain ⟨_, -, -, htr⟩ := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc
    hmem
  have hq0 : rs.queued = [] :=
    TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone
      htr.events_ok H.env.rcv (hrfd.trans hrfin)
  obtain ⟨-, -, hpf', -⟩ :=
    TcpLayerTopDataProcRfc.receive_snoc_process_after_fin inc.agreed inc.proto X rs H.env.rcv
      (hrfd.trans hrfin) (hpf.trans hrfin) (by rw [hq0]; rfl)
  obtain ⟨hfa1, hla1, -, -⟩ :=
    TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto X hpf'
  obtain ⟨-, -, la0, -⟩ := H.match0.state_sync hft
  rw [hla1, la0] at hla
  have hLA : c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] at hla
    · simp at hla
    · simp at hla
    · exact h0
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any (bufLaw laws) (runsLaw laws)
    H.env H.st hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match H.match0 hrfin)
    hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  obtain ⟨-, hunaq, hack_le, -, -, -, -, -, -, hc'una⟩ := adv_tail H hiu hadv
  have hntw' : c'.state ≠ .TimeWait := fun h0 => by
    have := k.to_tw h0
    rw [hLA] at this; cases this
  rw [hfa1]
  cases hcf : c.send.fin with
  | Sent at' =>
    rw [(H.match0.fin_sent_iff hft).1 at' hcf]
    dsimp only
    rw [hunaq]
    have hnl : ¬ at'.val < c'.send.una.val := fun h0 => hntw' ((k.fin_acked at' hcf).mp h0)
    rw [hc'una] at hnl
    obtain ⟨hlo, hhi⟩ := TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot
      H.cs_nm H.match0 (Or.inr (Or.inl hLA)) at' hcf
    have hfl := H.env.flight_le
    rw [TcpLayerTopCloseArriveClosingGoMatch.lt32_ofNat_iff (by omega) (by omega)]
    simp [hnl]
  | None =>
    rw [(H.match0.fin_sent_iff hft).2 (Or.inl hcf)]
  | Queued =>
    rw [(H.match0.fin_sent_iff hft).2 (Or.inr hcf)]

/-- **`classD_adv_out`**: the ECN-Echo cut on an advancing ACK, both rows outside fast
recovery. The record is the row's lowered congestion state (`adv_ece_congestion`:
`handle_ece`'s `EceAckFrame`, then no growth), with `cwndReduced` justified by the ECN-Echo
receive (`adv_reaction_ece_cut` over `adv_reaction_ok_lower`); `cong_sync` is the ECN-Echo
view (`adv_cong_sync_of_ack_view_ece`) with `cwndReduced` after it
(`cong_sync_snoc_cwndReduced`); `ecn_sync` is `adv_ecn_cut`. -/
theorem classD_adv_out (H : CTX) (hD : ClassD c c2 sg ack) (hadv : c.send.una.val < ack.val) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr := by
  obtain ⟨hiu, hnf, hnf2, hcut⟩ := hD
  have hRows := H.rows
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  have hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc := H.recs
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have issMax := Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have hss0 := H.match0.snd_sync hft issMax
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [H.env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hkeep, hunaq, hack_le, hends, hhas, hlastw, hsend, hagr, hcold, -⟩ := adv_tail H hiu hadv
  have hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun h0 => hnf2 h0.1
  have hon : c.agreed.ecn = .On := TcpLayerTopEceCutReaction.eceCut_ecn_on hcut
  have hece : arv.segment.header.flags.ece = true := TcpLayerTopEceCutReaction.eceCut_ece hseg hcut
  have hece' : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true := by rw [← hseg.flags]; exact hece
  -- the ACK check's congestion state: the cut, no growth
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  obtain ⟨cg, hfr, -, hround, hc2, -⟩ := TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ TcpLayerTopDataGeneralGoAdvCongCc.adv_ece_congestion
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (runsLaw laws) H.env.iss_le_una H.env.sacked hlim H.env.cong hnsr hntw H.env.next_lim H.env.send_shift H.go
    H.lift hadv hack_le hnf hon hece' hnf2
  obtain ⟨fmss, -, -, -, fcw, fss, -⟩ := hfr
  have hlow : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val := by rw [hkeep, hc2]; exact fcw
  have hss_le : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val := by
    rw [hkeep, hc2]; exact fss
  have hms : c'.congestion.mss = c.congestion.mss := by rw [hkeep, hc2]; exact fmss
  -- the log: new data acknowledged, the RTT witness, the SMSS cap, `honce`
  have hnew : acksNew inc.agreed inc.proto X = true := by
    unfold acksNew
    rw [H.env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := H.env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := H.env.flight_le
    constructor <;> omega
  have hrtt := TcpLayerTopDataGeneralGoRttInputs.open_rtt_witness (tv := tv) H.match0 hrec.retry
    H.env hseg H.ackf H.go H.lift
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads hRows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 hrec H.net_eq H.syn
  have hcap := hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
    (sampOf (runsLaw laws) c sg.stamps ack tv) (rttOf (runsLaw laws) c sg.stamps ack tv) none []
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  obtain ⟨net', hnet', -, htr⟩ := (H.reads.1 _ H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hsynx : (X).seg.header.flags.syn = false := H.syn
  have hsyn' : (X).seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received X]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := X) H.reads
    H.match0.in_names hmem ⟨H.dst, H.src⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open (x := X) (m := m) H.match0 hrec.records.1 hft
    htr H.env.ts_now tsAfter H.env.snd_una H.env.snd_nxt H.env.una_le_max
    (by have := H.env.flight_le; omega) hadv hack_le hunaq htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows H.slot hft (H.match0.pair_eq hft)
      hnet' H.dst H.src)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received X, List.mem_singleton_self _, rfl⟩)))
    H.tsval
  have initial := TcpLayerTopDataArriveOtherGoEceCut.adv_cut_reaction_ok_core (config := config.places (slotRecordId at_ c))
    (key := key) (net := net) (x := X) (m := m) (optUrg := none) H.match0 H.env hft hiu hestL hnf
    hms hss_le hlow (by rw [hkeep, hc2]; exact hround) hnew hcap
    (fun r hr => hrtt bts (arv.ce && rxInWin c arv.segment && ecnOn c) [] r hr) honce
  -- the cut's facts
  obtain ⟨_, -, -, htrU⟩ := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc
    hmem
  have hsent := TcpLayerTopReducedWindowCut.sentNew_le_of_trace htrU H.match0 hft issMax
    H.env.una_le_max H.env.flight_le
  obtain ⟨hceX, hmay, hred⟩ := TcpLayerTopEceCutReaction.eceCut_facts H.match0 hrec.records.2.1 hft hnss
    (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hnsr) rfl rfl rfl hsent hseg hcut
  have hreact0 := TcpLayerTopEceCutReaction.adv_reaction_ece_cut (c := c) (sg := sg) initial
    (fun _ => ⟨TcpLayerTopEceCutReaction.canReduce_of_row H.match0 rfl (adv_lastAck_ofa H hiu hadv),
      hceX, hmay, hred⟩)
  rw [decide_eq_true hcut] at hreact0
  -- `cong_sync`: the ECN-Echo view, then `cwndReduced`
  have hcong0 := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_ece (bufLaw laws)
    (runsLaw laws) (l' := logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) true [])
    (nm' := NM) (m := m) (t := (X).t) (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (optUrg := none)
    H.env H.match0 hseg H.ackf H.go hft hnsr hntw hsend hkeep hends hcold hagr
    hhas hlastw hiu rfl H.lift hadv hunaq hnf hon hece hnf2
  have hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) true []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) true []) := by
    have heq : incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) true [] =
        procInc inc ((Entry.received X m ::
          (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
            [Entry.congestion (X).t (congOf c')])) ++ [Entry.wire (.cwndReduced (X).t)]) := by
      simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
        TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
    rw [heq]
    exact TcpLayerTopCloseArrivePeerFinResidual.cong_sync_snoc_cwndReduced hcong0
  refine ⟨_, _, _, out_of_parts (hloss := fun _ _ h => nomatch h) H hiu (close_go_retransmit_armed H) (some (congOf c')) true []
    (fun _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed
      inc.start.isReopened _) (no_third H hiu hnf2 _ _) hreact0 hcong ?_ ?_
    (adv_es_closed H _ true (Or.inl rfl))⟩
  rotate_left
  · -- `stream_closed`: the arrival closes its own closures (`rxClosed_cut_of_cong`: the cut's
    -- record within the cut, `adv_cut_cong`, then `.cwndReduced`)
    obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.adv_cut_cong (runsLaw laws)
      H.env.iss_le_una H.env.sacked hlim H.env.cong hnsr hntw H.env.next_lim H.env.send_shift H.go H.lift hadv
      hack_le hnf hcut
    rw [← hkeep] at bm bcw bss
    refine TcpLayerTopStreamClosedRxCut.rxClosed_cut_of_cong H.match0 hft hestL hiu
      H.env.una_le_max H.env.flight_le _
      (k := (TcpLayerTopDataProcBurst.optEntry (rttOf (runsLaw laws) c sg.stamps ack tv)
        (Entry.rtt (X).t) : List (Entry Msg)).length) (t := (X).t) (cv := congOf c') ?_ ?_ bcw bss
      ⟨(TcpLayerTopDataProcBurst.optEntry (rttOf (runsLaw laws) c sg.stamps ack tv)
        (Entry.rtt (X).t) : List (Entry Msg)).length + 1, (X).t, ?_⟩
    · cases rttOf (runsLaw laws) c sg.stamps ack tv <;>
        simp [burstEs, congOf, TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
    · show c'.congestion.mss.val = _
      rw [bm]
    · cases rttOf (runsLaw laws) c sg.stamps ack tv <;>
        simp [burstEs, TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
  intro hrto
  have h0 := adv_ecn_cut H hiu hadv hno_ent (fun _ => hmay)
    (by rw [decide_eq_true hcut]; exact hrto)
  rw [decide_eq_true hcut] at h0
  exact h0

#print axioms classD_adv_out

end Classes

end TcpLayerTopCloseArriveClosingGoClassDAdv
