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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.AdvAck
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Rtt
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopCloseArrivePeerFinResidual: the RTO estimate after a general peer FIN receive (other_fin) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey}

section PerSlice

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ### The RTO estimate after a general peer-`<FIN>` receive (`other_fin`) -/

/-- **SYN acknowledgment after a processed ACK** (`sndStep`): our SYN counts as acknowledged
after the segment exactly when it did before, or SND.UNA was ISS and the segment acknowledges
something new. -/
theorem synAcked_snoc_rx_acksNew (a : Agreed) (p : List Event) (x : Rx)
    (hproc : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true) :
    (sndState a (p ++ [.received x])).synAcked =
      ((sndState a p).synAcked ||
        ((sndState a p).iss == some (sndState a p).una && acksNew a p x)) := by
  have e := (TcpLayerTopDataGeneralGoAckObs.observers_after a p x [] (fun _ h => by cases h)).1
  rw [List.append_nil] at e
  unfold acksNew
  rw [e]
  unfold sndStep
  dsimp only
  have hc : (x.d.action == .process && x.seg.header.flags.ack &&
      (sndState a p).iss.isSome) = true := by simp [hproc, hack, hiss]
  simp only [hc, ↓reduceIte]
  by_cases hadv : (lt32 (sndState a p).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState a p).nxt) = true
  · simp only [hadv, ↓reduceIte]
    rw [Bool.and_eq_true] at hadv
    rw [hadv.1]
  · rw [Bool.not_eq_true] at hadv
    simp only [hadv, Bool.false_eq_true, ↓reduceIte, TcpLayerTopDataGeneralGo.not_lt32_of_eq rfl]

/-- **An entry that is no RTT sample, clearing or timeout keeps the RTO state** when it leaves
`established` as it was: the only other change of `rtoStep` is the re-initialisation of RFC 6298
section 5 rule (5.7), at the entry that establishes the connection. -/

variable {cookieKey : Option TcpCookieKey}
theorem rtoAfter_snoc_est_eq {Message : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (e : Entry Message)
    (hkind : (match e with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True))
    (h : established a (proj (tr ++ [e])) = established a (proj tr)) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  dsimp only
  rw [h]
  generalize established a (proj tr) = b
  cases b <;> cases e <;> simp at hkind ⊢

/-- **Reaction entries without an RTT sample keep the RTO state**, established or not: they
add only `cwndReduced` protocol events, which leave `established` as it was. -/
theorem rtoAfter_append_reactions (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, ReactEntry e) (hno : ∀ e ∈ es, e.isRtt = false) :
    rtoAfter p a (tr ++ es) = rtoAfter p a tr := by
  have hestEq : ∀ (tr' es' : List (Entry Msg)), (∀ e ∈ es', ReactEntry e) →
      established a (proj (tr' ++ es')) = established a (proj tr') := by
    intro tr' es' hes'
    rw [TcpProtoSpec.SendStream.proj_append]
    unfold established peerSyn
    rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes'),
      TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ (cwndOnly_proj hes')]
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    have hpre : ∀ y ∈ pre, ReactEntry y := fun y hy => hes y (List.mem_append_left _ hy)
    have hpre' : ∀ y ∈ pre, y.isRtt = false := fun y hy => hno y (List.mem_append_left _ hy)
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    have he' := hno e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, rtoAfter_snoc_est_eq p a _ e (by
        rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
        · cases he'
        all_goals trivial)
      (hestEq _ [e] (fun y hy => by rw [List.mem_singleton] at hy; rw [hy]; exact he)),
      ih hpre hpre']

/-- **`RtoEst` of the row after a general peer-`<FIN>` receive** in ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 (text with the FIN, or a FIN held beyond RCV.NXT), for a receive tail that keeps the
ACK check's RTT state (`TailKeep c2 c'`), the RTT sample the run's (`rttOf`), any urgent report,
congestion record and window cut, and reactions at the arrival's time without a sample:
- an advancing ACK past our SYN: the ACK check's sample (`peerFin_est_adv_ack_stage`,
  `advancing_ack_rto_sync`);
- the ACK of our SYN (FIN-WAIT-1 at SND.UNA = ISS): the handshake's RTT state ended, then the
  sample (`arrive_ack_with_syn_observation_spec`, `establishing_ack_rto_sync`);
- an ACK of nothing new: the ACK check and the tail keep the estimator
  (`peerFin_nonAdv_c2_kept`), and the receive and its reactions keep the RTO state of the log,
  established or not (`synAcked_snoc_rx_acksNew`, `rtoAfter_snoc_est_eq`,
  `rtoAfter_append_reactions`). -/
theorem peerFin_other_rtoEst {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32}
    {optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst3 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hlo : c.send.una.val - c.send.max_window.val ≤ ack.val) (hhi : ack.val ≤ c.send.max.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (htk : TcpLayerTopRowRecovery.TailKeep c2 c')
    (hrs : ∀ e ∈ rs, (Reaction e ∧ e.time = c.now.val) ∧ e.isRtt = false) :
    let x := openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m ::
      (burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs))) := by
  intro x
  have hopen : IsOpenDataState c.state := by
    rcases hst3 with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot (open_data_state6 hopen)
      (by rw [hcs_nm]; simp) hmatch0
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnewEq : acksNew inc.agreed inc.proto x = decide (c.send.una.val < ack.val) :=
    peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift _ _ _
  have hsaEq := synAcked_snoc_rx_acksNew inc.agreed inc.proto x rfl hack hiss_some
  have hpsEq := (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1
  have hestEq : established inc.agreed (inc.proto ++ [.received x]) =
      ((sndState inc.agreed inc.proto).synAcked ||
        ((sndState inc.agreed inc.proto).iss == some (sndState inc.agreed inc.proto).una &&
          acksNew inc.agreed inc.proto x)) := by
    unfold established; rw [hpsEq, env.peer_syn, hsaEq]; rfl
  have hestL_eq : established inc.agreed inc.proto = (sndState inc.agreed inc.proto).synAcked := by
    unfold established; rw [env.peer_syn]; rfl
  have hrsR : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he => (hrs e he).1
  have hrsN : ∀ e ∈ rs, e.isRtt = false := fun e he => (hrs e he).2
  let es2 : List (Entry Msg) := burstEs x.t none optUrg optCong emitCwndRed ++ rs
  have hes_split : burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs =
      TcpLayerTopDataProcBurst.optEntry (rttOf c sg.stamps ack tv) (Entry.rtt x.t) ++ es2 := by
    simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
  have hes2R : ∀ e ∈ es2, ReactEntry e := burstEs_react hrsR
  have hes2N : ∀ e ∈ es2, e.isRtt = false := burstEs_nortt hrsN
  by_cases hadv : c.send.una.val < ack.val
  · by_cases hui : c.send.una = c.send.iss
    · -- the ACK of our SYN: the old log is not established, the arrival establishes it
      have hnest : established inc.agreed inc.proto = false := by
        rw [hestL_eq, hss0.2.2.2.1, hui]; simp
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
        rw [hestEq, hss0.2.2.2.1, hss0.1, hss0.2.1, hnewEq, decide_eq_true hadv, hui]; simp
      have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      obtain ⟨_step2, c2', hrun2, syn⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift
          (TcpEffect.AckInside.of_window_unacked hui hlo hhi) env.state env.cold
          env.send_buf env.flight.planning env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight'
      rw [hgo] at hrun2
      obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
      obtain ⟨xr, valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := syn hui hadv
      have e_rtt : c'.incarnation.rtt = c2.incarnation.rtt := htk.rtt
      rw [← hc2, ← e_rtt] at obs
      have htvx : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst xr = ok tv := by
        rw [TcpLayerTopHandshakeSynRecvGoRtt.tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
      have hnative : rttOf c sg.stamps ack tv =
          (TcpLayerTopCloseArriveAckSpec.ackRttSample xr sg.stamps ack tv).map
            fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
        rw [TcpLayerTopHandshakeSynRecvGoRtt.ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
        exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv
      rw [hes_split]
      exact fun _ => (TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync
        (l' := []) (nm' := 0) (x := x) (m := m) (t := x.t) (es2 := es2)
        hmatch0 hft hnest hestAfter hes2R hes2N began cfg obs htvx hnative
        (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft)).2
    · -- an advancing ACK past our SYN: the ACK check's sample
      have hiu : c.send.iss.val < c.send.una.val := by
        have := env.iss_le_una
        have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
        omega
      have hnacked : (match c.send.fin with
          | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
          | _ => false) = false ∨ c.state = .FinWait1 := by
        rcases hst3 with hE | hF1 | hF2
        · left; rw [hRows.est_fin_none at_ c hslot hE]
        · exact Or.inr hF1
        · exfalso
          obtain ⟨hum, -⟩ :=
            TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hF2
          rw [hum] at hadv; omega
      obtain ⟨-, -, -, -, -, -, hobs⟩ := peerFin_est_adv_ack_stage env hnacked hlift hadv hhi hgo
      have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c sg.stamps ack c'.rtt env.rtt_valid := by
        rw [htk.rtt]; exact (hobs hiu).2
      have hestL : established inc.agreed inc.proto = true := by
        rw [hestL_eq, hss0.2.2.2.1]; exact decide_eq_true hiu
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
        rw [hestEq, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      rw [hes_split]
      exact fun _ => (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
        (l' := []) (nm' := 0) (x := x) (m := m) (t := x.t) (es2 := es2)
        hmatch0 hft hestL hestAfter hes2R hes2N observed htv
        (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
        (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft)).2
  · -- an ACK of nothing new: no sample, the estimator and the RTO state kept
    have hrn : rttOf c sg.stamps ack tv = none := by simp [rttOf, hadv]
    have hrtt : c'.rtt = c.rtt :=
      htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
        (Or.inl hfin) hgo hlift hadv).1
    have hnew_f : acksNew inc.agreed inc.proto x = false := by
      rw [hnewEq]; exact decide_eq_false hadv
    have hestRx : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
        established inc.agreed (proj (entries inc.log)) := by
      rw [TcpLayerTopDataRfcRx.proj_snoc_received]
      show established inc.agreed (inc.proto ++ [.received x]) = established inc.agreed inc.proto
      rw [hestEq, hestL_eq, hnew_f]; simp
    have hesR : ∀ e ∈ burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs,
        ReactEntry e := burstEs_react hrsR
    have hesN : ∀ e ∈ burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs,
        e.isRtt = false := by
      rw [hrn]; exact burstEs_nortt hrsN
    intro _
    show RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries (procInc inc (Entry.received x m ::
        (burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs))).log)).estimate
    rw [procInc_entries, show ∀ (A : List (Entry Msg)) (b : Entry Msg) (B : List (Entry Msg)),
        A ++ b :: B = (A ++ [b]) ++ B from fun _ _ _ => by simp,
      rtoAfter_append_reactions _ _ _ _ hesR hesN,
      rtoAfter_snoc_est_eq _ _ _ _ trivial hestRx, hrtt]
    exact hrec.1.rto_est_sync hft

#print axioms synAcked_snoc_rx_acksNew

#print axioms rtoAfter_snoc_est_eq

#print axioms rtoAfter_append_reactions

#print axioms peerFin_other_rtoEst

end PerSlice

end TcpLayerTopCloseArrivePeerFinResidual
