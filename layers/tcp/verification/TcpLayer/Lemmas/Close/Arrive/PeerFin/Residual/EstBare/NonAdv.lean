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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Fin.Log
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Recv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.State
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Timers.PeerFinInOrderTimers
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Timers.PeerFinInOrderTsAndProbes
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BareFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRetransmitArmed
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPinAdv
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Go.Bare
import TcpLayer.Lemmas.Data.General.OpenBranch.Forgotten

/-! # TcpLayerTopCloseArrivePeerFinResidual: ESTABLISHED bare in-order FIN on a non-advancing ACK: ProcRowOk -/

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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Discharged `Established → CloseWait` non-advancing in-order `<FIN>` (text or none, `c'.recv.fin = true`) `ProcRowOk`**
(covers BOTH `est_bare_same_ack` where `ack = c.send.una` AND `est_bare_old_ack` where
`ack.val < c.send.una.val`): discharges `AdvReactionOk` (on `optCong = none`), ALL 34 outer
`ProcRowOk` fields, and **55/59 `RowMatchesInc` fields** (`rto_sync`, `last_send_rto`, `karn_sync`,
`urgent_sync`, `alive_sync` from `hpr_off` + `hzwp`, `owed_sync` from the owed ACK's serial
window, `ts_sync`, all 5 receive fields, `snd_sync`, `state_sync`, `no_pending_obl`, and
`retrans_sync` and `retrans_timer_ge_lastSend` from the same-ACK walk), leaving only `cong_sync`,
`ecn_sync`, and `ReactionStep` (`hzwp` from `proc_zwp`). -/
theorem peerFin_est_bare_nonAdv_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established) (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (htaken : c'.recv.fin = true)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hnow_le : c.now.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let rs := pinReaction c c2 c' ack sg c.now.val
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false) rs) :
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let es : List (Entry Msg) := burstEs x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
        x m none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
    (open_data_state6 hopen) (by rw [hcs_nm]; simp) hmatch0
  have hstep := @hleaf
  -- the witnesses: no congestion record in the burst; after it the SACK entry's loss reaction
  -- when the ACK check enters recovery, the same-ACK quiet reaction otherwise (`pinReaction`)
  let rs := pinReaction c c2 c' ack sg c.now.val
  have hrs_all : ∀ e ∈ rs, (Reaction e ∧ e.time = c.now.val) ∧ e.isRtt = false :=
    (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).1
  have hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he => (hrs_all e he).1
  have hrs_nortt : ∀ e ∈ rs, e.isRtt = false := fun e he => (hrs_all e he).2
  have hreact_full : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
      (entries inc.log) (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)
      m none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false (inc.own.any Ev.isRebuilt) :=
    peerFin_nonAdv_advReactionOk_urg hmatch0 env hft hiss_max hseg hack hgo hlift hnadv _
  refine ⟨none, false, rs, hreact_full, hrs, hstep, ?_⟩
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
  let es := burstEs x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false ++ rs
  let rest := advRest (slotRecordId at_ c) x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  have hes_nortt : ∀ e ∈ es, e.isRtt = false := burstEs_nortt hrs_nortt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', _, hearly0, hrep', hgen, hends', _, _, hnow', _, _, hbuf_k⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
  have hrfin' : c'.recv.fin = true := htaken
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrq, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env (Or.inl hest)
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
      none (Bool.or_eq_true_iff.mpr (Or.inl hready))
  obtain ⟨hring_in, hearly_cap_in, hearly_runs_in, -, hirs_in, hedge_in, hnext_ge_in,
      hnext_le_in⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_ring hRows hslot hmatch0 env (Or.inl hest)
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hgo hrun htaken
  obtain ⟨hcw_st, _, _, _, hst_sync, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_est_in_order_state_sync hrel hR hRows hslot
      hcs_nm hmatch0 env hest hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks
      hgo hrun htaken none hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack_le, hack_arm, htw_kao', hon_pr, hpa_eq⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inl hest)
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
      htaken (fun h => by rw [hest] at h; cases h)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun _ hs => by rw [hfin_none] at hs; cases hs
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hntw' : c'.state ≠ .TimeWait := by rw [hcw_st]; intro h; cases h
  have hcong' := peerFin_est_bare_nonAdv_cong_sync (l' := l ++ procEv (slotRecordId at_ c) inc.pair
      (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none) m ::
      advRest (slotRecordId at_ c) c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false (pinReaction c c2 c' ack sg c.now.val))
    (nm' := slotRecordId at_ c) (m := m) (bts := bts) (ceHon := arv.ce && ecnOn c)
    hmatch0 hrec env hiu hseg hack hfin hgo htk hlift hnadv (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      (Or.inl hest) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  obtain ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩ := peerFin_nonAdv_rto_last_karn_urgent
    (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (m := m) (bts := bts) hRows hslot hopen hmatch0
    env hseg hack (Or.inl hfin) hgo htk hlift hnadv hiss_max hestL hready hes hes_nortt hrec.1.rto_est_sync
  obtain ⟨hts', hpr_off_eq⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hseg hrst hsyn
    hack hfin hverd hbytes hchecks hgo hrun htaken hst'3
    (arv.ce && ecnOn c) [] none hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  -- The zero-window probe answer (RFC 9293 section 3.8.6.1): from the old row's probe record
  -- (`RowReads.probe_sync`), the ACK stage's answer and the new row's window read against the
  -- log with the receive appended (`proc_zwp`); the receive tail keeps the answer and the window.
  have hzwp : (c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
      (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
        TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true := by
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have hiu' : c'.send.iss.val < c'.send.una.val := by
      have := congrArg UScalar.val g_iss; omega
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw' hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.2.1.probe_sync hft hwnd hntw'
  have halive' : Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩)
      (TcpLayerTopDataGeneralGo.go_forgets_keep_alive hseg hrst hsyn hack hchecks hgo hrun)
      (fun _ => hzwp)
  have howed' : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_bare_owed_sync hmatch0 env hft hgo htk
      (fun h => by
        have o_un := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      hnext_ge_in hnext_le_in
      hedge'
  have hrecv' := TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hseg
    hrst hsyn hack hfin hverd hbytes hdata hgo hrun htaken none (Bool.or_eq_true_iff.mpr (Or.inl hready)) hes
  -- `retrans_sync` and `retrans_timer_ge_lastSend` on an ACK of nothing new, as on CLOSE-WAIT
  -- (`peerFin_closeWait_dup_procRowOk`): the shared same-ACK walk (`same_ack_retrans_walk`) and
  -- `same_ack_retrans_sync_row`; the stage's kept-or-armed retransmission timer past the last
  -- send plus its RTO. Our FIN is unsent, so the ACK stage keeps its row; the receive tail keeps
  -- the retransmission state, the send record, the outstanding time and the timer.
  obtain ⟨-, hout_since⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_early_and_outstanding hRows hslot hmatch0 env (Or.inl hest)
    hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
  have hrt_c2 : c'.timers.retransmit = c2.timers.retransmit := (hntw_t hntw').1
  obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift0
  have hack_eq0 : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
  rw [hack_eq0] at hlo0 hhi0
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hrange : TcpEffect.AckInside c ack :=
    TcpEffect.inside_of_go _ _ _ _ hgo hlift
  have k_una : c'.send.una = c.send.una := by
    obtain ⟨ack', step', c2', hstep', hlift', hout, hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
    have hrangeInside : TcpEffect.AckInside c ack :=
      TcpEffect.AckInside.of_out hout (by intro h; cases h)
    have huna2 := (hin2' hrangeInside).una_after
    rw [htk.send, huna2]; simp [hnadv]
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    obtain ⟨w_zero, w_nz⟩ :=
      TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
        (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) (Or.inl hest) hgo hlift
        (Nat.le_of_not_lt hnadv)
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hiu' : c'.send.iss.val < c'.send.una.val := by rw [g_iss, k_una]; exact hiu
    have hum' : c'.send.una.val ≤ c'.send.max.val := by rw [k_una, g_max]; exact env.una_le_max
    have hss1 := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
    have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
      rw [proto_procInc inc x m []]; exact List.append_nil _
    have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
    rw [hp1, ha1] at hss1
    have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      rw [hss1.2.2.2.1]; exact decide_eq_true hiu'
    have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat c.send.una.val := by
      rw [hss1.2.1, k_una]
    have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
        decide (c'.send.window = 0#u64) := by
      have hadz := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw'
        hiu' hum'
      unfold zeroWindowRegime
      rw [hsa1, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq]
      exact hadz
    exact TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row hmatch0 hft
      (by rw [hest]; intro h; cases h) (Nat.le_of_lt hiu) env.una_le_max env.flight_le k_una g_max hidle'
      (by simpa only [decide_eq_true hiu] using hsa1) huna1
      (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1) hack hsyn rfl rfl hes
      (fun flight _ hz => by
        rw [htk.retrans, hout_since]
        exact w_zero flight hiu (by rwa [htk.send] at hz))
      (fun h0 h1 => by
        rw [htk.retrans, hout_since]
        exact w_nz.1 h0 (by rwa [htk.send] at h1))
      (fun _ before => (Nat.not_le_of_lt hiu before).elim)
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) ack hlift hrange env.state env.cold
        env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    have hc2r : c2 = r := (r_after.1 (by simp [hfin_none])).2
    obtain ⟨-, -, -, ⟨hrt, -⟩, -⟩ := r_same hnadv
    dsimp only [Fld.holds]
    intro _ running houts t0 r0 last
    have hlog : entries (procInc inc (.received x m :: es)).log =
        (entries inc.log ++ [Entry.received x m]) ++ es := by
      rw [procInc_entries]; simp
    have hag : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
    rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes hes_nortt,
      TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (Entry.received x m) _ trivial
        (synRtoReinit_false_of_established _ hestL), k_una] at last
    rw [k_una] at houts
    have hk_max := congrArg UScalar.val g_max
    have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
        true :=
      TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
        c.send.una.val (by rw [hss0.1]; rfl) hss0.2.1 hss0.2.2.1 (Nat.le_refl _)
        (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
    have hr0' : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
      hmatch0.last_send_rto hft hestL _ t0 r0 hout_old last
    have hrto_old := ((hmatch0.rto_sync hft).1)
    have hrt' : c'.timers.retransmit = r.timers.retransmit := by rw [hrt_c2, hc2r]
    rcases hrt with kept | armed
    · have hold : c.timers.retransmit ≠ seq.FAR := by
        rw [← kept, ← hrt']; exact running
      have h0 := hmatch0.retrans_timer_ge_lastSend hft hold (by omega) t0 r0 last
      rw [hrt', kept]
      exact h0
    · obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
      have sentBy : t0 ≤ c.now.val := het ▸ htime e he
      have deadline : (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val
          = r.timers.retransmit.val := by rw [armed]
      rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
        at deadline
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar] at deadline
      have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
        intro hv
        apply running
        rw [hrt']
        apply UScalar.eq_of_val_eq
        rw [hv, hfar]
      have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by
        have _rtt_0 : c.rtt.rto.val = c.incarnation.rtt.rto.val := rfl
        omega
      have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      rw [hrt']
      linarith [hr0', hrto_old]
  -- `ecn_sync`: the same-ACK walk, in and outside a SACK entry (`peerFin_nonAdv_ecn_sync`)
  have hecn' : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hes_eq : es = TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (fun n => Entry.report x.t (.urgent n)) ++ rs :=
      burstEs_urg_eq _ _ _
    rw [hes_eq]
    have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
        (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hcex : x.d.ceHonored =
        ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
      (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
        (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
        (fun hc hecn =>
          TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
    exact peerFin_nonAdv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
      env hmatch0 (Or.inl hest) hseg hsyn hfin hgo hlift hnadv g_agr k_una g_max hfin'
      (htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
        (Or.inl hfin) hgo hlift hnadv).1)
      (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
        (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw))
      (fun _ => hrt_c2) (fun htw => absurd htw hntw') hiss_max hestL hready rfl hcex rfl
      (peerFin_nonAdv_una_kept (mem := mem) (laws := laws) env hmatch0 hft hiss_max hseg hack hgo
        hlift hnadv _ _ _)
      hrb.ecn_off_quiet hrb.ecn_may_mark
      g_iss (by rw [hcw_st]; intro h; cases h) hrec.2.1.fin_past_iss
      (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
      hrec.2.1.fast_una_le htk.congestion (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
  -- The urgent report of the run (any URG): `peerFin_in_order_urgent`.
  obtain ⟨hurgOk, hurgNew, -, -⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent
    (bts := bts) hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hseg hrst hsyn hack hfin hverd
    hbytes hchecks hgo hrun htaken (arv.ce && ecnOn c) [] none
  have hmatch' := peerFin_rowMatchesInc_arm (shiftOff := hrec.2.1.shift_off) (hbare := TcpLayerGoReply.emptyOutside_fin hfin)
      (hsc := by
      -- `stream_closed`: the pinned reaction of an ACK of nothing new
      dsimp only
      have hntw : c.state ≠ .TimeWait := by rw [hest]; intro h0; cases h0
      have hncl : c.state ≠ .Closing := by rw [hest]; intro h0; cases h0
      have hnss : c.state ≠ .SynSent := by rw [hest]; intro h0; cases h0
      have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
      exact TcpLayerTopStreamClosedPeerFin.sc_pin_nonAdv
        (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none) env hmatch0
        hrec.2.1 hft hntw hncl hnss hestL hiu hseg
        (Or.inr (TcpLayerTopStreamClosedPeerFin.fin_u8_of hseg hfin)) hgo hlift hnadv
        htk.congestion
        (TcpLayerTopStreamClosedPeerFin.ru_of_tail (peerFin_tail_ecn env hseg hrst hsyn hack hverd
          hchecks hgo hrun (by rw [hrecv2]; exact env.next_lim)
          (by rw [← htk.reopen]; exact hftw))) _ _) (r := r_evs) (hrecv_move := ⟨hnext_ge_in, hedge_in⟩) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) none
    (fun _ h => by cases h) hrq
    (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hest]; intro h; cases h) hmatch0 env offers)
    hurgOk hurgNew
    hreact_full hrs hstep hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' hunack_le
    (peerFin_ackArm_of_tw (fun htw => absurd htw hntw') hack_arm) (fun htw => absurd htw hntw')
    htw_kao' (fun htw => absurd htw hntw') (fun hcl => by rw [hcw_st] at hcl; cases hcl)
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun _ _ => burst_single (Or.inl ⟨rfl, pinReaction_single⟩))
    (fun hui _ => by
      rcases (hRows.syn_una_iss_sync at_ c hslot (by rw [hest]; trivial)).2 hui with s | s | s | s <;>
        rw [hest] at s <;> cases s)
  obtain ⟨hearly_rows, _⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_early_and_outstanding hRows hslot hmatch0 env (Or.inl hest)
    hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
  refine ⟨?_, hrtoEst',
    (fun t y h => pinReaction_loss_una c c2 c' ack sg c.now.val t y h)⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' hrep' hring_in
    hearly_cap_in hearly_runs_in hirs_in hedge_in hnext_ge_in
    hnext_le_in
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcw_st] at h <;> cases h),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl (fun htw => absurd htw hntw')
    (fun _ => ⟨(hntw_t hntw').2.2.2.1, (hntw_t hntw').2.2.2.2⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk (by rw [hcw_st]; nofun)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le hnow' hrhi hrlo
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 hgo).recv_kept
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 hgo).recv_kept
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end c2 sg _)
      (fun hntw => (hntw_t hntw).1))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le howes'
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 hgo).recv_kept
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))

end PerSlice

#print axioms peerFin_est_bare_nonAdv_procRowOk

end TcpLayerTopCloseArrivePeerFinResidual
