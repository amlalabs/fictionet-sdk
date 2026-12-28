import TcpLayer.Lemmas.Row.Edge.GoEdge
import TcpLayer.Lemmas.OurSynsWs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.TakeWindowGoFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AdvancingAckUrgentSync
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail
import TcpLayer.Lemmas.Data.General.Go.EarlyLast
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.ColdMask
import TcpLayer.Lemmas.Data.General.Go.Host.Persist.GoSliceAckView
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Data.General.Go.Host.Rtt.GoSliceAdvancingRttObservation
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceSlotWf
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Slice.Arm
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Frame.Outer.OpenGeneralKeepsBinding
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceFlight
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Data.General.Go.Paced

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo TcpLayerTopDataGeneralGoHost
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry proto_procInc sndState_cwnd cwndOnly_proj)
open TcpLayerTopFrame (Fld rowMatchesInc_ofFields)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataProcBurst (optEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAdvRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}


theorem goStep_adv_rowMatch {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)} {es : List (Entry Msg)}
    {rest : List (CallsEv Msg)}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (_hHoldClock : EcnHoldClock c s.clock)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    -- the ACK `arrive_ack_with` selects advances SND.UNA
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (m : RecvMore)
    -- the record's new last log: the arrival and its reaction
    (hx : x = openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hinc' : inc' = procInc inc (Entry.received x m :: es))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
    (_hrest : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e))
    -- the run clears an active Karn marker with timestamps off only when this ACK covers it
    -- (RFC 6298 section 3: `sample_karn`)
    (_w_karn_covered : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val)
    -- the reaction's first entry is the run's own RTT sample (`ackRttSample`: the echoed
    -- timestamp, or Karn's timed segment), none when the run takes none; no later reaction
    -- entry is a sample
    (optRtt : Option Nat) (es2 : List (Entry Msg))
    (_hes_split : es = optEntry optRtt (Entry.rtt c.now.val) ++ es2)
    (_hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (_w_rtt_native : ∀ tv : U32, conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg.stamps
          c.incarnation.send.una ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    -- the old log's entries are no later than the row's clock
    (_htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    -- the native estimate contains the RFC 6298 estimate after the old log
    (_w_rtt_contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    -- the other fields of the processed row's match
    (hfields : ∀ f : Fld, f ≠ .snd_sync → f ≠ .edge_sync → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .karn_sync → f ≠ .in_names → f ≠ .pair_eq → f ≠ .early_above_next →
      f ≠ .receive_mss_ok → f ≠ .device_mss_sync → f ≠ .v6_device → f ≠ .smss_le_send_mss → f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_reopen_log → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max → f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack →
      f ≠ .syn_probe_unanswered →
      f ≠ .sent_le_now → f ≠ .fin_sent_iff → f ≠ .no_abort_call → f ≠ .fin_called_iff →
      f ≠ .settings_sync → f ≠ .path_room → f ≠ .our_syns_ws → f ≠ .rx_ack_window_sync →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_owed_rst →
      f ≠ .listening_eq → f ≠ .phase_eq →
      f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync →
      f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor → f ≠ .state_sync →
      f ≠ .live_sync → f ≠ .agreed_sync → f ≠ .ts_sync → f ≠ .ack_timer_unacked →
      f ≠ .ack_allowance_sync → f ≠ .sent_before → f ≠ .rto_sync →
      f ≠ .retrans_timer_ge_lastSend → f ≠ .retrans_sync → f ≠ .urgent_sync →
      f ≠ .last_send_rto → f ≠ .unacked_rx_le → f ≠ .probe_at_sync →
      f ≠ .early_last_newest → f ≠ .ka_owed_rxs_due → f ≠ .invalid_ack_sync →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    -- the other clauses of `ProcRowOk`
    (_h_pending_report_pullable : ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig
        inc'.agreed (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) →
      c'.reports.pending = true ∧ s'.reports_owed = true)
    -- the host clock after the call
    (_hclk : s.clock.val ≤ s'.clock.val) (_hnow' : c.now.val ≤ s'.clock.val)
    -- at SND.UNA = ISS, the fields the ACK of our SYN reads off the log it establishes
    (hissRow : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg →
      IssAdvRow deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c c' inc inc' x)
    (hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hsend_fields :
      Fld.written_eq.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) ∧
      Fld.send_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)))
    (hsb : Fld.sent_before.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hkarn : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hArm2 : Fld.ack_timer_unacked.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hrto_field : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hlast_send_rto : Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans_sync : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hurgent_sync : Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc') :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_rlo := (hwf.connected hft).rto_min
  have o_rhi := (hwf.connected hft).rto_max
  have o_kaf := (hwf.connected hft).keep_alive_from
  have o_us := (hwf.connected hft).una_since
  have o_os := (hwf.connected hft).retry_since
  have o_lh := (hwf.connected hft).last_heard
  have o_fin := (hwf.connected hft).fin_sent
  have hroom := (hwf.connected hft).window_storage
  have o_ps := (hwf.connected hft).probe_since
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have o_kam := hwf.keep_alive_ms_ok
  have o_utm := hwf.user_timeout_ms_ok
  have o_iff := hwf.idle_off_iff
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, (by rcases hest.1 with he | he <;> rw [he] <;> intro hh <;> cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  -- SND.UNA is past the ISS unless this is the ACK of our SYN (`IssAdv`): an ESTABLISHED row
  -- has its SYN acknowledged.
  have hsa_of : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg → c.send.iss.val < c.send.una.val := by
    intro hni
    have hkiss := hest.textIss_of hni
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    have hle0 := env.iss_le_una
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
    exact (hkiss.not_una_iss (fun he => by rcases hne heq with h | h | h | h <;> rw [he] at h <;> cases h) heq).elim
  have hshift_of := fun (hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg) =>
    TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hest.takesText.openEnvState
      (by rw [hcs_nm]; simp) hmatch0 (hsa_of hni) env.una_le_max
  -- The ACK stage: SND.UNA becomes `ack`, the rest of the send side's sequence
  -- numbers and the idle settings as they were.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout, hin2, -, -, -, htwk, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws)
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have a_iss := inRangeFacts.iss_kept
  have a_una := inRangeFacts.una_after
  have a_max := inRangeFacts.max_kept
  have a_now := inRangeFacts.clock_kept
  have a_idle := inRangeFacts.idle_kept
  have a_kam := inRangeFacts.keep_alive_ms_kept
  have a_utm := inRangeFacts.user_timeout_ms_kept
  have a_lh := inRangeFacts.last_heard_kept
  have a_kaf := inRangeFacts.keep_alive_from_kept
  have a_urg := inRangeFacts.urgent_send_kept
  have a_fa := inRangeFacts.fin_transition
  have a_after := TcpLayerTopDataGeneralGoTakesText.takesText_after_ack (ack := ack)
    hest.takesText a_fa
  have a_kao : c2.keep_alive_owed = c.keep_alive_owed := a_after.keep_alive_owed
  have a_sfin : c2.send.fin = c.send.fin := a_after.fin
  have a_una' : c2.send.una = ack := by rw [a_una]; simp [hadv]
  obtain ⟨t_rt, -, -, t_wake, t_send, t_now, t_st, t_rtt, t_cfg, t_retrans, t_os, t_reopen,
    t_idle, t_kam, t_utm, -, t_cold, ackTail, -, -, storageFrame, t_off, t_on, -, -⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  have t_stA : c'.state = TcpLayerTopDataGeneralGoTakesText.ackedState c ack :=
    t_st.trans (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env hest.takesText hgo hlift)
  have ht' : TcpLayerTopDataGeneralGoTakesText.TakesText c'.state := by
    rw [t_stA]; exact TcpLayerTopDataGeneralGoTakesText.takesText_ackedState hest.takesText
  have hft' : HasFourTuple c'.state := ht'.hasFourTuple
  have k_now : c'.now = c.now := t_now.trans a_now
  have k_una : c'.send.una = ack := by rw [t_send]; exact a_una'
  have k_iss : c'.send.iss = c.send.iss := by rw [t_send]; exact a_iss
  have k_max : c'.send.max = c.send.max := by rw [t_send]; exact a_max
  have k_idle : c'.idle = c.idle := t_idle.trans a_idle
  have k_kam : c'.keep_alive_ms = c.keep_alive_ms := t_kam.trans a_kam
  have k_utm : c'.user_timeout_ms = c.user_timeout_ms := t_utm.trans a_utm
  -- The row clauses the receive tail keeps, and the final `owes`.
  obtain ⟨hready, -, t_agr, t_reset, t_r2, t_r2s, t_tso, t_ends, t_rep, t_gen, t_slen,
    t_finq, t_len, t_un, t_nm, t_has, t_window, t_settings, t_rcv, t_buf, t_early, t_est0⟩ :=
    go_slice_tail_owes_general (config := config) (key := key) hRows hslot hmatch0 env hrecv hseg
      hdisc hce hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry history
      hfin hverd hce_back hbytes hdata samp hsamp
  have hiss_max0 : c.send.iss.val < c.send.max.val := by
    have := env.iss_le_una; have := hrange.2; omega
  have hid : slotRecordId at_ c' = slotRecordId at_ c := by
    unfold slotRecordId
    rw [t_gen]
  obtain ⟨h_no_recv_fin, h_early_above, h_settings, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry history hfin hverd hce_back hbytes hdata
    samp hsamp l' inc'
  -- `RowMatchesInc` of the processed row.
  have hact_x : x.d.action = .process := by rw [hx]; rfl
  have harr_x : x.arrival = arv := by rw [hx]; rfl
  have hsyn_acked : c'.send.una ≠ c'.send.iss := by
    intro he
    have h1 := congrArg UScalar.val he
    have hun : c'.send.una.val = ack.val := congrArg UScalar.val k_una
    have his : c'.send.iss.val = c.send.iss.val := congrArg UScalar.val k_iss
    have := env.iss_le_una
    omega
  -- The log observers after the arrival and its reaction.
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
    rw [hinc', proto_procInc]
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] ++ es := by
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]; simp
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have hno_syn : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rcases hest.1 with he | he <;> rw [he]
  obtain ⟨-, -, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  -- accepted, the owed replies are kept; outside the window an ACK is owed
  -- (`ended_and_owed_snoc_process_outside`) and the row owes it
  obtain ⟨hended, hawaiting, howedRst, howed⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      (∀ o, TcpProtoSpec.Reply.rst o ∉
        TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x])) ∧
      (rxInWin c arv.segment = true →
        TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x]) =
          TcpProtoSpec.owedReplies inc.agreed inc.proto) := by
    rcases hverd with hacc | ⟨hout, -⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact_x (by rw [hx]; exact hacc) hphase hmatch0.not_ended
      exact ⟨a1, a2, by rw [a4]; exact hmatch0.no_owed_rst, fun _ => a4⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact_x (by rw [hx]; exact hout) hphase hmatch0.not_ended
      refine ⟨a1, a2, fun o ho => ?_, fun h0 => by rw [rxInWin_of_outside hout] at h0; cases h0⟩
      rw [a4, List.mem_append] at ho
      rcases ho with ho | ho
      · exact hmatch0.no_owed_rst o ho
      · simp at ho
  obtain ⟨-, o_ours, o_fin, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  have k_sfin : c'.send.fin = c.send.fin := by rw [t_send]; exact a_sfin
  have hSettings := t_settings
  simp only [receiveSettings, Prod.mk.injEq] at hSettings
  obtain ⟨hNagle, hCubic, hR2, hUserTimeout, hKeepAlive, hReports, hTos, hHop, hOpened⟩ :=
    hSettings
  obtain ⟨g_settings, g_abort, g_closecall, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoLog.go_log (row' := c') (es := Entry.received x m :: es) hmatch0.butKarn
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e h))
      hft hft' (by rcases ht' with e | e | e <;> rw [e] <;> intro hh <;> cases hh) (by rcases ht' with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
      hNagle hCubic hR2 hUserTimeout hKeepAlive hReports hTos hHop hOpened
      (by rw [t_agr]) k_sfin
  obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, o_up, o_sa, o_pss, o_tw, o_cl, o_la, o_ofa⟩ :=
    receive_obs_cwnd inc.agreed (inc.proto ++ [.received x]) (proj es) hws
  have hnss : c.state ≠ .SynSent := hest.ne_synSent
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e he))
  have t_est' : established inc.agreed (inc.proto ++ [.received x]) = true := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).est_after
    rw [hx]; exact t_est0 (hest.textIss_of hia)
  -- RCV.UP and the urgent signal of the processed row against the log after the arrival
  -- (`go_slice_text_urgent`, with or without URG); the reaction entries keep the urgent offset.
  have urgentAfter :
      TcpLayerTopDataGeneralGoTextSpec.RxUrgentAt c' inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v →
          v ≤ (receivedStream (entries inc.log)).length) := by
    obtain ⟨_, textRow, _, stage, _, textFacts, tailIn, tailOut⟩ :=
      goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun
        hest.takesText hest.kept hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
    obtain ⟨-, -, -, -, hur, hlo, hsignal⟩ :=
      -- the urgent clauses do not read the time of the last paced reply
      go_slice_text_urgent (bufLaw laws) (runsLaw laws) (x := x)
        (c' := { c' with incarnation.recv_cold.invalid_ack_at :=
          textRow.incarnation.recv_cold.invalid_ack_at }) env hmatch0 hest.takesText hrfin
        stage textFacts.2.2.2.2.2.2.1 (by subst hx; exact hseg) (by subst hx; exact hurgp) hact_x
        (TcpLayerTopDataGeneralGoTextOpen.phase_after_of_takesText hmatch0 hest.takesText env.peer_syn x) (by subst hx; rfl)
        (fun _ => by rw [tail_any_frame tailIn tailOut])
    exact ⟨hur, hlo, hsignal⟩
  have urgentObserver : rcvUpOffset inc'.agreed inc'.proto =
      rcvUpOffset inc.agreed (inc.proto ++ [.received x]) := by
    rw [hagreed, hproto, o_up]
  have hph1 : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized := by
    unfold phase; simp [t_est']
  have hProbeAt : c'.retrans.probe_at = c.retrans.probe_at := by
    rw [t_retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hgo
  obtain ⟨⟨owner, sameEnd, _⟩, release⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.orphan_release_after_open_ack (l' := l') (nm' := slotRecordId at_ c')
      env hmatch0 hft hgo ackTail (by rw [hentries, List.append_assoc])
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    have hb := TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot
    obtain ⟨hLport, -⟩ := TcpLayerOuter.open_general_keeps_binding hrun
    have hrow' : ∀ p, p ∉ advRowChanged → p ≠ .state → p.Same c c' := by
      intro p hp hps
      cases p
      all_goals first
        | exact (hp (by decide)).elim
        | exact (hps rfl).elim
        | simp only [TcpLayerTopFrame.Part.Same, t_ends, k_now, t_agr, k_iss, k_max,
            k_sfin, k_idle, k_kam, k_utm, storageFrame.repair, hNagle, hCubic, hR2,
            hReports, hTos, hHop, hOpened, hProbeAt, owner, sameEnd, hLport, Nat.le_refl]
    have hlog : ∀ o ∈ advRowKept, o.Kept deviceMtu (slotRecordId at_ c) l inc l'
        ((Entry.received x m :: es).map Ev.entry) := by
      intro o ho
      simp only [advRowKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl
      · intro n hn
        rw [hl', toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
        exact Or.inl hn
      · intro t
        change bytesSent (procInc inc (Entry.received x m :: es)).proto t = bytesSent inc.proto t
        rw [← hinc', hproto]
        exact o_bytes t
    have paced := TcpLayerGoPaced.paced_fields (bufLaw laws) (runsLaw laws) (x := x) env
      hmatch0.not_ended (by rw [hx]; exact hseg) (by rw [hx]; exact hverd)
      (by rw [hx]; exact hrst) (by rw [hx]; exact hsyn) (by rw [hx]; exact hack) hgo hrun
      (by rcases ht' with e | e | e <;> rw [e] <;> nofun)
      (by rcases ht' with e | e | e <;> rw [e] <;> nofun)
      (by rw [hx]; rfl) hact_x (by rw [hx]; rfl) (by rw [hx]; rfl) m hes
    have hrest : ∀ f : Fld, f.Touched advRowChanged advRowKept = true →
        f.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
      frame_rest
      case orphan_release => exact release
      case smss_le_send_mss =>
        exact TcpLayerTopFrame.smss_le_send_mss_of_mss hmatch0.smss_le_send_mss (fun _ => hft) t_agr
          storageFrame.mss
      case snd_sync =>
        exact hsnd
      case edge_sync =>
        rw [hinc']
        exact TcpLayerEdge.go_edge_sync (bufLaw laws) (runsLaw laws) env hmatch0.butKarn hiss_max0
          (by
            by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
            · exact (hissRow hia).shift
            · exact hshift_of hia)
          hseg hack (by rw [hx]; rfl) hact_x hgo t_send hes
      case probe_at_sync =>
        have hntw : c.state ≠ .TimeWait := by
          intro h0; have h1 := hest.takesText; rw [h0] at h1; rcases h1 with e | e | e <;> cases e
        refine TcpLayerTopFrame.probeAt_advance hmatch0.probe_at_sync hft hntw hProbeAt
          (by rw [k_una]; exact hadv)
          (by intro h0; rw [h0] at ht'; rcases ht' with e | e | e <;> cases e)
          (fun e => by rcases ht' with e' | e' | e' <;> rw [e'] at e <;> rcases e with e | e <;> cases e) ?_
        rw [hagreed, hproto,
          TcpLayerTopDataGeneralGoAdvRow.cwnd_list (TcpLayerTopInv.probeLatched inc.agreed)
            (fun q t => TcpLayerTopInv.probeLatched_snoc_of _ q _
              (fun _ h0 => by cases h0) (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0)) _ _ hws]
        refine TcpLayerTopInv.probeLatched_snoc_received_false _ _ _ ?_
        have hft' : HasFourTuple c'.state := by
          rcases ht' with e | e | e <;> rw [e] <;> trivial
        have hlt_max : c'.send.iss.val < c'.send.max.val := by
          rw [k_iss, k_max]; exact hiss_max0
        have hs1 := (hsnd hft' hlt_max).2.1
        rw [hagreed, hproto,
          (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws).1,
          ← TcpLayerTopDataUserHelpers.sndState_snoc] at hs1
        rw [hs1, env.snd_una, k_una]
        intro heq
        have hto := congrArg UInt32.toNat heq
        simp only [UInt32.toNat_ofNat'] at hto
        have hsr := ((hRows.slot_wf at_ c hslot).connected hft).send_room.1
        have hle_max : ack.val ≤ c.send.max.val := hrange.2
        omega
      case written_eq =>
        rw [hinc']; exact hsend_fields.1
      case send_buf_bytes =>
        rw [hinc']; exact hsend_fields.2
      case karn_sync =>
        exact hkarn
      case early_above_next =>
        exact fun _ => h_early_above
      case listen_sync =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_sent_syns =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_recv_passive =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_recv_reopened =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_recv_reopen_log =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_recv_listen_carried =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_unacked_no_text =>
        intro _ h _
        exact (hsyn_acked h).elim
      case syn_unacked_fin_sent =>
        intro _ h _
        exact (hsyn_acked h).elim
      case syn_unacked_syn_acks =>
        intro _ hui _ _
        exact (hsyn_acked hui).elim
      case syn_ack_peer_sync =>
        intro _ _ h
        exact (hsyn_acked h).elim
      case tw_una_max =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_sent_edge =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case unsent_syn_no_syns =>
        intro _ h
        exfalso
        have hmx : c'.send.max.val = c.send.max.val := congrArg UScalar.val k_max
        have his : c'.send.iss.val = c.send.iss.val := congrArg UScalar.val k_iss
        have hun := env.una_le_max
        omega
      case ecn_setup_syn_ack =>
        exact fun _ _ h => (hsyn_acked h).elim
      case syn_probe_unanswered =>
        exact fun _ h => (hsyn_acked h).elim
      case fin_sent_iff =>
        change HasFourTuple c'.state →
          (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
            ourFinSeq inc'.proto = some (UInt32.ofNat at'.val)) ∧
          ((c'.send.fin = conn.Fin.None ∨ c'.send.fin = conn.Fin.Queued) →
            ourFinSeq inc'.proto = none)
        intro _
        rw [k_sfin, hproto, o_fin]
        exact hmatch0.fin_sent_iff hft
      case no_abort_call =>
        change (entries inc'.log).any TcpProtoSpec.Entry.abortCall = false
        rw [hinc']; exact g_abort
      case fin_called_iff =>
        change HasFourTuple c'.state →
          (c'.send.fin ≠ conn.Fin.None ↔ List.any (entries inc'.log) TcpProtoSpec.Entry.closeCall = true)
        intro _
        rw [hinc']; exact g_closecall
      case settings_sync =>
        rw [hinc']; exact g_settings
      case path_room =>
        dsimp only [Fld.holds]
        rw [hproto]
        intro e he t n hmtu
        rcases List.mem_append.mp he with hn | hn
        · rcases List.mem_append.mp hn with hn | hn
          · exact hmatch0.path_room e hn t n hmtu
          · rw [List.mem_singleton] at hn
            subst e
            rcases hmtu with hm | hm <;> cases hm
        · obtain ⟨t', rfl⟩ := hws e hn
          rcases hmtu with hm | hm <;> cases hm
      case our_syns_ws =>
        dsimp only [Fld.holds]
        rw [hproto]
        exact (hmatch0.our_syns_ws.append hours).append (ourSyns_cwnd _ _ hws)
      case syn_ack_ts_stamps =>
        exact TcpLayerTopInv.syn_ack_ts_stamps_of_live hmatch0.syn_ack_ts_stamps hft ht'.ne_synSent
          (by rw [t_agr]) (by rw [hproto, ourSyns_cwnd _ _ hws, hours])
      case rx_ack_window_sync =>
        rw [hinc']
        exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes hact_x (by rw [hx]; exact hack)
          t_has t_window (by rw [hx]; exact hseg.window)
      case not_ended =>
        change ended inc'.proto = false
        rw [hproto, ended_cwnd _ _ hws]
        exact hended
      case not_awaiting_rst =>
        change awaitingRstClose inc'.proto = false
        rw [hproto, awaitingRstClose_cwnd _ _ hws]
        exact hawaiting
      case not_pending_abort =>
        change pendingAbort inc'.agreed inc'.proto = false
        rw [hproto, hagreed]
        exact pendingAbort_rx_cwnd _ _ _ _ hws
      case no_owed_rst =>
        change ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc'.agreed inc'.proto
        rw [hproto, hagreed, owedReplies_cwnd _ _ _ hws]
        exact howedRst
      case listening_eq =>
        change listening (entries inc'.log) =
          (match c'.state with | .Listen => true | _ => false)
        have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
          tcpEndpointConfig (entries inc.log) x m hact_x hno_syn hmatch0.not_ended).2.2.2.2.2.2.2.2.2.1
        rw [hentries, listening_react _ _ hes, hl1, hmatch0.listening_eq]
        rcases hest.1 with he | he <;> rcases ht' with e | e | e <;> simp [he, e]
      case phase_eq =>
        change phase inc'.agreed inc'.proto = rowPhase c'
        rw [hproto, hagreed, phase_cwnd _ _ _ hws, hph1]
        unfold rowPhase
        rcases ht' with e | e | e <;> simp [e]
      case rcv_sync =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent →
          TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
        intro _ _
        have h := t_rcv
        rw [← hx] at h
        unfold TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt at h ⊢
        rw [hproto, hagreed, o_rs, o_pfin, o_sa]
        exact h
      case recv_buf_bytes =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent →
          TcpLayerTopDataGeneralGoTextSpec.RecvBufAt (bufLaw laws) c' inc'.agreed inc'.proto
            (receivedStream (entries inc'.log)).length
        intro _ _
        have h := t_buf
        rw [← hx] at h
        unfold TcpLayerTopDataGeneralGoTextSpec.RecvBufAt at h ⊢
        rw [hproto, hagreed, hdelivered, o_rd, o_po, o_ab]
        exact h
      case recv_early_bytes =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent →
          TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt (bufLaw laws) (runsLaw laws) c'
            inc'.agreed inc'.proto
        intro _ _
        have h := t_early
        rw [← hx] at h
        unfold TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt at h ⊢
        rw [hproto, hagreed, o_ro, o_ab]
        exact h
      case agreed_scaling_sync =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent →
          (c'.agreed.scaling = conn.Scaling.On ↔
            TcpLayerTopInv.peerWsOffered (TcpProtoSpec.peerSyns inc'.proto) = true) ∧
          (c'.agreed.scaling = conn.Scaling.On →
            ∃ ps ∈ TcpProtoSpec.peerSyns inc'.proto,
              (∀ s, (TcpProtoSpec.peerSyns inc'.proto).find? (·.isInitialSyn) = some s → ps = s) ∧
              ∃ sc ∈ ps.wsValues, c'.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
          (c'.agreed.stamps = conn.Stamps.On →
            (TcpProtoSpec.peerSyns inc'.proto).any (fun s => !s.tsValues.isEmpty) = true)
        intro _ _
        obtain ⟨-, hpeer_syns, -⟩ :=
          TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
        rw [t_agr, hproto, o_pss, hpeer_syns]
        exact hmatch0.agreed_scaling_sync hft hnss
      case agreed_sack_sync =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.state ≠ .TimeWait →
          (c'.agreed.sack = conn.Sack.On ↔
            (TcpProtoSpec.peerSyn inc'.proto).any (fun r => r.seg.hasSackPermitted) = true) ∧
          (c'.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns inc'.proto ≠ [] →
            (TcpProtoSpec.ourSyns inc'.proto).any (·.hasSackPermitted) = true)
        intro _ _ _
        obtain ⟨hpeer1, -, -, hours1, -⟩ :=
          TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
        rw [t_agr, hproto,
          cwnd_list TcpProtoSpec.peerSyn
            (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _ hws,
          ourSyns_cwnd _ _ hws, hpeer1, hours1]
        exact hmatch0.agreed_sack_sync hft hnss (by rcases hest.1 with he | he <;> rw [he] <;> intro hh <;> cases hh)
      case rx_urgent_sync =>
        intro _ _ _
        dsimp only
        rw [urgentObserver, hdelivered]
        exact urgentAfter.1
      case rx_urgent_floor =>
        intro _ _ _
        rw [urgentObserver, hdelivered]
        exact urgentAfter.2
      case state_sync =>
        change HasFourTuple c'.state →
          TcpProtoSpec.timeWait inc'.agreed inc'.proto = (match c'.state with | .TimeWait => true | _ => false) ∧
          closing inc'.agreed inc'.proto = (match c'.state with | .Closing => true | _ => false) ∧
          lastAck inc'.agreed inc'.proto = (match c'.state with | .LastAck => true | _ => false) ∧
          ourFinAcked inc'.agreed inc'.proto =
            (match c'.state with | .FinWait2 | .TimeWait => true | _ => false)
        intro _
        obtain ⟨-, -, -, -, -, hpeer, -⟩ := hmatch0.rcv_sync hft hnss
        obtain ⟨-, -, -, -, -, hpeer_new, -⟩ := t_rcv
        rw [hrfin] at hpeer
        rw [h_no_recv_fin, ← hx] at hpeer_new
        have hpeer_eq : peerFinSeq inc.agreed (inc.proto ++ [.received x]) =
            peerFinSeq inc.agreed inc.proto := by
          have eq_none (peer : Option UInt32) (h : peer.isSome = false) : peer = none := by
            cases peer with
            | none => rfl
            | some _ => cases h
          exact (eq_none _ hpeer_new).trans (eq_none _ hpeer).symm
        obtain ⟨hfin_acked, hlast, hwait, hclosing⟩ :=
          TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x
            hpeer_eq
        obtain ⟨-, -, hlast_old, -⟩ := hmatch0.state_sync hft
        by_cases hsent : ∃ at', c.send.fin = .Sent at'
        · -- FIN-WAIT-1 with our FIN in flight: the ACK stops short of it (`TextAckKept`), so the
          -- log's FIN stays unacknowledged (RFC 9293 section 3.10.7.4, FIN-WAIT-1 STATE).
          obtain ⟨at', hf⟩ := hsent
          have hfw1 : c.state = .FinWait1 := by
            rcases hest.1 with he | he
            · exact absurd hf (hRows.est_fin_unsent at_ c hslot he at')
            · exact he
          have hofin : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) :=
            (hmatch0.fin_sent_iff hft).1 at' hf
          obtain ⟨hua, hmx⟩ := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot
            hcs_nm hmatch0 (Or.inr (Or.inr hfw1)) at' hf
          have hsnd' : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
              (procInc inc (Entry.received x m :: es)) := by
            have h := hsnd
            rw [hinc'] at h
            exact h
          have hnew := (hsnd' hft' (by
            rw [k_iss, k_max]; exact hiss_max0)).2.1
          rw [sndState_react inc x m es hes, k_una,
            show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
              rw [proto_procInc inc x m []]; exact List.append_nil _] at hnew
          have hdiff : at'.val - ack.val < 2147483648 := fin_gap_small hmx hadv env.flight_le
          by_cases hacked : at'.val < ack.val
          · -- The ACK covers our FIN: the row and the log are in FIN-WAIT-2.
            have hfa : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = true := by
              unfold TcpLayerTopDataGeneralGoTakesText.finAckedBy; rw [hf]; simp [hadv, hacked]
            rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, t_stA, TcpLayerTopDataGeneralGoTakesText.ackedState_of_acked hfw1 hfa]
            exact adv_fin_acked_state_flags hpeer_eq hpeer
              (hlast_old.trans (by rw [hfw1])) hofin hnew hacked (by have := hrange.2; omega)
          have hnotacked : ack.val ≤ at'.val := Nat.le_of_not_lt hacked
          have hfa : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = false := by
            unfold TcpLayerTopDataGeneralGoTakesText.finAckedBy; rw [hf]; simp [hadv, hacked]
          rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, t_stA, TcpLayerTopDataGeneralGoTakesText.ackedState_of_not_acked hfa, hfw1]
          exact adv_short_of_fin_state_flags hpeer_eq hpeer
            (hlast_old.trans (by rw [hfw1])) hofin hnew hnotacked hdiff
        have hnofin : ourFinSeq inc.proto = none := by
          apply (hmatch0.fin_sent_iff hft).2
          cases hf : c.send.fin with
          | None => exact Or.inl rfl
          | Queued => exact Or.inr rfl
          | Sent at' => exact absurd ⟨at', hf⟩ hsent
        have hfa : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = false := by
          unfold TcpLayerTopDataGeneralGoTakesText.finAckedBy
          cases hf : c.send.fin with
          | Sent at' => exact absurd ⟨at', hf⟩ hsent
          | _ => rfl
        rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, t_stA, TcpLayerTopDataGeneralGoTakesText.ackedState_of_not_acked hfa]
        refine ⟨?_, ?_, hlast.trans hlast_old, ?_⟩
        · rw [hwait, hpeer]
          rcases hest.1 with he | he <;> simp [he]
        · rw [hclosing, hpeer]
          rcases hest.1 with he | he <;> simp [he]
        · rw [hfin_acked, hnofin]
          rcases hest.1 with he | he <;> simp [he]
      case live_sync =>
        change HasFourTuple c'.state →
          connectionLive inc'.agreed (entries inc'.log) inc'.start.isReopened = true ∧
            (c'.state = .SynSent → listens inc'.log = false)
        intro _
        refine ⟨?_, fun h => absurd h ht'.ne_synSent⟩
        have hstart : inc'.start = inc.start := by rw [hinc']; rfl
        rw [hentries, hagreed, hstart, connectionLive_react _ _ _ _ hes,
          TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
            x m inc.start.isReopened hact_x hphase hph1 hmatch0.not_ended]
        exact (hmatch0.live_sync hft).1
      case agreed_sync =>
        -- an established log with crossed SYNs has processed the ACK of our SYN
        -- (`crossingAckSeen_of_established`, RFC 9293 section 3.10.7.4): its options are settled
        dsimp only [Fld.holds]
        intro _ _
        rw [t_agr, t_ends, hagreed, hproto]
        obtain ⟨hmss, hrcv, hsnd, hts, hpaws, -⟩ := hmatch0.agreed_sync hft hnss
        refine ⟨hmss, hrcv, hsnd, hts, hpaws, fun hest' hc => ?_⟩
        unfold crossingOptionsSettled
        rw [TcpProtoSpec.crossingAckSeen_of_established _ hest' hc]
        rfl
      case ack_timer_unacked =>
        exact hArm2
      case ts_sync =>
        rw [hinc', hid]
        rw [hx]
        exact ts_sync_react hes (TcpLayerTopDataGeneralGo.go_slice_ts_sync (bufLaw laws) (runsLaw laws)
          (l' := l) (nm' := slotRecordId at_ c) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
          hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes _ _ samp m)
      case ack_allowance_sync =>
        exact ack_allowance_sync_react hmatch0.butKarn hft hnss (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)
          hproto hagreed hact_x
          (TcpLayerTopDataGeneralGoSameAck.go_slice_unack (bufLaw laws) (runsLaw laws) env hmatch0
            hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin
            hverd hbytes) paced.withheld
      case invalid_ack_sync =>
        rw [hinc']
        exact paced.invalid_ack_sync _ _
      case sent_before =>
        exact hsb
      case rto_sync =>
        exact hrto_field
      case retrans_timer_ge_lastSend =>
        exact hretrans
      case retrans_sync =>
        exact hretrans_sync
      case urgent_sync =>
        exact hurgent_sync
      case last_send_rto =>
        exact hlast_send_rto
      case unacked_rx_le =>
        change UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val inc'.agreed inc'.proto
        rw [hproto, hagreed]
        exact TcpLayerTopDataGeneralGoSameAckFields.go_slice_unacked_rx_le (bufLaw laws)
          (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack
          hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
          (fun r h => by obtain ⟨t, ht⟩ := hws _ h; cases ht)
          (by
            have h := t_rcv
            rw [← hx] at h
            obtain ⟨rs', h1, h2, -⟩ := h
            exact ⟨rs', by rw [o_rs]; exact h1, h2⟩)
          ht'.ne_synSent
      case early_last_newest =>
        obtain ⟨c5, c6, h6, stage, -, -, tailIn, tailOut⟩ :=
          goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo
            hrun hest.takesText hest.kept hrfin hgeometry history hfin hverd hce_back hbytes hdata
            samp hsamp
        have rowEq := tail_any_frame tailIn tailOut
        obtain ⟨krecv, -, -, kmove, -, -, -, -, -, -, -, -, -, -, -, -, -, kbuf, kearly, kfin, -⟩ :=
          stage
        have hnss : c.state ≠ .SynSent := by
          rcases hest.takesText with e | e | e <;> rw [e] <;> exact nofun
        obtain ⟨rs1, hrs1, -, -, hkept, -, hsa, -⟩ := hmatch0.rcv_sync hft hnss
        exact TcpLayerTopDataGeneralGoEarlyLast.earlyLastNewest_of_text (bufLaw laws)
          (runsLaw laws) h6 krecv kbuf kearly kfin (kmove.takesText hest.takesText) hrfin
          (by rw [hx]; exact hseg) hno_syn hwf.recv_ring hwf.early_runs
          (hwf.connected hft).window_storage env.next_lo hle (by omega) env.wnd_le
          (by rw [hx]; rfl) (by rw [hx]; rfl) env.peer_syn hrs1 (hkept hrfin) hsa hproto hagreed
          (fun e he => by obtain ⟨t, rfl⟩ := hws e he; rfl) (by rw [rowEq]) (by rw [rowEq])
          ((congrArg keptPeerFin rowEq).trans rfl) (by rw [hx]; rfl)
      case ka_owed_rxs_due =>
        rw [hinc']
        exact TcpLayerTopDataGeneralGoAckObs.kaOwedRxsDue_of_alive_sync hact_x hes
          (by rw [← hinc']; apply hfields <;> intro hcontra <;> cases hcontra)
      all_goals (apply hfields <;> intro hcontra <;> cases hcontra)
    rw [hid, hinc'] at hrest ⊢
    by_cases hmv : TcpLayerTopFrame.FinAckMove c.state c'.state = true
    · -- FIN-WAIT-1 to FIN-WAIT-2: the ACK covers our FIN.
      obtain ⟨hfw1, hfw2⟩ := TcpLayerTopFrame.states_of_finAckMove hmv
      refine TcpLayerTopFrame.rowMatchesInc_frame_fin hmatch0 hb advRowChanged hrow' hmv
        advRowKept hlog ?_
      intro f hf
      cases hT : f.Touched advRowChanged advRowKept
      · simp only [TcpLayerTopFrame.Fld.TouchedFin, hT, Bool.false_or] at hf
        cases f
        all_goals try exact absurd hf (by decide)
        all_goals try exact absurd hT (by decide)
        case fin_in_closing =>
          intro _
          rw [k_sfin]
          exact hmatch0.fin_in_closing (Or.inl hfw1)
        case syn_recv_not_resumed =>
          exact TcpLayerTopFrame.Fld.off_holds _ (by rw [hfw2]; rfl)
      · exact hrest f hT
    · have hst : c'.state = c.state := by
        rw [t_stA]
        unfold TcpLayerTopDataGeneralGoTakesText.ackedState
        cases hs : c.state <;> cases hf : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack <;> try rfl
        rw [t_stA, hs, TcpLayerTopDataGeneralGoTakesText.ackedState_of_acked hs hf] at hmv
        exact absurd rfl hmv
      refine TcpLayerTopFrame.rowMatchesInc_frame hmatch0 hb advRowChanged
        (fun p hp => ?_) advRowKept hlog hrest
      by_cases hps : p = .state
      · subst hps; exact hst
      · exact hrow' p hp hps
  exact hmatch'

end TcpLayerTopDataGeneralGoAdvRow
