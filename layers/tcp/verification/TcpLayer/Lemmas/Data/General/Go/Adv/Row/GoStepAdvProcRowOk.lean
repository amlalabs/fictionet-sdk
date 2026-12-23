import TcpLayer.Lemmas.Data.General.Go.Ack.OwedReplies
import TcpLayer.Lemmas.Frame.Outer.OpenGeneralInitialNone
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
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.GoStepAdvProcRowOk.RowMatch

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

theorem goStep_adv_procRowOk {mem : memory.Memory M Bf Rn Rw Ow}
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
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hHoldClock : EcnHoldClock c s.clock)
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
    -- the RFC 3168 hold timer a full ACK without ECN-Echo keeps (`AdvanceUnaTimers`), against
    -- the RTO after this ACK's sample
    (w_rto_hold : ack = c.send.max → c.ecn.timer_hold = true →
      c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val)
    -- the run clears an active Karn marker with timestamps off only when this ACK covers it
    -- (RFC 6298 section 3: `sample_karn`)
    (w_karn_covered : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val)
    -- the reaction's first entry is the run's own RTT sample (`ackRttSample`: the echoed
    -- timestamp, or Karn's timed segment), none when the run takes none; no later reaction
    -- entry is a sample
    (optRtt : Option Nat) (es2 : List (Entry Msg))
    (hes_split : es = optEntry optRtt (Entry.rtt c.now.val) ++ es2)
    (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_native : ∀ tv : U32, conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    -- the old log's entries are no later than the row's clock
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    -- the native estimate contains the RFC 6298 estimate after the old log
    (w_rtt_contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    -- the other fields of the processed row's match
    (hfields : ∀ f : Fld, f ≠ .snd_sync → f ≠ .written_eq → f ≠ .send_buf_bytes →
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
    (h_pending_report_pullable : ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig
        inc'.agreed (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) →
      c'.reports.pending = true ∧ s'.reports_owed = true)
    -- the host clock after the call
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    -- at SND.UNA = ISS, the fields the ACK of our SYN reads off the log it establishes
    (hissRow : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg →
      IssAdvRow deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c c' inc inc' x) :
    ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ c' inc' ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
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
  have o_os := (hwf.connected hft).outstanding_since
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
  -- The ACK stage's timers (`accept_ack` through `advance_una_inner`, `take_window`,
  -- `zwp_acked`, `arm_idle`, `after_ack`).
  obtain ⟨⟨a_us, a_ps, a_os, a_rt, a_part, a_uact⟩, w_idle_off, w_from_tw, w_probe⟩ :=
    (TcpLayerTopDataGeneralGoTakesText.advKept_ack_adv (bufLaw laws) (runsLaw laws) env hgo
      ⟨hest.1, hest.kept⟩ hlift hrange
      (fun he => hsa_of (TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established he))).2.2.1 hadv
  have w_una_since : c2.retrans.una_since.val ≤ c.now.val := by
    rcases a_us with h | h <;> rw [show c2.retrans.una_since = _ from congrArg Prod.fst h]
    exact o_us
  have w_probe_since : c2.retrans.probe_since = seq.FAR ∨
      c2.retrans.probe_since.val ≤ c.now.val := by
    rcases a_ps with h | h <;> rw [h]
    · exact o_ps
    · exact Or.inl rfl
  have w_outstanding : c2.outstanding_since.val ≤ c.now.val := by
    change c2.incarnation.outstanding_since.val ≤ c.now.val
    rcases a_os with h | h
    · rw [h]; exact o_os
    · rw [h]
  -- The receive tail.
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
  -- The send side of `slot_wf`, the RTO range, persist and TIME-WAIT.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sendSpace⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd
      hbytes
  have rtoRange : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).rto_range
    exact go_slice_rto_range (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun
      hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes (hsa_of hia)
      (hNB.rtt_min_floor at_ c hslot).2 o_rlo o_rhi
  have w_rto : c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val := by
    intro finite
    rcases a_rt with far | deadline | ⟨full, -, hold, kept⟩
    · exact absurd far finite
    · refine ⟨c.now.val, Nat.le_refl _, ?_⟩
      change _ ≤ c2.incarnation.timers.retransmit.val
      have lo : 1000 ≤ c2.rtt.rto.val := by rw [← t_rtt]; exact rtoRange.1
      rw [core.num.U64.saturating_add_val_eq,
        TcpEffect.rtoMs_val] at deadline
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax] at deadline
      rw [hfar] at deadline ⊢
      simp only [conn.Conn.rtt] at *
      omega
    · exact w_rto_hold full hold kept finite
  obtain ⟨persist, persistWake, closingFrame, -, -, configEq⟩ :=
    go_slice_persist_wake (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun
      hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes s.clock (hNB.persist_at_una at_ c inc hact)
  have frame := go_slice_ack_view (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
    hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun
    hest hrfin hgeometry hfin hverd hbytes
  -- The receive side of `slot_wf`, given the processed row's match.
  obtain ⟨h_no_recv_fin, h_early_above, h_settings, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry history hfin hverd hce_back hbytes hdata
    samp hsamp l' inc'
  -- `RowMatchesInc` of the processed row.
  have hact_x : x.d.action = .process := by rw [hx]; rfl
  have harr_x : x.arrival = arv := by rw [hx]; rfl
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).snd
    have hsa := hsa_of hia
    have hshift := hshift_of hia
    dsimp only [Fld.holds]
    intro hft' hlt
    have h := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) (x := x) (bufLaw laws)
      (runsLaw laws) env hmatch0 hest.takesText hsa hshift hseg hsyn hack harr_x hact_x hgo t_send hft' hlt
    rw [hinc', sndState_react inc x m es hes, peerSyn_react inc x m es hes]
    exact h
  -- SND.UNA and SND.NXT after the arrival, read off the processed row's `snd_sync`
  obtain ⟨hUnaX, hNxtX⟩ : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat ack.val ∧
      (sndState inc.agreed (inc.proto ++ [.received x])).nxt = UInt32.ofNat c.send.max.val := by
    have h := hsnd hft' (by rw [k_iss, k_max]; exact hiss_max0)
    rw [hinc', sndState_react inc x m es hes, k_una, k_max,
      show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
        rw [proto_procInc inc x m []]; exact List.append_nil _] at h
    exact ⟨h.2.1, h.2.2.1⟩
  have hsend_fields := TcpLayerTopDataGeneralGoHost.advancing_ack_send_fields (l' := l')
    (nm' := slotRecordId at_ c') (x := x) (m := m) (bufLaw laws) (runsLaw laws) env hmatch0 hest
    hgo hlift hadv frame hes (hRows.send_max_le_buf at_ c hslot hft) o_fin
  -- `sent_before` (`advancing_ack_sent_before`, over the reaction's `cwndReduced` events).
  have hsb : Fld.sent_before.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have h := advancing_ack_sent_before (l' := l') (nm' := slotRecordId at_ c') (x := x) (m := m)
      (bufLaw laws) (runsLaw laws) htr env hmatch0 hest hUnaX hgo hlift hadv frame o_fin (fun hui => by
        have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq hui
        have hfw : c.state = .FinWait1 := by
          rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 heq with h0 | h0 | h0 | h0 <;>
            rcases hest.1 with h1 | h1 <;> rw [h1] at h0 <;> first | exact h1 | cases h0
        have h0 := congrArg UScalar.val (hmatch0.syn_unacked_no_text hft heq hfw)
        rw [h0]; rfl)
    dsimp only [Fld.holds] at h ⊢
    intro hft' y hlo hhi
    have h1 := h hft' y hlo hhi
    have hws0 := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
    have hcw : sentBefore inc.agreed (inc.proto ++ [.received x] ++ proj es) (UInt32.ofNat y) =
        sentBefore inc.agreed (inc.proto ++ [.received x]) (UInt32.ofNat y) :=
      cwnd_list (fun p => sentBefore inc.agreed p (UInt32.ofNat y))
        (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t).sent_before (UInt32.ofNat y)) _ _ hws0
    have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
      rw [proto_procInc inc x m []]; exact List.append_nil _
    have hp2 : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
      rw [hinc', proto_procInc]
    have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
    rw [hp1, ha1] at h1
    rw [hp2, show inc'.agreed = inc.agreed by rw [hinc']; rfl, hcw]
    exact h1
  -- A Karn marker the run clears is covered by this ACK, and its sample is in the reaction.
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  have w_karn_sample : c'.agreed.stamps = .Off → c'.karn.active = false →
      c.karn.active = true → ∃ (j t delay : Nat), es[j]? = some (Entry.rtt t delay) := by
    intro hoff hcl hact_k
    have hcov := w_karn_covered hoff hcl hact_k
    obtain ⟨-, -, i, s0, n0, -, hent, hst, -⟩ := (hmatch0.karn_sync hft).1 hact_k
    have hsent : c.karn.sent_at.val ≤ c.now.val := by
      rw [← hst]; exact htime _ (List.mem_of_getElem? hent)
    have hsome := w_rtt_native tv htv
    simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hact_k, hcov, hsent, and_self,
      ↓reduceIte, Option.map_some] at hsome
    rw [hes_split, hsome]
    exact ⟨0, c.now.val, _, rfl⟩
  have hkarn : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
    · obtain ⟨j, t, delay, sample⟩ := w_karn_sample hcl.1 hcl.2.1 hcl.2.2
      rw [hinc']
      exact karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws) hcl.2.1 hes sample
    · have h := go_slice_advancing_karn_received (l' := l') (x := x) (m := m) (es := es)
        (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
        hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hlift hadv
        (fun h1 h2 => by
          cases h3 : c.karn.active
          · rfl
          · exact absurd ⟨h1, h2, h3⟩ hcl) hes
      rw [hinc', hid]
      exact h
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
  obtain ⟨hended, hawaiting, howedRst⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      (∀ o, TcpProtoSpec.Reply.rst o ∉
        TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x])) := by
    rcases hverd with hacc | ⟨hout, -⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact_x (by rw [hx]; exact hacc) hphase hmatch0.not_ended
      exact ⟨a1, a2, by rw [a4]; exact hmatch0.no_owed_rst⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact_x (by rw [hx]; exact hout) hphase hmatch0.not_ended
      refine ⟨a1, a2, fun o ho => ?_⟩
      rw [a4, List.mem_append] at ho
      rcases ho with ho | ho
      · exact hmatch0.no_owed_rst o ho
      · simp at ho
  have k_sfin : c'.send.fin = c.send.fin := by rw [t_send]; exact a_sfin
  have t_est' : established inc.agreed (inc.proto ++ [.received x]) = true := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).est_after
    rw [hx]; exact t_est0 (hest.textIss_of hia)
  -- RCV.UP and the urgent signal of the processed row against the log after the arrival
  -- (`go_slice_text_urgent`, with or without URG); the reaction entries keep the urgent offset.
  have hest_old_of : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg → established inc.agreed inc.proto = true := by
    intro hni
    have hsa := hsa_of hni
    have hs := (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hsa env.una_le_max)).2.2.2.1
    unfold established
    rw [env.peer_syn, hs, decide_eq_true hsa]
    rfl
  -- The delayed-ACK clauses of the arrival alone (`goStep_slice_ack_armed`).
  have hArm := TcpLayerTopDataGeneralGo.goStep_slice_ack_armed (s' := s') hRows hDue hslot hcs_nm
    hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry
    history
    hfin hverd hce_back hbytes hdata samp hsamp m
  -- `rto_sync` and the estimator containment (the run's sample against `rtoAfter`), and
  -- `retrans_timer_ge_lastSend` (the timer off, restarted at now plus the RTO, or held on a
  -- full ACK).
  have hes2 : ∀ e ∈ es2, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := fun e he =>
    hes e (by rw [hes_split]; exact List.mem_append_right _ he)
  have hrto_pair : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        inc' ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact ⟨(hissRow hia).rto, (hissRow hia).contained⟩
    have hobs := go_slice_advancing_rtt_observation (bufLaw laws) (runsLaw laws) env hmatch0
      hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin
      hverd hbytes hlift hadv (hsa_of hia)
    have hrto := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync (l' := l')
      (nm' := slotRecordId at_ c') (m := m) (t := c.now.val) hmatch0 hft (hest_old_of hia) t_est' hes2
      hes2_rtt hobs htv (w_rtt_native tv htv) (hNB.rtt_min_floor at_ c hslot).2 w_rtt_contained
    rw [hinc', hes_split]; exact hrto
  have hss_old := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hmatch0 hft hiss_max0
  have hrto_field : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      inc' := hrto_pair.1
  have hretrans : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).retrans_timer
    have hest_old := hest_old_of hia
    rw [hinc', hes_split]
    refine TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer (now := c.now)
      hest_old t_est' hes2 hes2_rtt htime ?_ ?_ ?_
    · have h := hrto_pair.1
      rw [hinc', hes_split] at h
      dsimp only [Fld.holds] at h
      exact (h (ht'.hasFourTuple)).1
    · intro _ hlt t0 r0 hls
      rw [k_una] at hls
      rw [k_una, k_max] at hlt
      exact hmatch0.last_send_rto hft hest_old _ t0 r0
        (outstanding_of_nat _ c.send.una.val c.send.max.val ack.val (by rw [hss_old.1]; rfl)
          hss_old.2.1 hss_old.2.2 (Nat.le_of_lt hadv) hlt
          (Nat.lt_of_le_of_lt env.flight_le (by norm_num))) hls
    · rcases a_rt with far | deadline | ⟨full, -, -, -⟩
      · left; rw [t_rt]; exact far
      · right; left
        rw [t_rt, show TcpEffect.rtoMs c' = TcpEffect.rtoMs c2 by
          simp only [TcpEffect.rtoMs, conn.Conn.rtt] at t_rtt ⊢; rw [t_rtt]]
        exact deadline
      · right; right; rw [k_una, k_max, full]
  -- `last_send_rto`: the positions outstanding after the ACK were outstanding before.
  have hlast_send_rto : Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).last_send
    have hest_old := hest_old_of hia
    have hn := hsnd hft' (by rw [k_iss, k_max]; exact hiss_max0)
    have hnu := hn.2.1
    have hnn := hn.2.2.1
    rw [k_una] at hnu
    rw [k_max] at hnn
    rw [hinc', hes_split] at hnu hnn ⊢
    refine TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hest_old t_est' hes2
      hes2_rtt (hmatch0.last_send_rto hft hest_old) ?_
    exact outstanding_shrinks (by rw [hss_old.1]; rfl) hss_old.2.1 hss_old.2.2 hnu hnn
      (Nat.le_of_lt hadv) hrange.2 (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
  -- `retrans_sync`: on a partial ACK the run restarts SND.UNA's stall clock, clears R1,
  -- and with the window zero the probe clock (`AckAdvancingTimers`).
  have hretrans_sync : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    by_cases hpart : ack.val < c.send.max.val
    · obtain ⟨clocks, p_r1, p_os⟩ := a_part hpart
      have p_us : c2.retrans.una_since = c.now := congrArg Prod.fst clocks
      have hold := (hmatch0.snd_sync hft hiss_max0).2.1
      have hsnd' : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
          (procInc inc (Entry.received x m :: es)) := by
        have h := hsnd
        rw [hinc'] at h
        exact h
      have hnew := (hsnd' hft' (by rw [k_iss, k_max]; exact hiss_max0)).2.1
      rw [sndState_react inc x m es hes, k_una,
        show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
          rw [proto_procInc inc x m []]; exact List.append_nil _] at hnew
      have hnew' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := hnew
      have hmoved : ((sndState inc.agreed inc.proto).una !=
          (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
        rw [hold, hnew']
        exact ofNat32_bne hadv (ack_sub_lt hrange.2 env.flight_le)
      have r_iss : c'.send.iss.val < c'.send.una.val := by
        rw [k_iss, k_una]; have := env.iss_le_una; omega
      have r_flight : c'.send.max.val - c'.send.una.val ≤ 1073741826 := by
        rw [k_una, k_max]; exact flight_after hadv env.flight_le
      have r_tw : c'.state ≠ .TimeWait := ht'.ne_timeWait
      have r_ack : x.seg.header.flags.ack = true := by rw [hx]; exact hack
      have r_since : c'.retrans.una_since.val = x.t := by rw [t_retrans, p_us, hx]; rfl
      have r_r1 : c'.retrans.r1_advised = false := by rw [t_retrans]; exact p_r1
      have r_os : c'.idle = .On → c'.outstanding_since = c'.retrans.una_since := by
        intro hon
        rw [t_os, t_retrans, p_us]
        exact p_os (k_idle.symm.trans hon)
      have r_probe : c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR := by
        intro hw
        rw [t_retrans]
        exact w_probe (by rw [← t_send]; exact hw)
      have h := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd' hmoved r_iss
        r_flight r_tw r_ack hact_x r_since r_r1 r_os r_probe
      rw [hinc']
      exact h
    · intro _ hlt
      rw [k_una, k_max] at hlt
      exact absurd hlt hpart
  -- `urgent_sync`: the urgent flag is cleared exactly when the ACK reaches SND.UP, and the
  -- acknowledged stream offset grows by the octets this ACK covers.
  have hurgent_sync : Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hsnd'' : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: es)) := by
      have h := hsnd
      rw [hinc'] at h
      exact h
    have hsnd1 := hsnd'' hft' (by rw [k_iss, k_max]; exact hiss_max0)
    have hnew := hsnd1.2.1
    rw [sndState_react inc x m es hes, k_una,
      show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
        rw [proto_procInc inc x m []]; exact List.append_nil _] at hnew
    rw [hinc']
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · -- the ACK of our SYN (RFC 9293 section 3.7.5): nothing of the stream was acknowledged
      -- before (`ackedStreamOffset_zero_of_synAcked_false`), our FIN in flight or not
      have hui := hia.2.1
      have hss0 := hmatch0.snd_sync hft hiss_max0
      have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
        rw [hss0.2.2.2.1, hui]; exact decide_eq_false (Nat.lt_irrefl _)
      have h0 := TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
        htr.1 htr.events_ok hsa0
      have hold_off : ackedStreamOffset inc.agreed inc.proto =
          c.send.una.val - (c.send.iss.val + 1) := by
        change ackedStreamOffset inc.agreed inc.proto = 0 at h0
        rw [h0]
        have := congrArg UScalar.val hui
        omega
      have hsaNew : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
        have h1 := hsnd1.2.2.2.1
        rw [sndState_react inc x m es hes, k_una, k_iss,
          show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
            rw [proto_procInc inc x m []]; exact List.append_nil _] at h1
        exact h1.trans (decide_eq_true (by have := env.iss_le_una; omega))
      exact advancing_ack_urgent_sync_of_offset hmatch0 hft hold_off env.una_le_max env.flight_le
        (Or.inr ⟨hui, hsaNew⟩) hadv hrange.2 hnew hes k_iss (by rw [t_cold]; exact a_urg)
        (by rw [t_cold]; exact a_uact)
    have hsa := hsa_of hia
    by_cases hsent : ∃ at', c.send.fin = .Sent at'
    · -- FIN-WAIT-1 with our FIN in flight: the old offset is SND.UNA - ISS - 1 as well
      -- (`ackedStreamOffset_eq_of_finSent`).
      obtain ⟨at', hf⟩ := hsent
      have hfw1 : c.state = .FinWait1 := by
        rcases hest.1 with he | he
        · exact absurd hf (hRows.est_fin_unsent at_ c hslot he at')
        · exact he
      obtain ⟨hua, hmx⟩ := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm
        hmatch0 (Or.inr (Or.inr hfw1)) at' hf
      have hfinpos := (hwf.connected hft).fin_sent
      have hold_off := TcpLayerTopDataSend.ackedStreamOffset_eq_of_finSent (bufLaw laws)
        (runsLaw laws) htr hmatch0 hft hf hsa hua ((hfinpos at' hf).1 hua) hmx env.flight_le
      exact advancing_ack_urgent_sync_of_offset hmatch0 hft hold_off env.una_le_max env.flight_le
        (Or.inl hsa) hadv hrange.2 hnew hes k_iss (by rw [t_cold]; exact a_urg)
        (by rw [t_cold]; exact a_uact)
    have hfinNQ : c.send.fin = .None ∨ c.send.fin = .Queued := by
      cases hf : c.send.fin with
      | None => exact Or.inl rfl
      | Queued => exact Or.inr rfl
      | Sent at' => exact absurd ⟨at', hf⟩ hsent
    exact advancing_ack_urgent_sync (l' := l') (nm' := slotRecordId at_ c') htr hmatch0 hft
      hfinNQ env.iss_le_una env.una_le_max env.flight_le (hRows.send_max_le_buf at_ c hslot hft)
      hsa hadv hrange.2 hnew hes k_iss (by rw [t_cold]; exact a_urg) (by rw [t_cold]; exact a_uact)
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    goStep_adv_rowMatch hR hRows hNB hDue hHoldClock hslot hcs_nm hmatch0 env hrecv hdec hsg hbts hrep hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hlift hadv hce_back samp hsamp m hx hes hinc' hl' _hrest w_rto_hold w_karn_covered optRtt es2 hes_split hes2_rtt w_rtt_native htime w_rtt_contained hfields h_pending_report_pullable hclk hnow' hissRow hsnd hsend_fields hsb hkarn hArm.2 hrto_field hretrans hlast_send_rto hretrans_sync hurgent_sync
  -- The idle clauses.
  have hidl_dl := hNB.idle_deadlines_exact at_ c hslot
  have hidle_cl : (c'.user_timeout_at ≠ seq.FAR →
        c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
        (c'.send.una.val < c'.send.max.val ∨
          (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
      (c'.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
      (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
        (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.Off →
          c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
          c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.On →
          c'.keep_alive_at.val = keepAliveDeadline c' ∧
          c'.user_timeout_at.val = userTimeoutDeadline c') ∧
        KaOwedDue c') ∧
      c'.keep_alive_from.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      have hoff2 : c2.idle = .Off := a_idle.trans hid0
      obtain ⟨e_idle, e_ka, e_ut, e_kao, e_kaf, e_lh⟩ := t_off hoff2
      obtain ⟨w1, w2, w3⟩ := w_idle_off hid0
      obtain ⟨d_min, d_kao, d_off, -⟩ := hidl_dl
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hid0
      have ka' : c'.keep_alive_at = seq.FAR := (e_ka.trans w2).trans f_ka
      have ut' : c'.user_timeout_at = seq.FAR := (e_ut.trans w3).trans f_ut
      have kao' : c'.keep_alive_owed = conn.KeepAlive.No := (e_kao.trans a_kao).trans f_kao
      have hfar_idle : c'.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [e_idle, w1, d_min, f_ka, f_ut, Nat.min_self]
      refine ⟨fun hne => absurd ut' hne, fun hne => absurd hfar_idle hne,
        ⟨by rw [hfar_idle, ka', ut', Nat.min_self], fun _ => kao',
          fun _ => ⟨ka', ut', kao'⟩, (fun hon => by rw [k_idle, hid0] at hon; cases hon),
          KaOwedDue.of_no kao'⟩,
        by rw [e_kaf, a_kaf, k_now]; exact o_kaf, by rw [e_lh, a_lh, k_now]; exact o_lh⟩
    | On =>
      have hon2 : c2.idle = .On := a_idle.trans hid0
      obtain ⟨e_kao, e_kaf, e_lh, hcl⟩ := t_on hon2 (by rw [a_kam]; exact o_kam)
        (by rw [a_utm]; exact o_utm)
        (by rw [a_kam, a_utm]; intro hb; rw [o_iff.mpr hb] at hid0; cases hid0)
        (by rw [a_iss, a_una']; have := env.iss_le_una; omega)
        (by rw [a_now]; exact w_outstanding)
      exact ⟨hcl.ut_valid, hcl.idle_pos,
        ⟨hcl.idle_min, fun _ => e_kao, (fun hoff => by rw [k_idle, hid0] at hoff; cases hoff),
          fun _ => ⟨hcl.ka_exact, hcl.ut_exact⟩, KaOwedDue.of_no e_kao⟩,
        by rw [e_kaf, k_now, a_now], by rw [e_lh, k_now, a_now]⟩
  -- `unacked_rto_armed` and the retransmission half of `zwp_armed`.
  have h_unacked_core : ∀ t0, TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto = some t0 →
      c'.send.una.val < c'.send.max.val ∧
      (c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock) := by
    intro t0 ht0
    rw [hinc'] at ht0
    obtain ⟨sameNow, hlt, harm⟩ := go_slice_advancing_unacked_rto_armed (bufLaw laws)
      (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack
      hgo hrun hest hrfin hgeometry hfin hverd hbytes hlift hadv hes hUnaX hNxtX t0 ht0
    have live : c.state ≠ .TimeWait := hest.takesText.ne_timeWait
    exact ⟨hlt, ack_rto_armed_at_host harm hHoldClock hft live o_rhi hclk hnow'
      (by rw [sameNow]; exact hnow')⟩
  have h_unacked : ∀ t0, TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto = some t0 →
      c'.send.una.val < c'.send.max.val ∧
      (RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock) :=
    fun t0 ht0 => ⟨(h_unacked_core t0 ht0).1, Or.inr (h_unacked_core t0 ht0).2⟩
  -- `unacked_retransmit_armed`: `una < max` is the spec's outstanding data (`una ≠ nxt`).
  have h_unacked_retransmit : c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        c'.state = .Listen := by
    intro hlt
    have hft' : HasFourTuple c'.state := ht'.hasFourTuple
    have hlt' : c'.send.iss.val < c'.send.max.val := by
      rw [k_iss, k_max]; have := env.una_le_max; omega
    obtain ⟨n_iss, n_una, n_nxt, -⟩ := hsnd hft' hlt'
    have hne : (UInt32.ofNat c'.send.una.val != UInt32.ofNat c'.send.max.val) = true :=
      ofNat32_bne hlt
        (by rw [congrArg UScalar.val k_max, congrArg UScalar.val k_una]
            exact flight_sub_lt hadv env.flight_le)
    have heo : TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
        some (UInt32.ofNat c'.send.una.val) := by
      show (if (sndState inc'.agreed inc'.proto).iss.isSome &&
          (sndState inc'.agreed inc'.proto).una != (sndState inc'.agreed inc'.proto).nxt
        then some (sndState inc'.agreed inc'.proto).una else none) = _
      rw [n_iss, n_una, n_nxt, hne]
      rfl
    exact (h_unacked_core _ heo).2.imp id Or.inl
  have h_zwp_rto : c'.send.una.val < c'.send.next.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock := by
    intro hlt
    have hft' : HasFourTuple c'.state := ht'.hasFourTuple
    have hlt' : c'.send.iss.val < c'.send.max.val := by
      rw [k_iss, k_max]; have := env.una_le_max; omega
    obtain ⟨n_iss, n_una, n_nxt, -⟩ := hsnd hft' hlt'
    have hne : (UInt32.ofNat c'.send.una.val != UInt32.ofNat c'.send.max.val) = true :=
      ofNat32_bne (Nat.lt_of_lt_of_le hlt t_nm)
        (by rw [congrArg UScalar.val k_max, congrArg UScalar.val k_una]
            exact flight_sub_lt hadv env.flight_le)
    have heo : TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
        some (UInt32.ofNat c'.send.una.val) := by
      show (if (sndState inc'.agreed inc'.proto).iss.isSome &&
          (sndState inc'.agreed inc'.proto).una != (sndState inc'.agreed inc'.proto).nxt
        then some (sndState inc'.agreed inc'.proto).una else none) = _
      rw [n_iss, n_una, n_nxt, hne]
      rfl
    exact (h_unacked _ heo).2
  refine ⟨{
    toRowClauses := (hRows.rows at_ c hslot).frame [.coldMask, .coldTx, .coldRx, .state, .reset,
        .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin, .recvNext,
        .recvEdge, .recvStorage, .recvLen, .ends, .tsOffset, .receiveShift, .scaling, .earlyLen,
        .offerTimestamps, .activeTsOffer, .stamps]
      (by row_same <;> first | exact t_r2s.1 | exact t_r2s.2)
      (by
        row_rest
        case coldMaskSound =>
          exact go_slice_cold_mask_sound (bufLaw laws) (runsLaw laws) env hwf.recv_ring
            hwf.early_runs hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hverd hbytes
        case liveNoReset =>
          exact fun _ => t_reset.trans (hRows.live_no_reset at_ c hslot (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h))
        case liveNoCloseReport =>
          exact fun _ => by
            rw [t_rep.1]; exact hRows.live_no_close_report at_ c hslot (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h)
        case estFinNone =>
          exact fun h => by
            rw [k_sfin]
            exact hRows.est_fin_none at_ c hslot (TcpLayerTopDataGeneralGoTakesText.ackedState_eq_established (t_stA.symm.trans h))
        case closedFinNone =>
          exact fun h => by rcases ht' with e | e | e <;> rw [e] at h <;> cases h
        case issLt =>
          rw [k_iss]; exact hRows.iss_lt at_ c hslot
        case estRecvFin =>
          exact fun _ => h_no_recv_fin
        case rxShiftEq =>
          rw [t_slen]; exact hRows.rx_shift_eq at_ c hslot
        case synUnaIssSync =>
          intro _
          refine ⟨fun h => ?_, fun h => (hsyn_acked h).elim⟩
          exact absurd h (by rcases ht' with e | e | e <;> rw [e] <;> intro hh <;> rcases hh with hh | hh <;> cases hh)
        case tsOffsetSync =>
          exact (hRows.ts_offset_sync at_ c hslot).of_stamps (fun _ => hft)
            (by rcases ht' with e | e | e <;> rw [e] <;> nofun) t_ends t_tso (by rw [t_agr])
        case receiveShiftSync =>
          exact fun _ => by
            have h0 := hRows.receive_shift_sync at_ c hslot hft
            rw [t_agr]
            rcases hest.1 with he | he <;> rcases ht' with e | e | e <;> rw [he] at h0 <;> rw [e] <;>
              exact h0.trans (by cases c.agreed.scaling <;> rfl)
        case preSyncClean =>
          rcases ht' with e | e | e <;> rw [e] <;>
            exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun hh => by cases hh)⟩
        case sendMaxLeBuf =>
          exact fun _ => sendSpace)
    slot_wf := by
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w14, w15, w16⟩ := h_slot_wf hmatch'
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, by rw [k_kam]; exact o_kam,
        by rw [k_utm]; exact o_utm,
        by rw [h_settings]; exact hwf.keep_alive_intvl_ms_ok,
        by rw [h_settings]; exact hwf.keep_alive_probes_ok,
        by rw [k_idle, k_kam, k_utm]; exact o_iff, w14, w15,
        fun hft' => ?_,
        TcpLayerTopDataGeneralClassify.go_slice_flight env (hest.1.imp_right Or.inl) hwf.recv_ring
          hwf.early_runs hle hedge' hbytes hrun,
        TcpLayerOuter.open_general_initial_none hwf.initial_none hrun k_iss k_max⟩
      obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        x25, x26, x27, x28, x30⟩ := w16 hft'
      exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        rtoRange.1, rtoRange.2, hidle_cl.2.2.2.1,
        by rw [t_retrans, k_now]; exact w_una_since,
        by rw [t_os, k_now]; exact w_outstanding,
        hidle_cl.2.2.2.2,
        x25, x26, x27, x28,
        by rw [t_retrans, k_now]; exact w_probe_since, x30⟩
    rto_floor := fun hne => by
      rw [t_rt] at hne ⊢
      obtain ⟨t, ht, hfl⟩ := w_rto hne
      exact ⟨t, by rw [k_now]; exact ht, by rw [t_rtt]; exact hfl⟩
    persist_floor := fun finite => by
      have kept := persist.resolve_right finite
      have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
      obtain ⟨t, before, floor⟩ := hNB.persist_floor at_ c inc hact oldFinite
      exact ⟨t, by rw [k_now]; exact before, by rw [kept]; exact floor⟩
    persist_at_una := persistWake.clock_mono hclk
    time_wait_exact := fun tw => absurd tw ht'.ne_timeWait
    time_wait_only := fun inactive => by
      obtain ⟨a, b⟩ := hNB.time_wait_only at_ c hslot (by
        rcases hest.1 with he | he <;> simp [ClosingTimerInactive, he])
      obtain ⟨timer, marker⟩ := closingFrame inactive
      exact ⟨timer.trans a, marker.trans b⟩
    user_timeout_valid := hidle_cl.1
    idle_positive_and_eligible := hidle_cl.2.1
    idle_deadlines_exact := hidle_cl.2.2.1
    rtt_min_floor := by rw [configEq]; exact hNB.rtt_min_floor at_ c hslot
    timers_wake_eq := by
      rcases t_wake with h | h
      · exact h
      · rw [h]
        rcases (htwk hest.ne_closing hest.ne_lastAck).2 with h2 | h2
        · exact h2
        · rw [h2]; exact hNB.timers_wake_eq at_ c hslot
    owed_conn_replies := fun hne => by
      rw [hproto, hagreed, owedReplies_cwnd _ _ _ hws] at hne
      obtain ⟨reply, owed⟩ := List.exists_mem_of_ne_nil _ hne
      rcases TcpLayerOwedReplies.owed_processed (c := c) (ce := ce) hphase hmatch0.not_ended hact_x
        (by rw [hx]; rfl) (by rw [hx]; rfl) (by rw [hx]; exact hverd) reply owed with
        before | ⟨hin, unpaced, -⟩
      rotate_left
      · rw [hx] at hin unpaced
        exact Or.inl (Or.inl (goStep_slice_recv_tail_untaken hRows hslot hmatch0 env hrecv hseg hdisc hce
          hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry
          history hfin hverd hce_back hbytes hdata samp hsamp hin unpaced).1)
      -- a row past SYN-RECEIVED holds no SYN,ACK retry
      refine Or.inl (hready ((hDue.owed_conn_replies at_ c inc hact ?_).resolve_right
        (fun held => ?_)))
      · exact List.ne_nil_of_mem before
      · rcases hest.1 with he | he <;> exact conn.State.noConfusion (he.symm.trans held.2.1)
    active_open_syn_due := fun hss => absurd hss ht'.ne_synSent
    ack_deadline_armed := by
      have h0 := hArm
      rw [hagreed, hinc', hl', hid]
      rw [← hx, hid] at h0
      exact ack_armed_react hes
        (fun e he => by
          rw [List.mem_append] at he ⊢
          rcases he with he | he
          · exact Or.inl he
          · rw [List.mem_singleton] at he; subst he; exact Or.inr List.mem_cons_self)
        h0.1
    unacked_rto_armed := h_unacked
    unacked_retransmit_armed := h_unacked_retransmit
    zwp_armed := fun b hb hlen =>
      ⟨fun he => Or.inl (Or.inl (t_len (by rw [he]; omega))), h_zwp_rto⟩
    fin_queued_progress := fun hq => Or.inl (Or.inl (t_finq (by rw [hq]; intro hh; cases hh)))
    fin_queued_ready := fun hq _ _ _ => .inl (Or.inl (t_finq (by rw [hq]; intro hh; cases hh)))
    text_kept := fun _ _ he hlen _ _ _ => .inl (Or.inl (t_len (by
      have e : c'.send.una.val = c'.send.max.val := by rw [he]
      omega)))
    unsent_progress := fun _ _ hlen he => Or.inl (Or.inl (t_len (by
      have e : c'.send.una.val = c'.send.max.val := by rw [he]
      omega)))
    pending_reset_tracked := fun hne =>
      absurd (t_reset.trans (hRows.live_no_reset at_ c hslot (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h))) hne
    pending_report_pullable := h_pending_report_pullable
    from_tw_clear := by rw [t_reopen]; exact w_from_tw
    ecn_hold_clock := ack_hold_source_at_host
      (go_slice_hold_source (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs
        hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes)
      hHoldClock hft (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) o_rhi rtoRange.2 hclk hnow'
      (by rw [k_now]; exact hnow')
    fresh_isn := FreshIsnClock.of_takes_text ht' }, ?_⟩
  exact hrto_pair.2

#print axioms goStep_adv_procRowOk

end TcpLayerTopDataGeneralGoAdvRow
