import TcpLayer.Lemmas.Frame.Outer.OpenGeneralDeferredFirst
import TcpLayer.Lemmas.Row.Edge.GoEdge
import FictionetLayerTcp
import TcpLayer.Lemmas.Frame.Outer.OpenGeneralInitialNone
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Host.ColdMask
import TcpLayer.Lemmas.Data.General.Go.Host.Match.GoSliceMatchFields
import TcpLayer.Lemmas.Data.General.Go.Host.Persist.GoSliceAckView
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceSlotWf
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceTailOwes
import TcpLayer.Lemmas.Data.General.Go.Host.Take.TakeGeneralGoRow
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Keep.GoSliceKeep
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.GoStepSliceReact
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.Slice.Arm
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceFlight
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.BindingQuiet
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option warningAsError false -- WIP
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckReact

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame
open TcpLayerTopDataGeneralGoLog (procInc BurstEntry)

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-! ## The processed row with the reaction -/

variable {M Bf Rn Rw Ow : Type}

/-- `ProcRowOk` of the processed row on the same-ACK slice for the record's log
with quiet reaction entries `es` after the arrival (`hes`), and their host
events after `procEv`, with every field of the match except three a named
premise. Those three are proved for the arrival alone and carried over the
reaction: `ts_sync` (`TcpLayerTopDataGeneralGoAdvRow.ts_sync_react`),
`ack_timer_unacked` (reads no log) and `snd_sync` (`react_frame` with
`react_kept`); `ack_deadline_armed` by
`TcpLayerTopDataGeneralGoAdvRow.ack_armed_react`; `unacked_rto_armed` and the
retransmission half of `zwp_armed` from the earliest outstanding octet, which
`cwndReduced` events leave as it was. -/
theorem same_ack_procRowOk_react {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)} {es : List (Entry Msg)}
    {rest : List (CallsEv Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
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
    -- the record's new last log
    (hx : x = openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp)
    (hes : ∀ e ∈ es, QuietEntry e)
    (hinc' : inc' = procInc inc (Entry.received x m :: es))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
    -- the fields of the processed row's match other than `ts_sync`, `ack_timer_unacked`
    -- and `snd_sync`
    (hfields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync → f ≠ .edge_sync → f ≠ .orphan_release →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    -- at SND.UNA = ISS (the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left), `snd_sync` of the
    -- processed row against the log with the arrival alone
    (hsndIss : c.send.una = c.send.iss → Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]))
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    -- the other clauses of `ProcRowOk`
    (h_cold_mask_sound : ColdMaskSound c')
    (h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None)
    (h_live_no_close_report : c'.state ≠ .Closed →
    c'.reports.close = conn.CloseReport.None)
    (h_rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val)
    (h_retrans_limits_wf : c'.retrans.r2_syn_ms = 180000#u64 ∧ c'.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (h_ts_offset_sync : TsOffsetSync key c')
    (h_receive_shift_sync : HasFourTuple c'.state →
    c'.agreed.receive_shift.val =
      (match c'.state, c'.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0))
    (h_pre_sync_clean : (c'.state = .Closed →
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
    (c'.state = .Listen →
      c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
    (c'.state = .SynSent →
      c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
      c'.send.max.val ≤ c'.send.iss.val + 1 ∧
      c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      c'.early.len = 0#usize))
    (h_rto_range : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000)
    (h_timers :
      (c'.timers.persist ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
      PersistWake s.clock c' ∧
      (c'.state = .TimeWait →
        c'.timers.time_wait.val =
          min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        c'.incarnation.tw_at_far =
          decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
      (1000 ≤ c'.rtt_config.minimum.val ∧
        c'.rtt_config =
          { granularity := 1#u64, initial_rto := 1000#u64,
            minimum := 1000#u64, maximum := some 60000#u64 }))
    (h_send_max_le_buf : c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (h_slot_wf : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' →
      RingWf (bufLaw laws) c'.recv_buffer ∧
      RingWf (bufLaw laws) c'.send_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
      ((bufLaw laws).view c'.send_buffer.storage).length = config.send_bytes.val ∧
      config.early_runs.val ≤ ((runsLaw laws).view c'.early.rows).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
        (min c'.recv.edge.val
          (c'.recv.next.val +
            (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
      (c'.state = .Closed →
        c'.owes = (match c'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
        c'.timers.wake = seq.FAR ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      (c'.state = .Listen →
        c'.timers.wake = seq.FAR ∧
        RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
        c'.generation.val > 0) ∧
      (HasFourTuple c'.state →
        seq.CYCLE.val ≤ c'.send.iss.val ∧
        c'.send.iss.val ≤ c'.send.una.val ∧
        c'.send.una.val ≤ c'.send.next.val ∧
        c'.send.next.val ≤ c'.send.max.val ∧
        c'.send.max.val < seq.LIMIT.val ∧
        (c'.send.max.val - c'.send.una.val + finRoom c'.send.fin ≤ 1073741826 ∧ sendEnd c' + 3 + isnRoom c' ≤ seq.LIMIT.val) ∧
        c'.send.window.val ≤ 1073741824 ∧
        c'.send.max_window.val ≤ 1073725440 ∧
        c'.agreed.send_shift.val ≤ 14 ∧
        c'.agreed.receive_shift.val ≤ 14 ∧
        seq.CYCLE.val ≤ c'.recv.irs.val ∧
        c'.recv.irs.val ≤ c'.recv.next.val ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
        c'.recv.edge.val < seq.LIMIT.val - 1 ∧
        (RttProofs.config c'.rtt_config).Valid ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        TxChecksumAndMtuOk c' ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
          (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
          (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) ∧
        c'.recv.edge.val - c'.recv.next.val ≤
          ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
        RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
          c'.generation.val > 0))
    (h_owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
    RowReadyOrDeferred c')
    -- for `unacked_rto_armed`: the host clock does not go back, the row's clock is at
    -- most the host's, and a row ready to send or deferred stays so
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (priorHold : EcnHoldClock c s.clock)
    (keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hready : RowReadyOrDeferred c → RowReadyOrDeferred c')
    -- the persist half of `zwp_armed` (SND.UNA = SND.NXT)
    (h_zwp_persist : ∀ b, TcpProtoSpec.peerAckWindow inc'.agreed inc'.proto = some (b, 0) →
    0 < c'.send_buffer.len.val →
    c'.send.una = c'.send.next →
      RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)
    (h_fin_queued_progress : c'.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred c' ∨
    c'.send.una.val < c'.send.max.val ∨
    TcpLayerTopInv.QueuedOutputTimer c' s'.clock)
    (h_fin_queued_ready : c'.send.fin = conn.Fin.Queued →
    c'.send.una = c'.send.max → c'.send_buffer.len = 0#usize →
    c'.ecn.timer_hold = false →
    RowReadyOrDeferred c')
    (h_text_kept : TextKept c')
    (h_front : c'.send.next = c'.send.una → 0 < c'.send_buffer.len.val → RowReadyOrDeferred c')
    (h_fin : c'.send.fin ≠ .None → RowReadyOrDeferred c')
    (h_unsent_progress : HasFourTuple c'.state →
    c'.state ≠ .SynSent →
    0 < c'.send_buffer.len.val →
    c'.send.una = c'.send.max →
    RowReadyOrDeferred c' ∨
    TcpLayerTopInv.QueuedOutputTimer c' s'.clock)
    (h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true)
    (h_pending_report_pullable : ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) →
    c'.reports.pending = true ∧ s'.reports_owed = true) :
    ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ c' inc' := by
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_rlo := (hwf.connected hft).rto_min
  have o_rhi := (hwf.connected hft).rto_max
  have o_kaf := (hwf.connected hft).keep_alive_from
  have o_us := (hwf.connected hft).una_since
  have o_os := (hwf.connected hft).outstanding_since
  have o_lh := (hwf.connected hft).last_heard
  have hroom := (hwf.connected hft).window_storage
  have o_ps := (hwf.connected hft).probe_since
  have o_kam := hwf.keep_alive_ms_ok
  have o_utm := hwf.user_timeout_ms_ok
  have o_iff := hwf.idle_off_iff
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  obtain ⟨t1, t2, t3, t4⟩ := h_timers
  have hts := go_slice_ts_sync (bufLaw laws) (runsLaw laws) (l' := l') (nm' := slotRecordId at_ c')
    (bts := bts)
    env hmatch0 hwf.recv_ring hwf.early_runs hroom hle (by have := hedge; omega) hseg hrst hsyn hack
    hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes (ce && ecnOn c)
    (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp m
  obtain ⟨a1, a2⟩ := goStep_slice_ack_armed (s' := s') hRows hDue hslot hcs_nm hmatch0 env hrecv
    hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history
    hfin hverd hce_back hbytes hdata samp hsamp m
  obtain ⟨-, -, k_una, k_next, k_now, h'st, h'tw, h'twf, h'wake, hsend, k_iss, k_max, k_buf, k_fin, k_rtt,
    k_ro, -, k_rt, k_us, k_ps, k_os, k_idle, k_kam, k_utm, k_off, k_on, _⟩ :=
    go_slice_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin
      hgeometry hfin hverd hnoadv hbytes o_kam o_utm o_iff o_os
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, view, _⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle (by have := hedge; omega)
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨⟨owner, _⟩, releaseHistory⟩ := TcpLayerTopDataGeneralGoAdvTail.orphan_release_after_open_ack
    env hmatch0 hft hgo view (l' := l') (nm' := slotRecordId at_ c')
    (inc' := inc') (by rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries])
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
      (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) (by rw [hcs_nm]; simp) hmatch0
  -- The clock clauses of `slot_wf`: SND.UNA's, the outstanding, keep-alive, last-heard and
  -- probe times are at most now; the RTO is in range.
  have w_kaf : c'.keep_alive_from.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val := by
    rw [k_now]
    cases hid : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, e1, e2⟩ := k_off hid
      rw [e1, e2]; exact ⟨o_kaf, o_lh⟩
    | On =>
      obtain ⟨-, e1, e2, -⟩ := k_on hid
      rw [e1, e2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have w_us : c'.retrans.una_since.val ≤ c'.now.val := by
    rw [k_now]; rcases k_us with h | h <;> rw [h]; exact o_us
  have w_os : c'.outstanding_since.val ≤ c'.now.val := by
    rw [k_now]; rcases k_os with h | h <;> rw [h]; exact o_os
  have w_ps : c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val := by
    rw [k_now]
    rcases k_ps with h | h
    · rw [h]; exact o_ps
    · exact Or.inl h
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
        KaOwedDue c') := by
    cases hid : c.idle with
    | Off =>
      obtain ⟨e_idle, e_ka, e_ut, e_kao, -, -⟩ := k_off hid
      obtain ⟨d_min, d_kao, d_off, -⟩ := hidl_dl
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hid
      have hfar_idle : c'.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [e_idle, d_min, f_ka, f_ut, Nat.min_self]
      refine ⟨fun hne => absurd (e_ut.trans f_ut) hne, fun hne => absurd hfar_idle hne,
        ⟨by rw [hfar_idle, e_ka, e_ut, f_ka, f_ut, Nat.min_self], fun _ => e_kao.trans f_kao,
          fun _ => ⟨e_ka.trans f_ka, e_ut.trans f_ut, e_kao.trans f_kao⟩,
          (fun hon => by rw [k_idle, hid] at hon; cases hon), KaOwedDue.of_no (e_kao.trans f_kao)⟩⟩
    | On =>
      obtain ⟨e_kao, -, -, hcl⟩ := k_on hid
      exact ⟨hcl.ut_valid, hcl.idle_pos,
        ⟨hcl.idle_min, fun _ => e_kao, (fun hoff => by rw [k_idle, hid] at hoff; cases hoff),
          fun _ => ⟨hcl.ka_exact, hcl.ut_exact⟩, KaOwedDue.of_no e_kao⟩⟩
  have hfar60 : 60000 < seq.FAR.val := by rewrite [seq.FAR_eq]; decide
  have hreact : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
    fun e he => quietEntry_react (hes e he)
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact
  subst hx
  -- `snd_sync` against the log with the arrival alone: `go_snd_sync` past our SYN, `hsndIss` at
  -- SND.UNA = ISS
  have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m])
      (slotRecordId at_ c') c' (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m]) := by
    by_cases hui : c.send.una = c.send.iss
    · exact hsndIss hui
    have hsa : c.send.iss.val < c.send.una.val := by
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
      have := env.iss_le_una
      omega
    dsimp only [Fld.holds]
    exact TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (bufLaw laws) (runsLaw laws) env
      hmatch0 hest hsa hshift hseg hsyn hack rfl rfl hgo hsend
  -- the log with the arrival alone (`inc1`, `l1`) and the reaction after it
  have hsplit : procInc inc (Entry.received
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m ::
        es) =
      Inc.appendOwn (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m])
        (es.map Ev.entry) := by
    simp [procInc, Inc.appendOwn, List.append_assoc]
  have hkept := react_kept (deviceMtu := deviceMtu) (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m])
    (procInc inc [Entry.received
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m])
    rest es hes
  have hl1 : l ++ procEv (slotRecordId at_ c) inc.pair
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m :: rest =
      (l ++ [procEv (slotRecordId at_ c) inc.pair
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m]) ++
      rest := by
    simp
  -- the earliest outstanding octet: the reaction adds only `cwndReduced` events
  have hEO : TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
      TcpProtoSpec.earliestOutstanding inc.agreed inc.proto := by
    obtain ⟨heq, -⟩ := TcpLayerTopDataGeneralGoAckSndRow.go_earliestOutstanding (m := m)
      (x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp)
      (bufLaw laws) (runsLaw laws) hmatch0 hest hiss_max (fun four sent => by
        have h := hsnd1
        dsimp only [Fld.holds] at h
        exact ⟨(h four sent).1, (h four sent).2.1, (h four sent).2.2.1⟩)
      (by rw [h'st]; trivial) k_iss k_una k_max
    rw [← heq, hinc', hsplit, appendOwn_proto, TcpLayerTopDataGeneralGoLog.entries_map_entry,
      appendOwn_agreed]
    exact cw_list (TcpProtoSpec.earliestOutstanding _)
      (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.earliestOutstanding_cw true t p _) _ _ hws
  have h_hold_clock : EcnHoldClock c' s'.clock :=
    ack_hold_source_at_host
      (TcpLayerTopDataGeneralGoHost.go_slice_hold_source (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs
        hroom hle (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes)
      priorHold hft (by rcases hest with e | e | e <;> rw [e] <;> exact conn.State.noConfusion)
      o_rhi h_rto_range.2 (hRows.connected hslot hft).rto_min h_rto_range.1 hclk hnow' k_now
  have h_unacked_rto_armed : ∀ t0, TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
        some t0 →
      c'.send.una.val < c'.send.max.val ∧
      (RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock c' s'.clock) := by
    intro t0 ht0
    rw [hEO] at ht0
    obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ c inc t0 hact ht0
    refine ⟨by rw [k_una, k_max]; exact hlt, ?_⟩
    rcases k_rt.1 with hk | hk
    · rcases hdisj with h | h | h
      · exact Or.inl (hready h)
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (h.of_frame (by rw [k_rtt]) keepHold hclk))
    · rcases rto_deadline_armed c with h | h
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (Or.inl (by rw [k_rtt]; omega)))
  -- `unacked_retransmit_armed`: SND.UNA and SND.MAX as they were; the timer kept or rearmed
  have h_unacked_retransmit_armed : c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        c'.state = .Listen := by
    intro hlt
    rw [k_una, k_max] at hlt
    rcases k_rt.1 with hk | hk
    · rcases hDue.unacked_retransmit_armed at_ c inc hact hlt with h | h | hl
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (h.of_frame (by rw [k_rtt]) keepHold hclk))
      · rcases hest with e | e | e <;> rw [e] at hl <;> cases hl
    · rcases rto_deadline_armed c with h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (Or.inl (by rw [k_rtt]; omega)))
  -- the retransmission half of `zwp_armed`
  have h_zwp_rto : c'.send.una.val < c'.send.next.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock c' s'.clock := by
    intro hlt
    have w_nm := (hwf.connected hft).next_le_max
    obtain ⟨-, hold⟩ := TcpLayerTopDataGeneralGoAckSndRow.go_earliestOutstanding (m := m)
      (x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp)
      (bufLaw laws) (runsLaw laws) hmatch0 hest hiss_max (fun four sent => by
        have h := hsnd1
        dsimp only [Fld.holds] at h
        exact ⟨(h four sent).1, (h four sent).2.1, (h four sent).2.2.1⟩)
      (by rw [h'st]; trivial) k_iss k_una k_max
    rw [k_una, k_next] at hlt
    have hne : (UInt32.ofNat c.send.una.val != UInt32.ofNat c.send.max.val) = true := by
      rw [bne_iff_ne, ne_eq]
      intro h
      have h2 := congrArg UInt32.toNat h
      simp only [UInt32.toNat_ofNat'] at h2
      have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
      rw [h32] at h2
      have := env.flight_le
      omega
    rw [hne] at hold
    simp only [↓reduceIte] at hold
    exact (h_unacked_rto_armed _ (hEO.trans hold)).2
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    apply rowMatchesInc_ofFields
    intro f
    by_cases hf1 : f = .ts_sync
    · subst hf1
      rw [hinc']
      exact TcpLayerTopDataGeneralGoAdvRow.ts_sync_react hreact hts
    · by_cases hf2 : f = .ack_timer_unacked
      · subst hf2
        exact a2
      · by_cases hf3 : f = .snd_sync
        · subst hf3
          rw [hinc', hl', hsplit, hl1]
          exact react_frame .snd_sync (by decide)
            (fun o ho => hkept o (by
              simp only [Fld.logReads, List.mem_cons, List.not_mem_nil, or_false] at ho
              rcases ho with rfl | rfl <;> decide))
            hsnd1
        · by_cases hf4 : f = .edge_sync
          · subst hf4
            rw [hinc']
            exact TcpLayerEdge.go_edge_sync (bufLaw laws) (runsLaw laws) env hmatch0.butKarn
              hiss_max hshift hseg hack rfl rfl hgo hsend hreact
          · by_cases released : f = .orphan_release
            · subst f
              exact releaseHistory
            · exact hfields f hf1 hf2 hf3 hf4 released
  have slotRead := TcpLayerTopDataGeneralGoHost.go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0
    env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp hsamp l' inc'
  have h_est_recv_fin := slotRead.1
  have h_settings := slotRead.2.2.1
  subst hinc' hl'
  exact {
    cold_mask_sound := h_cold_mask_sound
    live_no_reset := h_live_no_reset
    live_no_close_report := h_live_no_close_report
    est_fin_none := fun h' => by rw [k_fin]; exact hRows.est_fin_none at_ c hslot (h'st.symm.trans h')
    est_recv_fin := fun _ => h_est_recv_fin
    closed_fin_none := fun closed => by
      rw [h'st] at closed; rcases hest with e | e | e <;> rw [e] at closed <;> cases closed
    iss_lt := by rw [k_iss]; exact hRows.iss_lt at_ c hslot
    rx_shift_eq := h_rx_shift_eq
    retrans_limits_wf := h_retrans_limits_wf.1
    next_rtt_default := h_retrans_limits_wf.2
    syn_una_iss_sync := fun _ => by
      refine ⟨(fun h => by
        rw [h'st] at h
        rcases h with h | h <;> rcases hest with e | e | e <;> rw [e] at h <;> cases h), fun h => ?_⟩
      rw [k_una, k_iss] at h
      rw [h'st]
      exact (hRows.syn_una_iss_sync at_ c hslot hft).2 h
    ts_offset_sync := h_ts_offset_sync
    receive_shift_sync := h_receive_shift_sync
    pre_sync_clean := h_pre_sync_clean
    send_max_le_buf := fun _ => h_send_max_le_buf
    slot_wf := by
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w14, w15, w16⟩ := h_slot_wf hmatch'
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, by rw [k_kam]; exact o_kam,
        by rw [k_utm]; exact o_utm,
        by rw [h_settings]; exact hwf.keep_alive_intvl_ms_ok,
        by rw [h_settings]; exact hwf.keep_alive_probes_ok,
        by rw [k_idle, k_kam, k_utm]; exact o_iff, w14, w15,
        fun hft' => ?_,
        TcpLayerTopDataGeneralClassify.go_slice_flight env hest hwf.recv_ring hwf.early_runs hle
          (Nat.lt_of_lt_of_le (hwf.connected hft).edge_lt_limit (Nat.sub_le _ _)) hbytes hrun,
        TcpLayerOuter.open_general_initial_none hwf.initial_none hrun k_iss k_max,
        .of_four (h'st ▸ hft),
        TcpLayerOuter.open_general_deferred_first hwf.deferred_first hrun env.syn_una
          (by rw [k_una, k_max]; exact env.una_le_max)⟩
      obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        x25, x26, x27, x28, x30⟩ := w16 hft'
      exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        h_rto_range.1, h_rto_range.2, w_kaf.1, w_us, w_os, w_kaf.2,
        x25, x26, x27, x28, w_ps, x30⟩
    rto_floor := fun hne => by
      rcases k_rt.1 with h | h
      · rw [h] at hne ⊢
        rw [k_now]
        exact rtoFloorOf_kept keepHold k_rtt (hNB.rto_floor at_ c inc hact hne)
      · refine ⟨c'.now.val, Nat.le_refl _, ?_⟩
        have floor := rtoFloorOf_le c'
        rw [k_rtt] at floor
        rw [h, k_now, TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
          TcpEffect.rtoMs_val]
        simp only [conn.Conn.rtt] at *
        omega
    persist_floor := t1
    persist_at_una := t2.clock_mono hclk
    time_wait_exact := t3
    time_wait_only := fun inactive => by
      have oldInactive : ClosingTimerInactive c := by
        rcases inactive with ⟨notTw, notArm⟩
        rw [h'st] at notTw notArm
        rw [owner] at notArm
        exact ⟨notTw, notArm⟩
      obtain ⟨a, b⟩ := hNB.time_wait_only at_ c hslot oldInactive
      exact ⟨h'tw.trans a, h'twf.trans b⟩
    user_timeout_valid := hidle_cl.1
    idle_positive_and_eligible := hidle_cl.2.1
    idle_deadlines_exact := hidle_cl.2.2
    rtt_min_floor := t4
    timers_wake_eq := by
      rcases h'wake with h | h
      · exact h
      · rw [h]; exact hNB.timers_wake_eq at_ c hslot
    owed_conn_replies := fun owed => Or.inl (h_owed_conn_replies owed)
    active_open_syn_due := fun hss => by
      rw [h'st] at hss; rcases hest with e | e | e <;> rw [e] at hss <;> cases hss
    ack_deadline_armed := TcpLayerTopDataGeneralGoAdvRow.ack_armed_react hreact
      (fun e he => List.mem_append.mpr (by
        rcases List.mem_append.mp he with h | h
        · exact Or.inl h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr List.mem_cons_self)) a1
    ecn_hold_clock := h_hold_clock
    fresh_isn := FreshIsnClock.of_takes_text (by rw [h'st]; exact hest)
    unacked_rto_armed := h_unacked_rto_armed
    unacked_retransmit_armed := h_unacked_retransmit_armed
    zwp_armed := fun b hb hlen =>
      ⟨fun he => (h_zwp_persist b hb hlen he).imp id (fun h => h.imp id (fun near => Or.inr (Or.inl near))),
        h_zwp_rto⟩
    window_waits := sorry
    fin_queued_progress := h_fin_queued_progress
    fin_queued_ready := fun q u e f => .inl (h_fin_queued_ready q u e f)
    text_kept := h_text_kept
    resend_owed := .of_waits (fun h => by rw [h'st] at h; rcases hest with e | e | e <;> rw [e] at h <;> cases h)
      (by rw [k_iss, k_una]; exact env.iss_le_una) h_send_max_le_buf
      (fun start => h_fin (by
        rw [k_una, k_iss] at start
        rw [k_fin]
        rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 start with h | h | h | h <;>
          first | exact hmatch0.fin_in_closing (Or.inl h) | rcases hest with e | e | e <;> rw [e] at h <;> cases h))
      h_front fun _ sent => h_fin (by rw [sent]; nofun)
    unsent_progress := h_unsent_progress
    pending_reset_tracked := h_pending_reset_tracked
    pending_report_pullable := h_pending_report_pullable
    from_tw_clear := by
      rw [k_ro]
      cases hf : c.reopen.from_tw
      · rfl
      · have := (hRows.reopen_saved_sync at_ c inc hact hf).1
        rcases hest with e | e | e <;> rw [e] at this <;> cases this }

#print axioms same_ack_procRowOk_react


end TcpLayerTopDataGeneralGoSameAckReact
