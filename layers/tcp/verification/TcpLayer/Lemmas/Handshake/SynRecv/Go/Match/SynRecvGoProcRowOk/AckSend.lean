import TcpLayer.Lemmas.Row.Edge.GoEdge
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import FictionetLayerTcp
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.GoReads
import TcpLayer.Lemmas.Frame.ButKarn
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Total
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.EarlyLast
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Probe.ZwpOfProbeSync
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextFinAccept
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextFinZeroQueue
import TcpLayer.Lemmas.Data.General.Go.Text.Open.AdvancingAckJoinsRetainedFin
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.Go.Ts.Frame
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Flight
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Row.SynRecvGoRowClauses
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Row.SynRecvGoTailOut
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Timers
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Frame.Outer.OpenGeneralKeepsBinding
import TcpLayer.Lemmas.Frame.BindingKept
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoMatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # The match of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoMatch`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing with
the variables below set to: SND.WND <- SEG.WND, SND.WL1 <- SEG.SEQ, SND.WL2 <-
SEG.ACK". The native run: `arrive_ack_with` on the SYN-RECEIVED row is
`accept_ack` on the row `synAckedRow` makes, which already holds SEG.WND,
SEG.SEQ and SEG.ACK as SND.WND, SND.WL1 and SND.WL2
(`TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage`); the
receive tail keeps the send side (`TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send`).

* `synRecv_go_ack_send`: the send side of the ACK stage's row `c2`: SND.UNA
  is the lifted SEG.ACK, past SND.UNA and at most SND.MAX; ISS and SND.MAX
  kept; SND.WND, SND.WL1 and SND.WL2 the segment's (the `take_window` that
  `accept_ack` runs on `synAckedRow` finds the window already taken from this
  segment and leaves it); SND.MAX.WND the larger of the old one and SEG.WND;
  the send buffer less the text the ACK covers (`advance_una_inner`); the
  clock, the agreement and the timestamp fields kept.
* `synRecv_go_snd_sync`: `RowMatchesInc.snd_sync` of the processed row
  against the record's new last log, by
  `TcpLayerTopCloseArriveClosingGoMatch.snd_sync_syn_acked`.
* `synRecv_go_edge_sync`: its `RowMatchesInc.edge_sync`.
-/

/-! ## The send side of the ACK stage -/

/-- **The send side of the ACK stage of a SYN-RECEIVED row** (see the module
comment). -/
theorem synRecv_go_ack_send {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    ∃ ack pos : U64,
      seq.lift_seq c.send.una sg.ack = ok ack ∧ seq.lift_seq c.recv.next sg.seq = ok pos ∧
      c.send.una.val < ack.val ∧ ack.val ≤ c.send.max.val ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧
      c2.send.iss = c.send.iss ∧ c2.send.una = ack ∧ c2.send.max = c.send.max ∧
      c2.send.max_window.val =
        max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift sg) ∧
      c2.send.window.val = TcpEffect.offeredWindow c.agreed.send_shift sg ∧
      c2.send.wl1 = pos ∧ c2.send.wl2 = ack ∧ c2.recv_cold = c.recv_cold ∧ c2.recv = c.recv ∧
      c2.send_buffer.len.val = c.send_buffer.len.val -
        (min ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
          max c.send.una.val (c.send.iss.val + 1)) ∧
      (∀ k, k < c2.send_buffer.len.val →
        ringByteAt (bufLaw laws) c2.send_buffer k = ringByteAt (bufLaw laws) c.send_buffer
          ((min ack.val (match c.send.fin with
            | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
            max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
      c2.now = c.now ∧ c2.agreed = c.agreed ∧ c2.ts_recent = c.ts_recent ∧
      c2.last_ack_sent = c.last_ack_sent ∧
      c2.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
      c2.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
      TcpLayerEdge.Took c.send c2.send ack (TcpEffect.offeredWindow c.agreed.send_shift sg) := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have sendRing := wf0.send_ring
  have board := wf0.sack_board
  have hConnected := wf0.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨ack, hlift, hout, hle, hadv⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have ackInside : TcpEffect.AckInside c ack := by
    by_contra outside
    have := hout outside
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack.val ≤ c.incarnation.send.max.val := ackInside.high
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val :=
    ackInside.window_low
  have advancing : c.incarnation.send.una.val < ack.val := by
    by_contra h
    have := hle ackInside (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w, mw, wl1, cm, hw, hmw, hwl1, -, mask, hacc⟩ := hadv hin1 hin2 advancing
  rw [← TcpLayerTopCloseArriveAckOfSynSpec.offeredWindow_flags] at hw
  rw [hacc] at hgo
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  obtain ⟨step', next', run', core, -, -, window, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
  have inRangeFacts := core
  have hiss2 := inRangeFacts.iss_kept
  have huna2 := inRangeFacts.una_after
  have hmax2 := inRangeFacts.max_kept
  have hmw2 := inRangeFacts.max_window_after
  have hrecv2 := inRangeFacts.recv_kept
  have hnow2 := inRangeFacts.clock_kept
  have hagr2 := inRangeFacts.agreed_kept
  have hrec2 := inRangeFacts.ts_recent_kept
  have hlas2 := inRangeFacts.last_ack_sent_kept
  have hrc2 := inRangeFacts.recv_cold_kept
  have htsat2 := inRangeFacts.ts_bytes_at_kept
  have htsb2 := inRangeFacts.ts_bytes_kept
  -- `take_window` on the opened row: its SND.WL1 and SND.WL2 already name this segment, so the
  -- window is taken again from it.
  obtain ⟨pos, hpos, hT, -⟩ := window.1 (Nat.le_of_lt advancing)
  have hpw : pos = wl1 := by
    have h : seq.lift_seq c.recv.next sg.seq = ok pos := hpos
    rw [hwl1] at h
    exact (TcpLayerArrive.ok_inj h).symm
  rw [hpw] at hT
  have again : (TcpProtoSpec.lt32 (UInt32.ofNat opened.send.wl1.val) (UInt32.ofNat wl1.val) ||
      (decide (UInt32.ofNat opened.send.wl1.val = UInt32.ofNat wl1.val) &&
        TcpProtoSpec.le32 (UInt32.ofNat opened.send.wl2.val) (UInt32.ofNat ack.val))) = true := by
    change (TcpProtoSpec.lt32 (UInt32.ofNat wl1.val) (UInt32.ofNat wl1.val) ||
      (decide (UInt32.ofNat wl1.val = UInt32.ofNat wl1.val) &&
        TcpProtoSpec.le32 (UInt32.ofNat ack.val) (UInt32.ofNat ack.val))) = true
    simp [TcpProtoSpec.le32]
  obtain ⟨windowNow, wl1Now, wl2Now, tookNow⟩ := hT again
  rw [sameNext]
  refine ⟨ack, wl1, hlift, hwl1, advancing, hin2, hin1, hiss2, ?_, hmax2, ?_, windowNow, wl1Now,
    wl2Now, hrc2, hrecv2, (window.2.2.1 advancing).1, (window.2.2.1 advancing).2, hnow2, hagr2,
    hrec2, hlas2, htsat2, htsb2, TcpLayerEdge.Took.of_ack_of_syn (wl1 := wl1) hw tookNow⟩
  · rw [huna2]
    simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte]
  · rw [hmw2]
    change max mw.val (TcpEffect.offeredWindow c.agreed.send_shift sg) = _
    rw [hmw, hw, Nat.max_assoc, Nat.max_self]

#print axioms synRecv_go_ack_send

/-! ## `snd_sync` -/

open TcpLayerAcceptable (lifted) in
/-- **`snd_sync` of the processed SYN-RECEIVED row** against the record's new
last log (the arrival and its reaction): the log's send state sets the
acknowledged-SYN latch and takes SND.WND, SND.WL1 and SND.WL2 from the
segment (RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE), as the row does
(`synRecv_go_ack_send`). The receive premises are `open_tail_shape`'s;
`hshift` is the send shift the log has settled. -/
theorem synRecv_go_snd_sync {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (unaIss : c.send.una = c.send.iss)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨-, hsend, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨ack, pos, hlift, hpos, hadv, hin2, hin1, h2iss, h2una, h2max, h2mw, h2w, h2wl1, h2wl2, -, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have wf0 := wf
  have hConnected := wf0.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, maxWin, _, _, _, _,
    nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hU : 4294967296 ≤ c.send.una.val := by omega
  have hU2 : c.send.una.val < 2 ^ 62 := by omega
  have haw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hackv : ack.val = lifted c.send.una.val sg.ack.val := by
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hlift] at hack''
    obtain rfl := TcpLayerArrive.ok_inj hack''
    exact hackv
  have hR2 : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos', hpos', hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hR2)
  rw [hpos] at hpos'
  obtain rfl := TcpLayerArrive.ok_inj hpos'
  have hseq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hpos32 : UInt32.ofNat pos.val = x.seg.header.seq := by
    rw [hxseg, hseg.seq, hposv]
    apply UInt32.toNat.inj
    simp only [UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h2, TcpLayerTopDataProcPos.lifted_mod_eq _ _ hlo hseq, Nat.mod_eq_of_lt hseq]
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := congrArg UScalar.val unaIss
    omega
  rw [hackv] at hin1 hin2 hadv
  exact TcpLayerTopCloseArriveClosingGoMatch.snd_sync_syn_acked (aw := sg.ack.val)
    (window := TcpEffect.offeredWindow c.agreed.send_shift sg) hm hft hes hiss_max unaIss hU (unaNxt.trans nxtMax) (span_of_room span) maxWin
    hact (by rw [hxseg]; exact hack) (by rw [hxseg]; exact hseg.ack)
    haw (by rw [hxseg, hshift, TcpLayerTopCloseArriveClosingGoMatch.peerWindow_offered hseg]) hin1 hin2 hadv (by rw [hsend]; exact h2iss) (by rw [hsend]; exact h2max)
    (by rw [hsend, h2una]; exact hackv) (by rw [hsend]; exact h2mw)
    ⟨by rw [hsend]; exact h2w, by rw [hsend, h2wl1]; exact hpos32,
      by rw [hsend, h2wl2]; exact hackv⟩

#print axioms synRecv_go_snd_sync

/-- **`edge_sync` of the processed SYN-RECEIVED row**: the ACK of our SYN takes SND.WND from its
segment and offers the first edge from SEG.ACK (`TcpLayerEdge.edge_sync_ack`). -/
theorem synRecv_go_edge_sync {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (unaIss : c.send.una = c.send.iss) (peer : (peerSyn inc.proto).isSome = true)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.edge_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨-, hsend, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨ack, pos, hlift, hpos, hadv, hin2, hin1, h2iss, h2una, h2max, h2mw, h2w, h2wl1, h2wl2, -, -, -, -, -, -, -, -, -, -, took⟩ :=
    synRecv_go_ack_send state wf hgo
  have wf0 := wf
  have hConnected := wf0.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, maxWin, shiftLe, _, _, _,
    nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hU : 4294967296 ≤ c.send.una.val := by omega
  have hU2 : c.send.una.val < 2 ^ 62 := by omega
  have haw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hackv : ack.val = TcpLayerAcceptable.lifted c.send.una.val sg.ack.val := by
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hlift] at hack''
    obtain rfl := TcpLayerArrive.ok_inj hack''
    exact hackv
  have hR2 : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos', hpos', hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hR2)
  rw [hpos] at hpos'
  obtain rfl := TcpLayerArrive.ok_inj hpos'
  have hseq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hpos32 : UInt32.ofNat pos.val = x.seg.header.seq := by
    rw [hxseg, hseg.seq, hposv]
    apply UInt32.toNat.inj
    simp only [UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h2, TcpLayerTopDataProcPos.lifted_mod_eq _ _ hlo hseq, Nat.mod_eq_of_lt hseq]
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := congrArg UScalar.val unaIss
    omega
  refine TcpLayerEdge.edge_sync_ack (aw := sg.ack.val) (pos := pos) (ack := ack) hm hft
    (by rw [hst]; nofun) hes hiss_max peer issUna hU (unaNxt.trans nxtMax) (by omega) (span_of_room span)
    maxWin hact (by rw [hxseg]; exact hack) (by rw [hxseg]; exact hseg.ack) haw hackv hin1 hin2
    (by rw [hxseg, hshift]; exact TcpLayerTopCloseArriveClosingGoMatch.peerWindow_offered hseg _)
    (TcpLayerEdge.offeredWindow_le shiftLe) hpos32 (by rw [hsend]; exact h2iss)
    (by rw [hsend, h2una, ite_eq_left hadv]) (fun _ => ?_) (fun past => by omega)
  rw [hsend]
  exact ⟨fun _ => ⟨h2w, h2wl1, h2wl2, took⟩, fun quiet => absurd ⟨unaIss, hadv⟩ quiet⟩

#print axioms synRecv_go_edge_sync


end TcpLayerTopHandshakeSynRecvGoMatch
