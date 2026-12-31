import TcpLayer.Lemmas.Sack.SendCursorAck
import TcpLayer.Effect.Arrive.AcceptAckTail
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
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Keep
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.SackStep
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.SynRecvGoCongNative
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Host
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Decision
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.EcnAgreed
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Kept
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # The processed SYN-RECEIVED row's records: the run as the ACK stage reads it

`synRecvGo_ctx`: from the premises of
`TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.GoRowRecords`, the facts every
`TcpLayerTopHandshakeSynRecvGoMatch` / `TcpLayerTopHandshakeSynRecvGoRecords` lemma takes about
the row after its clock step `{ row with now := eff }` (as `synRecvGoStep` derives them):
the segment has no SYN or an old one (`TcpLayerOldSyn.PastSyn`), the row is well formed, the receive
premises of `open_tail_shape`, the ACK stage answers `Go`, the verdict, no FIN of the peer taken
or kept, and the ACK covers everything sent (SND.UNA = SND.MAX = ISS + 1 after it).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The ACK stage's view of the processed SYN-RECEIVED row** (see the module comment). -/
theorem synRecvGo_ctx {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns traffic segIn decoded seg
      at_ row eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c'))
    (hverd : rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs)
    (hflags : seg.header.flags.rst = false ∧ seg.header.flags.ack = true)
    (hact : ∀ ceHon q samp,
      ActionOk (netSwap (netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp))
    (hstep : ∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then sg.window.val
        else sg.window.val * 2 ^ row.agreed.send_shift.val) ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      step = .Go)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg seg) :
    TcpLayerOldSyn.PastSyn ({ row with now := eff } : conn.Conn Bf Rn) sg seg ∧
    (∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → y.d.action = .process →
      HandshakeKept inc.agreed inc.proto y ∧
      (TcpLayerOldSyn.ecnEnds sg = false → ecnMayMark inc.proto = true →
        ecnMayMark (inc.proto ++ [.received y]) = true)) ∧
    TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf deviceMtu laws (config.places (slotRecordId at_ row)) (cs (slotRecordId at_ row)).getLast?
      l (slotRecordId at_ row) ({ row with now := eff } : conn.Conn Bf Rn) ∧
    4294967296 ≤ row.recv.next.val ∧
    row.recv.edge.val - row.recv.next.val ≤ 1073741824 ∧
    RunsInv (runsLaw laws) row.early row.recv.next.val
      (min row.recv.edge.val
        (row.recv.next.val + (((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val))) ∧
    row.recv.edge.val - row.recv.next.val ≤
      ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val ∧
    ¬ inBoard (boardOf ((runsLaw laws).view row.early.rows) row.early.len) row.recv.next.val ∧
    TcpLayerTopHandshakeSynRecvGoTail.GoVerdict ({ row with now := eff } : conn.Conn Bf Rn) seg ∧
    row.recv.fin = false ∧
    ¬ TcpLayerArrive.KeptFin ({ row with now := eff } : conn.Conn Bf Rn) ∧
    sg.at.val + sg.text.val ≤ bytes.length ∧
    (∃ c2a : conn.Conn Bf Rn,
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst ({ row with now := eff } : conn.Conn Bf Rn)
        sg sack sack_len = ok (.Go, c2a)) ∧
    c'.send.una.val = row.send.iss.val + 1 ∧ row.send.max.val = row.send.iss.val + 1 := by
  have hRows := hRowsPlus.rows
  obtain ⟨ack, _, _, _, _, _, _, hlift, hadvA, hle, hlowA, _⟩ := id hstep
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hn : row.now.val ≤ eff.val := by
    rw [F.eff_eq]
    exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
  have hm1 := TcpLayerTopTimersTickRfc.rmi_now_bump hm hn
  have hmem : inc ∈ cs (slotRecordId at_ row) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
    (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
  obtain ⟨_, _, _, htrL⟩ := (hR.1 (slotRecordId at_ row) hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hrfin : ({ row with now := eff } : conn.Conn Bf Rn).recv.fin = false :=
    TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws)
      htrL.events_ok hm1 hsr env.phase
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have readsR := hRowsPlus.reads hslot hlastR
  have hnoKept : ¬ TcpLayerArrive.KeptFin ({ row with now := eff } : conn.Conn Bf Rn) :=
    TcpLayerTopRowReads.noKeptFin_of_far ((readsR.syn_recv_fresh hsr).early_far)
  have past : TcpLayerOldSyn.PastSyn ({ row with now := eff } : conn.Conn Bf Rn) sg seg :=
    TcpLayerOldSyn.pastSyn_of_process (config.receive_bytes (slotRecordId at_ row)) key hm1 env hrfin hseg hflags.1
      (hact false [] none)
  have hgv : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict ({ row with now := eff } : conn.Conn Bf Rn)
      seg := by
    cases hv : rxVerd ({ row with now := eff } : conn.Conn Bf Rn) seg with
    | accept => exact Or.inl hv
    | outsideWindow =>
      exact Or.inr ⟨hv, TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk
        (config.receive_bytes (slotRecordId at_ row)) key (Or.inr env.phase) env.time_wait eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival false [] none (hact false [] none) hv hflags.1
        (past.no_syn (rxInWin_of_outside hv)) hflags.2⟩
    | rejectSendAck => exact absurd hv hverd.1
    | dropMissingTs => exact absurd hv hverd.2
  obtain ⟨c2a, hgoA, -, -, -, -, -, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoHost.synRecv_ack_go
      (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot sack sack_len hlift
      hadvA hle hlowA
  have hwfR := hRows.slot_wf at_ row hslot
  have hroomR := (hwfR.connected hft).window_storage
  have hlo : 4294967296 ≤ row.recv.next.val := by
    have hc := env.recv_cycle
    have hi := env.recv_irs_nxt
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    change seq.CYCLE.val ≤ row.recv.irs.val at hc
    change row.recv.irs.val ≤ row.recv.next.val at hi
    omega
  have hnotB := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm1.early_above_next hft)
  have hruns := hwfR.early_runs
  have kk := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo
    env.recv_win hruns hroomR hnotB hseg hflags.1 past hflags.2 (fun _ => env.fin) hgv hrfin hnoKept
    F.text_fit hgoA hgen
  obtain ⟨-, hu1, hmx⟩ := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_una_max kk env.una_iss
    ((TcpLayerTopChallengeWire.rowReads_of_now_bump readsR hn).synrecv_max hsr)
  have noOwn : seg.header.flags.syn = true → ∀ s ∈ ourSyns inc.proto, s.isInitialSyn = false :=
    fun syn s member => Bool.eq_false_iff.mpr
      (List.any_eq_false.mp (env.listener_initial (past syn).passive) s member)
  have known := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase
  have keeps : ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → y.d.action = .process →
      HandshakeKept inc.agreed inc.proto y ∧
      (TcpLayerOldSyn.ecnEnds sg = false → ecnMayMark inc.proto = true →
        ecnMayMark (inc.proto ++ [.received y]) = true) := by
    intro y same taken
    have segment : y.seg = seg := congrArg (·.segment) same
    rw [← segment] at noOwn hseg hflags
    exact ⟨TcpLayerOldSyn.handshakeKept_process htrL.events_ok env.phase noOwn hflags.2 taken
        (TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid htrL.2.2.2.2.1 (by
          intro nil; rw [show inc.proto = [] from nil] at known; cases known)),
      TcpLayerOldSyn.ecnMayMark_process htrL.events_ok env.phase noOwn hseg hflags.2 taken⟩
  exact ⟨past, keeps, timedSlot, hlo, env.recv_win, hruns, hroomR, hnotB, hgv, hrfin, hnoKept,
    F.text_fit, ⟨c2a, hgoA⟩, hu1, hmx⟩

section GoParts

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)
open TcpLayerTopHandshakeSynRecvGoMatch

variable {M B E Rw Ow : Type}

/-- `TcpLayerTopHandshakeSynRecvGoRecords.synRecv_go_path_mss` with or without <FIN>: the
receive tail keeps the send-side cold state either way (`open_tail_frame`). -/
theorem synRecv_go_path_mss_any
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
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
    {seg : Segment} {reply : arrive.Reply} (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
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
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    c'.send_cold.path_mss = c.send_cold.path_mss := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have recvRing := wf0.recv_ring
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
  -- The ACK stage: `accept_ack` on the row `synAckedRow` makes keeps the path MSS.
  have h2pm : c2.send_cold.path_mss = c.send_cold.path_mss := by
    obtain ⟨ack, -, hout, hle, hadv⟩ :=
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
    obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv hin1 hin2 advancing
    have hgo' := hgo
    rw [hacc] at hgo'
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
    obtain ⟨step', next', run', core, -⟩ :=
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
    obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
    have inRangeFacts := core
    have hpm := inRangeFacts.path_mss_kept
    rw [sameNext]
    exact hpm
  -- The receive tail, with or without <FIN>, keeps the send-side cold state
  -- (`open_tail_frame`, as in `synRecv_go_cold_urgent`).
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨h2, cms2⟩, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, -, -, -, -, -, -, frame, -, -, -, -, -,
    hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.past_tail_frame
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun h2 h2recv (fun _ => cms2)
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  obtain ⟨hc5s, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
  have hcold : c'.send_cold = c2.send_cold := by
    rw [hc']
    exact (TcpLayerTopHandshakeSynRecvGoTail.tailKeep_of_tailFrame frame).cold.trans (by rw [hc5s])
  rw [hcold]
  exact h2pm

/-- `TcpLayerTopHandshakeSynRecvGoRecords.synRecv_go_rowPathCong` with or without <FIN>
(`hfin0`: the old row has sent no FIN, `SynRecvEnv.fin`). -/
theorem synRecv_go_rowPathCong_any
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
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
    {seg : Segment} {reply : arrive.Reply} (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hfin0 : seg.header.flags.fin = true → c.send.fin = .None ∨ c.send.fin = .Queued)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hnf : c.congestion.recovery ≠ .Fast) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hui : c.send.una = c.send.iss) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e)
    (old : TcpLayerTopRowPath.RowPathCong deviceMtu c inc) :
    TcpLayerTopRowPath.RowPathCong deviceMtu c' (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hntw : c.state ≠ .TimeWait := by rw [hst]; intro h; cases h
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack hfin0 hverd
    hrfin hnoKept hbytes hgo hrun
  have hpm := synRecv_go_path_mss_any state wf hlo hwnd hruns hroom hnot hseg hrst past hack
    hverd hrfin hnoKept hbytes hgo hrun
  have cg := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native state wf hlo hwnd hruns
    hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hnf hprev hui hmax1
  -- The arrival and its reaction entries log no path-MTU event.
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have q1 : ∀ e ∈ proj es, ∀ t n, e ≠ .pathMtuReduced t n ∧ e ≠ .pathMtuConfirmed t n := by
    intro e he t n
    obtain ⟨t', rfl⟩ := hws e he
    exact ⟨nofun, nofun⟩
  have q2 : ∀ e ∈ [Event.received x], ∀ t n,
      e ≠ .pathMtuReduced t n ∧ e ≠ .pathMtuConfirmed t n := by
    intro e he t n
    rw [List.mem_singleton] at he
    subst he
    exact ⟨nofun, nofun⟩
  exact old.of_same (fun _ _ => ⟨hft, hntw⟩) (by rw [k.ends]) hpm cg.mss (by rw [k.agreed])
    (fun cfg => by
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es,
        TcpLayerTopRowPath.pathLimit_append_quiet _ _ _ q1,
        TcpLayerTopRowPath.pathLimit_append_quiet _ _ _ q2])
    (sm := by rw [k.agreed])
    (ss := fun h => by
      rcases k.state with (e | e | e) | ⟨-, e | e⟩ <;> rw [e] at h <;> cases h)

/-- `RowPathCong` reads the log only through its protocol events. -/
theorem rowPathCong_of_proto {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hp : inc'.proto = inc.proto) (h : TcpLayerTopRowPath.RowPathCong deviceMtu row inc) :
    TcpLayerTopRowPath.RowPathCong deviceMtu row inc' :=
  h.of_same (fun f t => ⟨f, t⟩) rfl rfl rfl rfl (fun _ => by rw [hp])

end GoParts

private theorem accept_ack_full_sack_dups_zero {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hacc : arrive.Conn.accept_ack iR iM eR eM c sg sack sack_len ack = ok (.Go, c2))
    (hsacked : RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hntw : c.state ≠ .TimeWait) (hcms : ColdMaskSound c)
    (hadv : c.send.una.val < ack.val) (hfull : ack = c.send.max) :
    c2.send_cold.sack_dups = 0#u8 := by
  cases (TcpEffect.accept_ack_effect iR iM eR eM c sg sack sack_len ack (.Go, c2)).mp hacc with
  | time_wait _ is_tw => exact False.elim (hntw is_tw)
  | @active offered newSack eceBlock self1 self2 self3 self4 self5 self6 self7 _ _ _
      sack_step ece_step ack_step recovery_step window_step zwp_step idle_step after_ok =>
    have hself1 : self1.congestion = c.congestion ∧ self1.send.una = c.send.una ∧
        self1.send.max = c.send.max ∧ self1.cc = c.cc ∧
        (coldRx self1 = true → (self1.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) := by
      cases sack_step with
      | ingest _ _ ingest_ok =>
        obtain ⟨_, _, _, _, _, hrun, -, -, -, sound, -⟩ :=
          TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
            (TcpEffect.acceptAckStart c offered) sack sack_len _ ack hsacked hlim
        rw [hrun] at ingest_ok
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ingest_ok)
        exact ⟨rfl, rfl, rfl, rfl, sound.2⟩
      | skip _ => exact ⟨rfl, rfl, rfl, rfl, hcms.2⟩
    obtain ⟨s1Cong, s1Una, s1Max, s1Cc, s1Rx⟩ := hself1
    have hself2 : self2.send.una = c.send.una ∧ self2.send.max = c.send.max ∧
        (eceBlock = true ∨ (coldRx self2 = true → (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) := by
      cases ece_step with
      | plain _ => exact ⟨s1Una, s1Max, Or.inr s1Rx⟩
      | ece _ _ ece_ok =>
        obtain ⟨_, _, _, send2, -⟩ :=
          TcpLayerTopDataGeneralGoAdvCongCc.handle_ece_cc (iR := iR) (iM := iM) (eR := eR) (eM := eM)
            ece_ok (by show CongestionWf self1.congestion self1.cc.cubic; rw [s1Cong, s1Cc]; exact hwfc)
        exact ⟨(congrArg conn.Sending.una send2).trans s1Una,
          (congrArg conn.Sending.max send2).trans s1Max, Or.inl rfl⟩
    obtain ⟨p2una, p2max, p2cond⟩ := hself2
    obtain ⟨advanced, h3, stepped⟩ : ∃ advanced,
        arrive.Conn.advance_una_inner iR iM eR eM self2 ack sg.stamps eceBlock = ok advanced ∧
          self3 = TcpEffect.startEceHold self1.incarnation.ecn eceBlock advanced := by
      cases ack_step with
      | advance _ _ adv_ok => exact ⟨_, adv_ok, rfl⟩
      | duplicate at_una =>
        have : ack.val = c.send.una.val := (congrArg UScalar.val at_una).trans (congrArg UScalar.val p2una)
        omega
      | keep not_adv =>
        rcases not_adv with hle0 | hgt0
        · change ack.val ≤ self2.send.una.val at hle0; rw [p2una] at hle0; omega
        · change self2.send.max.val < ack.val at hgt0; rw [p2max, ← hfull] at hgt0; omega
    have hsd3 : self3.send_cold.sack_dups = 0#u8 := by
      rw [stepped]
      change advanced.send_cold.sack_dups = 0#u8
      exact TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_sack_dups_zero h3 p2cond
    have huna3 : self3.send.una = ack := by
      rw [stepped]; exact (TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3).2.2
    have hmax3 : self3.send.max = c.send.max := by
      rw [stepped]
      exact (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _
        h3).2.2.2.2.2.2.trans p2max
    have hsd4 : self4.send_cold.sack_dups = 0#u8 := by
      cases recovery_step with
      | keep _ => exact hsd3
      | enter _ _ _ _ enter_ok =>
        match TcpEffect.enter_sack_recovery_to_run iR iM eR eM enter_ok with
        | .inRecovery _ => exact hsd3
        | .noFlight _ _ _ _ => exact hsd3
        | .beforeRecover _ dupStep _ _ =>
          cases dupStep with
          | keep _ => exact hsd3
          | bump_inc _ _ hlt _ _ _ _ | bump_cap _ _ hlt _ _ _ =>
            change self3.send.una.val < self3.send.max.val at hlt
            rw [huna3, hmax3, hfull] at hlt
            exact False.elim (Nat.lt_irrefl _ hlt)
        | .noLostEdge _ _ _ _ hlt _ _ _ | .entered _ _ _ _ hlt _ _ _ _ _ _ _ _ _ _ =>
          change self3.send.una.val < self3.send.max.val at hlt
          rw [huna3, hmax3, hfull] at hlt
          exact False.elim (Nat.lt_irrefl _ hlt)
    have tail := TcpEffect.TailStep.of_steps window_step zwp_step idle_step
    rw [(TcpLayerTopCloseArriveAckSyncSpec.after_ack_congestion_frame iR iM eR eM self7 after_ok).2.2.1,
      show self7.send_cold = self4.send_cold from congrArg (·.send_cold) tail.1]
    exact hsd4

/-- The ACK of our SYN leaves no SACK duplicate counted, and SND.NXT at or past HighRxt. -/
theorem synRecv_go_send_cold {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : RowPlaces}
    {c c2a c' : conn.Conn Bf Rn}
    (hsr : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroomR : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnotB : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hgv : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgoA : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2a))
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hui : c.send.una.val = c.send.iss.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (mark : TcpLayerSackInv.SendMark c) :
    c'.send_cold.sack_dups = 0#u8 ∧ c'.send_cold.rxt.val ≤ c'.send.next.val := by
  have hft : HasFourTuple c.state := by change HasFourTuple c.incarnation.state; rw [hsr]; trivial
  have hConn := wf.connected hft
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ := hConn
  have edgeLt : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit : c.recv.next.val < seq.LIMIT.val := nxtEdge.trans_lt edgeLt
  have unaLimit : c.send.una.val < seq.LIMIT.val := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  obtain ⟨ack, _, hout, hle, hadvStage⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len hsr
      (by rw [seq.LIMIT_val] at unaLimit; exact unaLimit)
      (by rw [seq.LIMIT_val] at recvLimit; exact recvLimit) shift
  have ackInside : TcpEffect.AckInside c ack := by
    by_contra outside
    have := hout outside
    rw [hgoA] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack.val ≤ c.incarnation.send.max.val := ackInside.high
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val :=
    ackInside.window_low
  have hadv0 : c.incarnation.send.una.val < ack.val := by
    by_contra h
    have := hle ackInside (by omega)
    rw [hgoA] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w1, mw1, wl11, cm1, _, _, _, _, hcms1, hgo1⟩ := hadvStage hin1 hin2 hadv0
  have hgoA1 := hgoA
  rw [hgo1] at hgoA1
  let opened := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow c w1 mw1 wl11 ack cm1
  have hfull1 : ack = opened.send.max := by
    apply UScalar.eq_of_val_eq
    change ack.val = c.send.max.val
    change c.send.una.val < ack.val at hadv0
    change ack.val ≤ c.send.max.val at hin2
    omega
  have hopenedState1 := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w1 mw1 wl11 ack cm1
  have hntw1 : opened.state ≠ .TimeWait := by
    rcases hopenedState1 with e | e <;> rw [e] <;> nofun
  have hc2a_dups : c2a.send_cold.sack_dups = 0#u8 :=
    accept_ack_full_sack_dups_zero (runsLaw laws) hgoA1 wf.sack_board unaLimit congestion
      hntw1 hcms1 hadv0 hfull1
  have hflight1 : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange1 : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt hadv0), hin2⟩
  obtain ⟨_, next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange1
      (by rcases hopenedState1 with e | f; exact Or.inl e; exact Or.inr (Or.inl f))
      hcms1 wf.send_ring
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf.flight)
      wf.sack_board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt hflight1
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgoA1.symm.trans run'))
  have h2 : c2a.state = .Established ∨ c2a.state = .FinWait1 ∨ c2a.state = .FinWait2 := by
    have aa := core.fin_transition
    dsimp only at aa
    rw [sameNext]
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false =>
      obtain ⟨-, hs, -⟩ := aa.1 done
      rw [hs]; rcases hopenedState1 with e | f; exact Or.inl e; exact Or.inr (Or.inl f)
    | true =>
      rcases hopenedState1 with established | waiting
      · obtain ⟨-, hs, -⟩ := (aa.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        rw [hs]; exact Or.inl established
      · obtain ⟨-, hs, -⟩ := (aa.2 done).1 waiting
        rw [hs]; exact Or.inr (Or.inr rfl)
  have markA : c2a.send_cold.rxt.val ≤ c2a.send.next.val := by
    have cursor : TcpLayerSackInv.SendCursor (runsLaw laws) opened :=
      { toSendMark := .of_answered (by unfold TcpLayerSackInv.Unanswered; rcases hopenedState1 with e | e <;> rw [e] <;> nofun)
          mark.mark
        free := fun inside => by
          change c.send.next.val < c.send.max.val at inside
          rw [show opened.send.next = opened.send.una from UScalar.eq_of_val_eq (by
            change c.send.next.val = c.send.una.val
            omega)]
          exact TcpLayerSackInv.SackBoardInv.unsacked_at_una (row := opened) wf.sack_board }
    exact (cursor.after_ack wf.sack_board unaNxt hgoA1 (by rw [sameNext]; exact core.sacked_runs)
      (by unfold TcpLayerSackInv.Unanswered; rcases h2 with e | e | e <;> rw [e] <;> nofun)).mark
  have k2recv : c2a.recv = c.recv := by rw [sameNext]; exact core.recv_kept
  have cms2 : ColdMaskSound c2a := by rw [sameNext]; exact core.1
  obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, -, -, -, -, -, -, frame, -, -, -, -, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.past_tail_frame
      (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept hsr wf hgoA)
      (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd wf.recv_ring hruns hroomR nxtEdge
      edgeLt hnotB hseg hrst past hack hgv hrfin hnoKept hbytes hgoA hgen h2 k2recv (fun _ => cms2)
  have keep := TcpLayerTopHandshakeSynRecvGoTail.tailKeep_of_tailFrame frame
  have e_final : c'.send_cold = c6.send_cold ∧ c'.send = c6.send := by
    rw [TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal]
    exact ⟨rfl, rfl⟩
  obtain ⟨hc5s, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2a)
      (by rw [k2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
  rw [e_final.1, e_final.2, keep.cold, keep.send, hc5s]
  exact ⟨hc2a_dups, markA⟩

/-- **`RowSackCong` of the processed SYN-RECEIVED row** against the record's new last log
`inc'` read under the old `Agreed` (`hag`). The ACK covers everything sent (SND.UNA = SND.MAX =
ISS + 1), so the native scoreboard holds no run (`synRecv_go_tail_rows`), and the history is
empty: the arrival's valid blocks end at or below SND.NXT = ISS + 1 and the old ones at
SND.MAX = ISS + 1 (old `sack_right`), all covered by the new SND.UNA (RFC 6675 section 5.1);
the reaction entries leave it as it is (`sackReport_append`). -/
theorem synRecvGo_rowSackCong {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns traffic segIn decoded seg
      at_ row eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c'))
    (hverd : rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs)
    (hflags : seg.header.flags.rst = false ∧ seg.header.flags.ack = true)
    (hact : ∀ ceHon q samp,
      ActionOk (netSwap (netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp))
    (hstep : ∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then sg.window.val
        else sg.window.val * 2 ^ row.agreed.send_shift.val) ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      step = .Go)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    {s' : Tcp M Bf Rn Rw Ow} {t : Nat} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    {rest : List (CallsEv Msg)} {inc' : Inc Msg} {urg : Option Nat}
    (hout : TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ row c' init inc
      (TcpLayerOldSyn.processedRx { row with now := eff } eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival ceHon q samp) segIn.ip rest inc' urg)
    (hag : inc'.agreed = inc.agreed) :
    TcpLayerTopRowSack.RowSackCong (runsLaw laws) c' inc' := by
  obtain ⟨past, -, timedSlot, hlo, hwnd, hruns, hroomR, hnotB, hgv, hrfin, hnoKept, hbytes,
    ⟨c2a, hgoA⟩, hu1, hmx⟩ :=
    synRecvGo_ctx F hRel hR hRowsPlus hslot hsr hcs_nm hm env hgen hverd hflags hact hstep hseg
  obtain ⟨ack, _, _, _, _, _, _, hlift, hadvA, hle, _, _⟩ := id hstep
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have hui : row.send.una.val = row.send.iss.val := congrArg UScalar.val env.una_iss
  have hiss_max : row.send.iss.val < row.send.max.val := by omega
  -- the native scoreboard is empty
  have k := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo
    hwnd hruns hroomR hnotB hseg hflags.1 past hflags.2 (fun _ => env.fin) hgv hrfin hnoKept
    hbytes hgoA hgen
  obtain ⟨-, -, -, -, -, -, hsize, hsack, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_tail_rows
      (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo hwnd hruns hroomR hnotB
      hseg hflags.1 past hflags.2 (fun _ => env.fin) hgv hrfin hnoKept hbytes hgoA hgen
  have heq : c'.send.una = c'.send.max := by
    apply UScalar.eq_of_val_eq
    have h3 := congrArg UScalar.val k.max
    change c'.send.max.val = row.send.max.val at h3
    omega
  have hruns' : RunsInv (runsLaw laws) c'.sacked c'.send.una.val c'.send.una.val := by
    have h' : RunsInv (runsLaw laws) c'.sacked c'.send.una.val c'.send.max.val :=
      TcpLayerSackInv.runsInv_mono hsack (Nat.le_succ _) (Nat.le_refl _)
    rwa [← heq] at h'
  have hc'_cold :=
    synRecv_go_send_cold (c := ({ row with now := eff } : conn.Conn Bf Rn))
      hsr timedSlot hlo hwnd hruns hroomR hnotB hseg hflags.1 past hflags.2 hgv hrfin hnoKept
      hbytes hgoA hgen hui (by change row.send.max.val ≤ row.send.iss.val + 1; omega)
      (((hRowsPlus.sack hslot hlastR).cursor hft).toSendMark.of_same id rfl (Nat.le_refl _) id rfl)
  refine TcpLayerTopRowSack.RowSackCong.of_empty
    (TcpLayerTopRowsInvPlusClose.runs_len_zero_of_eq hruns') (fun _ => ?_)
    (TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (congrArg UScalar.val heq).symm))
    (fun _ => hc'_cold.1)
    (fun _ => .of_answered (by
      unfold TcpLayerSackInv.Unanswered; rcases k.live_state with e | e | e | e | e <;> rw [e] <;> nofun) hc'_cold.2)
  -- the history
  obtain ⟨es, hlog, hes⟩ := hout.burst
  have hackv : ack.val = row.send.iss.val + 1 := by omega
  have hss := hm.snd_sync hft hiss_max
  have hpost := (TcpLayerTopDataGeneralGoRttInputs.advancing_post_una
    (c := row) (x := TcpLayerOldSyn.processedRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val
      segIn.bytes (arrOf srcA dstA segIn seg).arrival ceHon q samp)
    hm hft env.send_cycle env.send_iss_una (env.send_una_nxt.trans env.send_nxt_max)
    env.send_max_lim env.send_span hseg.ack rfl hflags.2 hlift hadvA hle).1
  have acked := hss.2.2.1
  have valid (block : SackBlock) : TcpLayerTopRowSackNative.specValid ack.val row.send.max.val block ≠ true := fun valid => by
    have := TcpLayerTopRowSackNative.specValid_off valid hle (by omega)
    omega
  have before : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc := hRowsPlus.sack hslot hlastR
  -- the scoreboard before the segment is empty too: only the SYN was in flight
  have idle : row.sacked.len.val = 0 := TcpLayerTopRowsInvPlusClose.runs_len_zero_of_eq
    (TcpLayerSackInv.runsInv_mono (lo' := row.send.max.val) timedSlot.sack_board
      (by change row.send.max.val ≤ row.send.una.val + 1; omega) (Nat.le_refl row.send.max.val))
  obtain ⟨order, none, runs⟩ := before.sack_runs hft
  rw [show boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len = [] by simp [boardOf, idle],
    List.perm_nil] at none
  rw [hsize, hag, hlog, List.append_cons,
    TcpLayerTopRowSack.sackReport_append _ _ _ _
      (fun e he t0 h0 => by
        rcases hes e he with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ <;>
          rw [h1] at h0 <;> cases h0)
      (fun e he x0 m0 h0 => by
        rcases hes e he with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ <;>
          rw [h1] at h0 <;> cases h0)]
  refine Prod.ext ((TcpLayerTopRowSackNative.sackedBlocks_snoc_ack inc.agreed (entries inc.log) _ _
    rfl hflags.2 acked hpost).trans (List.append_eq_nil_iff.mpr ⟨List.filter_eq_nil_iff.mpr fun b old past => ?_, ?_⟩))
    ((TcpLayerTopRowSackNative.sackedRuns_snoc_ack _ inc.agreed (entries inc.log) _ _
      rfl hflags.2 acked hpost).trans ?_)
  · have right := before.sack_right hft b old
    have moved := TcpLayerTopRowSackMerge.seqOff_rebase (U := row.send.una.val) (U' := ack.val) b.right
      (by omega) (by omega)
    have := ((TcpLayerTopRowSackMerge.lt32_base_iff ack.val b.right).mp past).1
    omega
  · rw [List.filter_eq_nil_iff.mpr fun b _ => valid b, ite_self]
  · rw [List.filter_eq_nil_iff.mpr fun b _ => valid b, ite_self, runs, none]
    rfl

/-- **`RowPathCong` of the processed SYN-RECEIVED row** against the record's new last log
`inc'` (any `ProcOut` of the arrival: its log is the old one, the arrival and reaction
entries, `ProcOut.burst`). -/
theorem synRecvGo_rowPathCong {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns traffic segIn decoded seg
      at_ row eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c'))
    (hverd : rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs)
    (hflags : seg.header.flags.rst = false ∧ seg.header.flags.ack = true)
    (hact : ∀ ceHon q samp,
      ActionOk (netSwap (netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp))
    (hstep : ∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then sg.window.val
        else sg.window.val * 2 ^ row.agreed.send_shift.val) ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      step = .Go)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    {s' : Tcp M Bf Rn Rw Ow} {t : Nat} {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)}
    {inc' : Inc Msg} {urg : Option Nat}
    (hout : TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ row c' init inc x m
      rest inc' urg) :
    TcpLayerTopRowPath.RowPathCong deviceMtu c' inc' := by
  obtain ⟨past, -, timedSlot, hlo, hwnd, hruns, hroomR, hnotB, hgv, hrfin, hnoKept, hbytes,
    ⟨c2a, hgoA⟩, -, -⟩ :=
    synRecvGo_ctx F hRel hR hRowsPlus hslot hsr hcs_nm hm env hgen hverd hflags hact hstep hseg
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have readsR := hRowsPlus.reads hslot hlastR
  have freshR := readsR.syn_recv_fresh hsr
  obtain ⟨es, hlog, hes⟩ := hout.burst
  have hold := TcpLayerTopDataArriveQuietInputs.rowPathCong_of_now_bump (now' := eff)
    (hRowsPlus.path hslot hlastR)
  have hpc := synRecv_go_rowPathCong_any (c := ({ row with now := eff } : conn.Conn Bf Rn))
    (x := x) (m := m) hsr timedSlot hlo hwnd hruns hroomR hnotB hseg hflags.1 past hflags.2 hgv
    (fun _ => env.fin) hrfin hnoKept hbytes hgoA hgen freshR.not_fast freshR.prev_loss_zero
    env.una_iss (readsR.synrecv_max hsr) hes hold
  refine rowPathCong_of_proto ?_ hpc
  show proj (entries inc'.log) =
    proj (entries (TcpLayerTopDataGeneralGoLog.procInc inc (.received x m :: es)).log)
  rw [hlog, TcpLayerTopDataGeneralGoLog.procInc_entries]

end TcpLayerTopRowsInvPlusArriveSynRecvRowRecords
