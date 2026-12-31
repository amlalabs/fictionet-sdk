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
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.GoReply
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)
open TcpLayerTopDataGeneralGoSameAckCong
  (ColdKeep quietReaction same_ack_quiet_cong same_ack_round_cold same_ack_cong_sync_quiet)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed DecodedArrival)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_sync_state open_data_open_with_state open_data_ack_go_fields
  open_data_ack_always_go take_general_open_ticked take_general_open_ticked_closed arrivalClock_val
  fin_bit_u8_of_nat flags_fin_of_u8 peer_fin_returns peer_fin_acks_new)
open TcpLayerTopCloseArrivePeerFinGoRow (peerFin_go_row_fields)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArriveFinLog (FinInOrder bare_fin_in_order)
open TcpLayerTopCloseArriveFinTake (finTail_fin)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus
  (RowRecords LiveRecords RecordsInv TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Universal

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- All 7 host fields of `PeerFinGoInputs` follow directly from `peerFin_go_row_fields`
once `c'.recv.next.val < seq.LIMIT.val` (in particular, from `ProcRowOk` + `HasFourTuple c'.state`). -/
theorem peerFin_go_host_fields_of_procRowOk {config : RowPlaces} {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : IsOpenDataState c.state)
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (hok : ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ c' inc')
    (hfour' : HasFourTuple c'.state) :
    c'.generation = c.generation ∧ c'.ends = c.ends ∧
    c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  have hne' := (hok.slot_wf.connected hfour').next_le_edge
  have hedge' := (hok.slot_wf.connected hfour').edge_lt_limit
  exact peerFin_go_row_fields (bufLaw laws) (runsLaw laws) env hst hr hpass hsyn hya hgo hrun
    (by omega)

end Universal

section ConcreteFin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

variable {M Bf Rn Rw Ow : Type}

/-- **Duplicate `<FIN>` on a `CloseWait` row (`c.recv.fin = true`) past the ACK check**:
discharges `c'.state = .CloseWait`, `c'.recv = c.recv`, `c'.reports = c.reports`,
`c'.recv_buffer = c.recv_buffer`, `c'.early = c.early`, `FinTailKeep c2 c'`,
all 7 host fields of `PeerFinGoInputs`, `ReceiveQueueOk` with `q = []`, `CrossingAckCompatible`,
`receiveState_finDone_snoc_received`, `optUrg = none` reports clause, and
`c'.ack_owed = true ∧ c'.owes = true` (accepted or through the zero-window allowance). -/
theorem peerFin_closeWait_dup_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32) :
    let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
    c'.state = .CloseWait ∧ c'.recv = c.recv ∧ c'.reports = c.reports ∧
    c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ FinTailKeep c2 c' ∧
    c'.generation = c.generation ∧ c'.ends = c.ends ∧
    c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
    ReceiveQueueOk inc.agreed inc.proto x ∧
    CrossingAckCompatible inc.agreed inc.proto x ∧
    (∀ rs', receiveState inc.agreed (inc.proto ++ [.received x]) = some rs' →
      rs'.next = rs0.next ∧ rs'.fin = rs0.fin ∧ rs'.finDone = true ∧
      peerFinSeq inc.agreed (inc.proto ++ [.received x]) = peerFinSeq inc.agreed inc.proto) ∧
    ((none : Option Nat) = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
    (c'.ack_owed = true ∧ c'.owes = true) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerHas.has_eq] at h1
    exact (TcpLayerArrive.ok_inj h1).trans hfin'
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := slotWf_of_rowsInv hRows hslot
  have ackStage :=
    open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  have hrep2 := ackStage.reports_kept
  have hcw2 : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
  have hstorage := TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sackLen hgo
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, _, _, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hpass hsyn' hack' hgo
  obtain ⟨hc5shape, hc5rc, -⟩ := pre_text_shape_any (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a hc5b
  have hcw5 : c5.state = .CloseWait := by rw [hc5shape]; exact hcw2
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have hrep5 : c5.reports = c.reports := by rw [hc5shape]; exact hrep2
  have hbuf5 : c5.recv_buffer = c.recv_buffer := by rw [hc5shape]; exact hstorage.1
  have hearly5 : c5.early = c.early := by rw [hc5shape]; exact hstorage.2
  have htext := arrive_text_closeWait_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 sg bytes hcw5 (by rw [hrecv5]; exact hrfin) hfin_u8 (by rw [hrecv5]; exact env.next_lim)
  rw [htext] at hc6
  obtain rfl := TcpLayerArrive.ok_inj hc6
  have hncl6 : ({ c5 with incarnation.ack_owed := true } : conn.Conn Bf Rn).state ≠ .Closed := by
    change c5.state ≠ .Closed; rw [hcw5]; intro h; cases h
  obtain ⟨_, hc'shape, hc'owed, -⟩ := htail hncl6
  have hcw' : c'.state = .CloseWait := by rw [hc'shape]; exact hcw5
  have hrecv' : c'.recv = c.recv := by rw [hc'shape]; exact hrecv5
  have hrep' : c'.reports = c.reports := by rw [hc'shape]; exact hrep5
  have hbuf' : c'.recv_buffer = c.recv_buffer := by rw [hc'shape]; exact hbuf5
  have hearly' : c'.early = c.early := by rw [hc'shape]; exact hearly5
  have htk2 : FinTailKeep c2 c' := by
    have hia5 : c5.incarnation.recv_cold.invalid_ack_at = c2.incarnation.recv_cold.invalid_ack_at := by
      change c5.recv_cold.invalid_ack_at = _; rw [hc5rc]
    -- A FIN occupies sequence space, so its reply is not paced.
    have occupies : decide (L.val = 0) = false := by
      rw [TcpLayerGoReply.segment_length_zero hseg hsyn' hL, hfin, Bool.not_true, Bool.and_false]
    have hstamp : c'.incarnation.recv_cold.invalid_ack_at =
        c2.incarnation.recv_cold.invalid_ack_at := by
      rw [hc'shape, TcpLayerReplyPaced.replyStamp_eq, occupies]
      simpa using hia5
    constructor <;> first | exact hstamp | (rw [hc'shape, hc5shape])
  obtain ⟨hgen, hends, hncl', hnl', hnow', hdef', hadv'⟩ :=
    peerFin_go_row_fields (bufLaw laws) (runsLaw laws) env hopen hr' hpass hsyn' hack' hgo hrun
      (by rw [hrecv']; exact env.next_lim)
  -- The duplicate FIN owes an ACK (`arrive_text_closeWait_fin`), accepted or let through by the
  -- zero-window allowance alike, so the tail raises `owes`.
  have howes : c'.ack_owed = true ∧ c'.owes = true := hc'owed rfl
  obtain ⟨rs1, hrs1, _, hfd1, _⟩ := hmatch0.rcv_sync hft hnss
  rw [env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hfd0 : rs0.finDone = true := hfd1.trans hrfin
  intro x
  refine ⟨hcw', hrecv', hrep', hbuf', hearly', htk2, hgen, hends, hncl', hnl', hnow', hdef',
    hadv', receiveQueueOk_nil _ _ _ rfl,
    peerFin_crossingAckCompatible_of_not_finWait1 hRows hslot hopen
      (by rw [hcw]; intro h; cases h) hmatch0 env offers,
    fun rs' hrs' => ?_, peerFin_reports_clause_of_eq hrep', howes⟩
  obtain ⟨rs2, hrs2, hn2, hf2, hd2⟩ :=
    TcpLayerTopCloseArriveRfc.receiveState_finDone_snoc_received inc.agreed inc.proto x env.rcv hfd0
  rw [hrs2] at hrs'
  obtain rfl := Option.some.inj hrs'
  refine ⟨hn2, hf2, hd2, ?_⟩
  unfold peerFinSeq
  rw [hrs2, env.rcv]
  simp [hd2, hfd0, hf2]

end ConcreteFin

/-- `PeerFinGoStep` strengthened with `RowRecords (runsLaw laws) c inc`. -/
def PeerFinGoPlusStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    LiveRecords deviceMtu (runsLaw laws) c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    arv.segment = TcpLayerTopDataGeneralGoHost.takeSeg hdec →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow c')) →
    ∃ ceHon q samp rest inc' urg,
      ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

/-- `PeerFinGoPlusStep` on a peer `<FIN>` the run leaves untaken (`PeerFinUntakenCase`): proved in
`TcpLayerTopCloseArrivePeerFinUntaken.peerFinUntakenStep_holds` through the `other_go` slices
widened to `FinUntaken`, and passed to `peerFinGoPlusStep_of_inputsResidual`. -/
def PeerFinUntakenStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    LiveRecords deviceMtu (runsLaw laws) c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    arv.segment = TcpLayerTopDataGeneralGoHost.takeSeg hdec →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    ¬ (c.state = .CloseWait ∧ c.recv.fin = true) →
    PeerFinUntakenCase c c' sg arv →
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow c')) →
    ∃ ceHon q samp rest inc' urg,
      ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

/-- `PeerFinGoPlusStep` on a peer `<FIN>` past the kept one (`PeerFinKeptJoinCase`): proved in
`TcpLayerTopCloseArrivePeerFinKeptJoinStep.peerFinKeptJoinStep_holds` through the kept-join
`other_go` steps widened to `KeptFinOk`, and passed to `peerFinGoPlusStep_of_inputsResidual`. -/
def PeerFinKeptJoinStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    LiveRecords deviceMtu (runsLaw laws) c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    arv.segment = TcpLayerTopDataGeneralGoHost.takeSeg hdec →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    ¬ (c.state = .CloseWait ∧ c.recv.fin = true) →
    PeerFinKeptJoinCase laws c c2 sg arv →
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow c')) →
    ∃ ceHon q samp rest inc' urg,
      ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

#print axioms peerFin_go_host_fields_of_procRowOk
#print axioms peerFin_closeWait_dup_step
end TcpLayerTopCloseArrivePeerFinInputs
