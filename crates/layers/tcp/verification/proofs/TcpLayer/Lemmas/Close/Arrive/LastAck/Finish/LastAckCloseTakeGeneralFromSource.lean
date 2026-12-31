import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Fin.LastAckUnacked
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.LastAck.Finish.LastAckCloseStep
import TcpLayer.Lemmas.Close.Arrive.LastAck.Finish.TakeGeneralLastAckClosed
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Arrive.LastAck.Row
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckFinish

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynRecvTake (StampMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)

variable {M Bf Rn Rw Ow : Type}

/-- The native LAST-ACK arrival uses the decoded SACK and CE branch. An
in-range ACK beyond our transmitted FIN supplies the closed-row frame and
the actual `arrive_row_with_mtu` result, after the preceding checks passed. -/
theorem lastAck_arrive_row_closed
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) (config : RowPlaces)
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}
    (row : conn.Conn Bf Rn) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (ends : conn.Ends)
    {a : Agreed} {p : List Event} {rs : ReceiveState} {ack : U64}
    (hwf : SlotWf laws config deviceMtu cs l i row)
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) row a p rs)
    (hla : row.state = .LastAck) (hreset : row.reset = .None)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (_hends : ends_of net sp dp = ok ends)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : TcpEffect.AckInside row ack) (unacked : row.send.una.val < row.send.max.val)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val)) :
    let useWith : Bool :=
      ((match row.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
        (ce && (match row.agreed.ecn with | .On => true | .Off => false))
    let sack := if useWith then decoded.options.sack
      else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len := if useWith then decoded.options.sack_len else 0#u8
    let ce' := if useWith then ce else false
    ∀ reply final,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row sg bytes sack sack_len ce' = ok (reply, final) →
      ∃ ackRow,
        arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row sg sack sack_len = ok (.Drop, ackRow) ∧
        reply = .None ∧ final = { ackRow with owes := ackRow.ack_owed || ackRow.owes } ∧
        arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros decoded sg bytes net sp dp ce
          (TcpEffect.rowSynOffer row sg) row.now deviceMtu =
            ok (.None, final) ∧ LastAckCloseRel laws config deviceMtu i row final row.now := by
  intro useWith sack sack_len ce' reply final run
  have inactive : row.state ≠ .SynReceived := by
    rw [hla]
    exact conn.State.noConfusion
  have hunsent := TcpLayerArrive.syn_ack_unsent_false
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row (.inl inactive)
  obtain ⟨step, ackRow, hack, hstop, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row sg bytes sack sack_len ce' reply final row run hrst hunsent hchecks
    (TcpLayerTopDataGeneralOpenBranch.post_syn_of_no_syn _ _ _ _ row sg hsyn) hack_flag
  obtain ⟨hdrop, -, -, hclose⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
    laws config hwf env hla hreset (now1 := row.now) (le_refl _) hack hlift hin unacked hfin
  have hnotgo : step ≠ .Go := by rw [hdrop]; exact arrive.Step.noConfusion
  obtain ⟨hreply, hframe⟩ := hstop hnotgo
  have hnone : reply = .None := by
    simpa only [hdrop, TcpLayerTopDataGeneralOpenBranch.stepReply] using hreply
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row row.now = ok row := by
    have hng : ¬ (row.now > row.now) := Nat.lt_irrefl _
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake]
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row key (mtu := deviceMtu) (micros := micros) decoded sg bytes net sp dp ce (TcpEffect.rowSynOffer row sg) row.now htick
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla))))))
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row decoded sg bytes ce (TcpEffect.rowSynOffer row sg)
    (TcpLayerTier1.timeWaitDonorDiscards_of_scope_false (TcpEffect.rowSynOffer row sg)
      (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row sg
        (by rw [hla]; exact conn.State.noConfusion)))
    (Or.inl (by rw [show row.incarnation.state = .LastAck from hla]; exact conn.State.noConfusion))
    (by rw [show row.incarnation.state = .LastAck from hla]; exact conn.State.noConfusion)
  change _ = arrive.Conn.arrive_open_general_with _ _ _ _ row sg bytes sack sack_len ce' at hroute
  rw [← hframe] at hclose
  refine ⟨ackRow, ?_, hnone, hframe, ?_, hclose⟩
  · simpa only [hdrop] using hack
  · rw [hrow, hroute, run, hnone, TcpEffect.thenWaits_ok, hclose.waited]

#print axioms lastAck_arrive_row_closed

/-- The actual selected-row writer feeds the close history at the row clock. -/
theorem lastAck_close_take_general
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState}
    {rsE : List (Entry Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (hla : row.state = conn.State.LastAck)
    (hclk_le : s.clock.val ≤ row.now.val)
    (hnow1_clk : row.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (hxt : x.t = row.now.val) (hxb : x.bytes = tcpOcts bytes.val)
    (hxarr : x.arrival = dgArrival dg net segSpec)
    (hact_proc : x.d.action = .process)
    (hnd : Lookup.discardsIngress x.arrival = false)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hdone : rs.finDone = true)
    (hiss1 : (sndState inc.agreed (inc.proto ++ [.received x])).iss = (sndState inc.agreed inc.proto).iss)
    (hend1 : ended (inc.proto ++ [.received x]) = false)
    (hnrst1 : awaitingRstClose (inc.proto ++ [.received x]) = false)
    (hpab1 : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false)
    (hla1 : lastAck inc.agreed (inc.proto ++ [.received x]) = true)
    (hfa1 : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true)
    (htw1 : timeWait inc.agreed (inc.proto ++ [.received x]) = false)
    (hws1 : crossingSyns (inc.proto ++ [.received x]) = false →
      ∀ s1 ∈ ourSyns (inc.proto ++ [.received x]), ∀ s2 ∈ ourSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hrsE : ∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t)
    (htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key (netSwap (TcpSegmentRfc.netOf net)) 0
        tcpEndpointConfig inc.agreed
        (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [], diffserv :=
            dg.traffic_class.val / 4 } :: rsE.take k)
        inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId i row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId i row) inc) (inc.own.any Ev.isRebuilt))
    (hno1 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [], diffserv := dg.traffic_class.val / 4 } :: rsE)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (sy : Syns) (traffic : U8)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (row.now, { s with clock := row.now }))
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (harr : arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
      (TcpEffect.rowSynOffer row sg) row.now deviceMtu =
        ok (arrive.Reply.None, c'))
    {ackRow : conn.Conn Bf Rn} {ack : U64} {ackState : ReceiveState}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {step : arrive.Step}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto ackState)
    (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row sg sack sack_len = ok (step, ackRow))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : TcpEffect.AckInside row ack)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val))
    (hclosed : c' = { ackRow with owes := ackRow.ack_owed || ackRow.owes }) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ rows_final es, TcpEffect.takeGeneral mem s net bytes sy traffic now deviceMtu =
        ok (.Row i, { s with clock := row.now, rows := rows_final, reports_owed := true }) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu
        { s with clock := row.now, rows := rows_final, reports_owed := true } (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro _
  obtain ⟨-, -, -, hclose⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked laws (config.places (slotRecordId i row))
    (hRows.slot_wf i row hact.1) env hla
    (hRows.live_no_reset i row hact.1 (by rw [hla]; exact conn.State.noConfusion))
    (now1 := row.now) (le_refl _) hack hlift hin
    (TcpLayerTopCloseArriveFinAckRfc.lastAck_unacked hR hRows hact.1 hla) hfin
  rw [← hclosed] at hclose
  obtain ⟨rows_final, htake, hcount, hrow, hother, -, -⟩ :=
    take_general_lastAck_closed mem laws (config.places (slotRecordId i row)) s net bytes sy traffic now hdec hseg hign hfind
      hact.1 hla hclk hwake htw harr hclose
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [hrel.host_queue.advice_owed_sound he i row hact.1]; rfl
    | true => exact Bool.or_true _
  rw [hadvice] at htake
  obtain ⟨es, hrel', hat, htime, -⟩ := lastAck_close_step mem laws config key now b hrel
    hR hRows hNb hDue hact hcs_eq hla hclk_le hnow1_clk hb_eq haddr hnet hbytes
    hrem_a hloc_a hloc_port hrem_port hnet_pair hcount hrow hother
    hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
    hrsE htrk hno1 hclose
  exact ⟨rows_final, es, htake, hrel', hat, htime⟩

#print axioms lastAck_close_take_general

/-- The native general-call output supplies the selected close writeback. -/
theorem lastAck_close_take_general_from_source
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState}
    {rsE : List (Entry Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (hla : row.state = conn.State.LastAck)
    (hclk_le : s.clock.val ≤ row.now.val)
    (hnow1_clk : row.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (hxt : x.t = row.now.val) (hxb : x.bytes = tcpOcts bytes.val)
    (hxarr : x.arrival = dgArrival dg net segSpec)
    (hact_proc : x.d.action = .process)
    (hnd : Lookup.discardsIngress x.arrival = false)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hdone : rs.finDone = true)
    (hiss1 : (sndState inc.agreed (inc.proto ++ [.received x])).iss = (sndState inc.agreed inc.proto).iss)
    (hend1 : ended (inc.proto ++ [.received x]) = false)
    (hnrst1 : awaitingRstClose (inc.proto ++ [.received x]) = false)
    (hpab1 : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false)
    (hla1 : lastAck inc.agreed (inc.proto ++ [.received x]) = true)
    (hfa1 : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true)
    (htw1 : timeWait inc.agreed (inc.proto ++ [.received x]) = false)
    (hws1 : crossingSyns (inc.proto ++ [.received x]) = false →
      ∀ s1 ∈ ourSyns (inc.proto ++ [.received x]), ∀ s2 ∈ ourSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hrsE : ∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t)
    (htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key (netSwap (TcpSegmentRfc.netOf net)) 0
        tcpEndpointConfig inc.agreed
        (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [], diffserv :=
            dg.traffic_class.val / 4 } :: rsE.take k)
        inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId i row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId i row) inc) (inc.own.any Ev.isRebuilt))
    (hno1 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [], diffserv := dg.traffic_class.val / 4 } :: rsE)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (sy : Syns) (traffic : U8)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (row.now, { s with clock := row.now }))
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    {ack : U64} {ackState : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto ackState)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : TcpEffect.AckInside row ack)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val))
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true) :
    let useWith : Bool :=
      ((match row.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
        ((TcpEffect.ceOf traffic) && (match row.agreed.ecn with | .On => true | .Off => false))
    let sack := if useWith then decoded.options.sack
      else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len := if useWith then decoded.options.sack_len else 0#u8
    let ce' := if useWith then (TcpEffect.ceOf traffic) else false
    ∀ reply,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row sg bytes sack sack_len ce' = ok (reply, c') →
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ rows_final es, TcpEffect.takeGeneral mem s net bytes sy traffic now deviceMtu =
        ok (.Row i, { s with clock := row.now, rows := rows_final, reports_owed := true }) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu
        { s with clock := row.now, rows := rows_final, reports_owed := true } (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro useWith sack sack_len ce' reply run r
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hreset := hRows.live_no_reset i row hact.1
    (by rw [hla]; exact conn.State.noConfusion)
  obtain ⟨ackRow, hack, -, hframe, harr, -⟩ := lastAck_arrive_row_closed laws (config.places (slotRecordId i row))
    row s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (TcpEffect.ceOf traffic) ends (hRows.slot_wf i row hact.1) env hla hreset hwake hends
    hrst hchecks hsyn hack_flag hlift hin
    (TcpLayerTopCloseArriveFinAckRfc.lastAck_unacked hR hRows hact.1 hla) hfin reply c' run
  exact lastAck_close_take_general mem laws config key now b hrel
    hR hRows hNb hDue hact hcs_eq hla hclk_le hnow1_clk hb_eq haddr hnet hbytes
    hrem_a hloc_a hloc_port hrem_port hnet_pair
    hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
    hrsE htrk hno1 sy traffic hdec hseg hign hfind hclk hwake htw harr env hack hlift hin hfin hframe

#print axioms lastAck_close_take_general_from_source

/-- The shared classifier supplies the processing action of a non-RST
LAST-ACK arrival that closed its selected row. -/
theorem lastAck_closed_action {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rb : Usize) (key : Std.Array U8 32#usize) (net : TcpProtoSpec.Network)
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {row final : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE row a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (bts : Bytes) (arv : Arrival)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg arv.segment)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hla : row.state = .LastAck) (hclosed : final.state = .Closed)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hrun : arrive.Conn.arrive_open_general_with bR bM eR eM row sg bytes sack sack_len ce =
      ok (reply, final))
    (hnow : row.now.val < seq.FAR.val) :
    (TcpLayerTopDataGeneralRx.rxVerd row arv.segment ≠ .rejectSendAck ∧
      TcpLayerTopDataGeneralRx.rxVerd row arv.segment ≠ .dropMissingTs) ∧
    (arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true) ∧
    ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p
      (TcpLayerTopDataGeneralRx.openRx row row.now.val bts arv .process ceHon q samp) := by
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with
    rb key net lwB lwE env row.now.val bts arv hseg rfl hrecv hdisc hce hrun hnow
  cases outcome with
  | nonProc act ceHon throttled hnone hact hrecv hrow hece hreply hthrottle _ =>
    have hstate : final.state = row.state := by
      rw [hrow.eq]; rfl
    rw [hclosed, hla] at hstate
    cases hstate
  | reset hnone hrecv hseq hreset =>
    rw [hseg.flags, hrst] at hreset
    cases hreset
  | ackStage hverd hflags haction hstep hretransmit _ => exact ⟨hverd, hflags, haction⟩

#print axioms lastAck_closed_action

end TcpLayerTopCloseArriveLastAckFinish
