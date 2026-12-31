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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (step_now openEnv_now)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGo

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynRecvTake (StampMarks)

/-! # Phase 3 (close): CLOSING arrivals that pass the ACK check

RFC 9293 §3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment."

`TcpLayerTopCloseArriveClosingHost` runs a CLOSING arrival through the actual
take path with the stored row's clock already at the arrival's clock
(`closing_take_general_timeWait`, `closing_take_general_stay`). The stored
row's clock is only at or below the host clock (`ClockInv.row_now_le`); the
native take first steps it to the arrival's clock (`tick_row_for_take`, no
timer due). This module removes that restriction and gives the host step:

* `take_general_closing_ticked`: the selected-row writer on the row after the
  quiet tick.
* `closing_take_general_timeWait_ticked`, `closing_take_general_stay_ticked`:
  CLOSING -> TIME-WAIT and the CLOSING stay on the ticked row, with the
  TIME-WAIT log facts of the first.
* `below_of_dgArrival`: the below reading of the datagram is the received
  entry's segment.
* `close_quiet` (`closing_quiet`, `lastAck_quiet`): the public arrival on a
  CLOSING or LAST-ACK row with no timer due: the clock tick
  (`tcpTopRel_clock_step_core`), the row's clock moved to the arrival's
  (`rel_row_now_bump`), and the shared classifier on the native run. A
  dropped segment goes through `arrive_nonProcess_step_rel`; a `Go` past the
  ACK check writes the processed row back and keeps `TcpTopRel` through
  `arrive_process_step_rel_of_out`, its row-level half `CloseGoStep`, the
  Phase 2 Go machinery (`GoStep`) for these two states with the received
  entry's arrival and IP facts fixed to the datagram's. An <RST> and an ACK
  check other than `Go` are given arms.
-/

/-! ## The take path on the ticked CLOSING or LAST-ACK row -/

/-- What a CLOSING or LAST-ACK state is not. -/
theorem close_state_ne {st : conn.State} (h : st = .Closing ∨ st = .LastAck) :
    st ≠ .Closed ∧ st ≠ .TimeWait ∧ st ≠ .Established ∧ st ≠ .Listen := by
  rcases h with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- A CLOSING or LAST-ACK state is a closing state. -/
theorem close_state_closing {st : conn.State} (h : st = .Closing ∨ st = .LastAck) :
    IsClosingState st := by
  rcases h with rfl | rfl <;> trivial

/-! ## The below reading of the arrival -/

/-- The below reading of the transport datagram `dg` is the segment of a
received entry whose octets are the datagram's and whose arrival is
`dgArrival dg net segSpec`, on the record's pair, with the datagram's local
address and no IP options. -/
theorem below_of_dgArrival (h : List LayerEv) (proto : U8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {segSpec : TcpProtoSpec.Segment} {x : Rx} {inc : Inc Msg}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hxb : x.bytes = tcpOcts bytes.val) (hxarr : x.arrival = dgArrival dg net segSpec)
    (hrem : toAddr src = inc.pair.remoteSocket.address)
    (hloc : toAddr dst = inc.pair.localSocket.address) :
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
        (x.input { localAddress := toAddr dst, ipOptions := [], diffserv := dg.traffic_class.val / 4 })) := by
  rw [below_transport_exact h proto dg haddr hnet hbytes, ← hrem, ← hloc]
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src :=
    TcpLayerTopHandshakeArriveBase.netOf_source_of_network hnet
  simp only [Rx.input, hxb, hxarr, dgArrival, source]

#print axioms below_of_dgArrival

/-! ## The segment the host form reads -/

/-- The octets are accepted as `takeSeg hdec` (on the swapped network the
row's record reads), whose header is the decoded fields and whose options are
the decoded ones. -/
theorem takeSeg_facts {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val)
        (.accept (TcpLayerTopDataGeneralGoHost.takeSeg hdec)) ∧
      TcpSegmentRfc.Rep decoded.options (TcpLayerTopDataGeneralGoHost.takeSeg hdec).options ∧
      TcpLayerTopDataGeneralRxBridge.SegRel seg (TcpLayerTopDataGeneralGoHost.takeSeg hdec) ∧
      (TcpLayerTopDataGeneralGoHost.takeSeg hdec).header.srcPort =
        UInt16.ofNat decoded.fields.source_port.val ∧
      (TcpLayerTopDataGeneralGoHost.takeSeg hdec).header.dstPort =
        UInt16.ofNat decoded.fields.destination_port.val := by
  obtain ⟨hrecv, hrep⟩ := TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec
  have hrecv' : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val)
      (.accept (TcpLayerTopDataGeneralGoHost.takeSeg hdec)) := hrecv
  obtain ⟨hsr, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hseg hrecv' hrep
  obtain ⟨-, hhdr, -⟩ :=
    Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  refine ⟨received_netSwap hrecv', hrep, hsr, ?_, ?_⟩
  · unfold TcpLayerTopDataGeneralGoHost.takeSeg
    rw [hhdr]
  · unfold TcpLayerTopDataGeneralGoHost.takeSeg
    rw [hhdr]

#print axioms takeSeg_facts

/-- A segment without <SYN> crosses no SYN,ACK. -/
theorem crossingSynAck_false_of_no_syn (p : List Event) (x : Rx)
    (hsyn : x.seg.header.flags.syn = false) : crossingSynAck p x = false := by
  have noSynAck : x.seg.isSynAck = false := by
    unfold Segment.isSynAck; rw [hsyn]; simp
  apply crossingSynAck_false_of_tests
  unfold crossingSynAckTests
  split <;> simp [noSynAck]

#print axioms crossingSynAck_false_of_no_syn

open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopDataGeneralProcEvs (procEv)

/-! ## The Go branch: the host step -/

/-- The row-level half of a CLOSING or LAST-ACK arrival that passed the ACK
check (`arrive_ack_with` answered `Go`): `TcpLayerTopDataGeneralGo.GoStep`
for these two states, with the arrival `arv` and the IP facts `m` of the
received entry given by the caller (the datagram's), and the host `s'` the
take leaves. The segment is not discarded at ingress and the processing
action is the right one for it (`ActionOk`, the shared classifier's
`ackStage`): the native result alone does not tell a `Go` past the window
check from an unacceptable segment's return. The processed row `c'` meets `ProcOut` for the received entry
`openRx c c.now.val bts arv .process ceHon q samp`. This is the Phase 2 Go
machinery (`GoStep`) for CLOSING and LAST-ACK rows. -/
def CloseGoStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l →
    DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    (c.state = .Closing ∨ c.state = .LastAck) →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    (ce = true → arv.ce = true) →
    (arv.ce = true → c.agreed.ecn = .On → ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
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
    -- the SACK arguments the run hands the ACK check (`runSack_arg`)
    ((sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))) →
    ∃ ceHon q samp rest inc' urg,
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
        (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

/-- The sack blocks and CE mark `arrive_open_with` hands the open-row arrival. -/
def runSack {B E : Type} (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (ce : Bool) : Array fictionet_proto_tcp.segment.SackBlock 4#usize :=
  if sackUsed row decoded sg ce then decoded.options.sack
  else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }

/-- The sack length `arrive_open_with` hands the open-row arrival. -/
def runSackLen {B E : Type} (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (ce : Bool) : U8 :=
  if sackUsed row decoded sg ce then decoded.options.sack_len else 0#u8

/-- **The SACK arguments `arrive_open_with` hands an ACK segment** (the dispatch the SACK loss
entry step reads, `same_ack_sack_entry_step`'s `hsackArg`): the decoded blocks and their count, or
no block when SACK is off or the segment carries none. -/
theorem runSack_arg {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ce : Bool)
    (hack : ((sg.flags &&& arrive.ACK) != 0#u8) = true) :
    (runSack row decoded sg ce = decoded.options.sack ∧
        runSackLen row decoded sg ce = decoded.options.sack_len) ∨
      (runSackLen row decoded sg ce = 0#u8 ∧
        (row.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8)) := by
  unfold runSack runSackLen
  by_cases hu : sackUsed row decoded sg ce = true
  · left; simp only [hu, ↓reduceIte, and_self]
  · right
    simp only [hu, Bool.false_eq_true, ↓reduceIte, true_and]
    unfold sackUsed at hu
    cases hs : row.agreed.sack with
    | Off => exact Or.inl rfl
    | On =>
      right
      rw [hs] at hu
      by_cases hl : decoded.options.sack_len > 0#u8
      · simp [hl, hack] at hu
      · have h0 : decoded.options.sack_len.val = 0 := by
          have : ¬ (0 < decoded.options.sack_len.val) := hl
          omega
        exact UScalar.eq_of_val_eq (by rw [h0]; rfl)

#print axioms runSack_arg

variable {M Bf Rn Rw Ow : Type}

/-- The native open-row arrival of a CLOSING or LAST-ACK row ticked to the
arrival clock `now1` returns `reply` and the row `final`. -/
def CloseRun (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ce : Bool) (now1 : U64) (reply : arrive.Reply) (final : conn.Conn Bf Rn) :
    Prop :=
  arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } sg bytes
    (runSack row decoded sg ce) (runSackLen row decoded sg ce)
    (if sackUsed row decoded sg ce then ce else false) = ok (reply, final)

end TcpLayerTopCloseArriveClosingGo
