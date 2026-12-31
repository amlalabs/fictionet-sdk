import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentUnsentIdleFar
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvHeld
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.UserTimeoutSeat
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- On an unsent `SYN-SENT` row whose first-segment handoff is `.Deferred`, every
non-`<RST>` arrival for that row satisfies `controlOnly` via `earliestRtoPosition`. -/
theorem synSent_unsent_deferred_controlOnly
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (deferred : row.retrans.first_handoff = .Deferred)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rowsPlus, _, _⟩ := H.witness
  have rows := rowsPlus.1
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, _, unaMax⟩ := unsent_synSent_send_eqs rows selected state unsent
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, _, hpos, _⟩ :=
    ((rowsPlus.recovery selected last).handoff_sync four unaMax).1 deferred
  have hEarliest : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
    rw [hpos]; rfl
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net
      decoded.fields.source_port decoded.fields.destination_port slot row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ :=
    TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (ok_inj readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  have pairEq := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := ok_inj read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerHas.has_eq, noReset] at nativeRst
  have noRstSpec : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (ok_inj nativeRst).symm
  obtain ⟨input, readBelow, dataRead, _⟩ :=
    below_transport_eq h proto dg addr network data
  have parsed : parseHeader input.bytes = spec.header := by
    rw [dataRead]
    exact (TcpLayerTopCloseArriveCommon.received_netSwap wire).2.2.2.2.2.1.symm
  let nm := slotRecordId slot row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  rw [readBelow]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [parsed]; exact noRstSpec,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pairEq ▸ local_, pairEq ▸ remote,
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [localPort],
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [remotePort],
    Or.inr (Or.inr (Or.inl hEarliest))⟩)⟩

/-- On an unsent `SYN-SENT` row, an incoming bare `<SYN>` leaving effective send MSS `0`
satisfies `controlOnly` via `synSentSynNeedsReset`. -/
theorem synSent_unsent_zeroMss_controlOnly
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64) :
    MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rowsPlus, _, _⟩ := H.witness
  have rows := rowsPlus.1
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨maxIss, _, _, _⟩ := unsent_synSent_send_eqs rows selected state unsent
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, phaseStart, _, actOpen, _⟩ := unsent_synSent_log_facts matched state maxIss
  have activeCur : row.send_cold.active_ts_offer = .Current :=
    ((rowsPlus.reads selected last).syn_sent state).unsent_ts_offer maxIss
  have tsOfferEq := (unsent_ts_offer_eq_setting matched activeCur).2
  have pathRoom : 12 < row.send_cold.path_mss.val :=
    TcpLayerTopHandshakeSynSentProcess.pathRoomOk_of_plus H selected state
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net
      decoded.fields.source_port decoded.fields.destination_port slot row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ :=
    TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (ok_inj readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  have pairEq := matched.pair_eq four
  obtain ⟨src', dst', net', bytes', _, _, input, addr', netRead', dataRead',
    _, _, inputBytes, inputLocal, _, _, pairNet, below, _, _⟩ :=
    TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [addr] at addr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addr')
  rw [network] at netRead'; obtain rfl := Option.some.inj (ok_inj netRead')
  rw [data] at dataRead'; obtain rfl := ok_inj dataRead'
  obtain ⟨spec, received, header, optionsRep, _, _, _, _, _, _, _, flagSpec, _, _, _,
    sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack seg.flags).symm.trans
      (TcpLayerHas.has_eq seg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst seg.flags).symm.trans
      (TcpLayerHas.has_eq seg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn seg.flags).symm.trans
      (TcpLayerHas.has_eq seg.flags arrive.SYN))
  have ackOff : spec.header.flags.ack = false := wireAck.trans noAck
  have rstOff : spec.header.flags.rst = false := wireRst.trans noReset
  have synOn : spec.header.flags.syn = true := wireSyn.trans synSet
  have initSyn : spec.isInitialSyn = true := by
    simp [Segment.isInitialSyn, synOn, ackOff]
  have noRoom := fun (mmsS : Nat) =>
    (zeroMss_mss_head_and_noSendRoom (mmsS := mmsS) row decoded spec pathRoom
      (by
        rw [matched.receive_mss_ok four]
        apply TcpEffect.deviceMss_gt_12
        rcases H.toRel.clock_inv.device_mtu_range with zero | ⟨low, _⟩
        · exact Or.inl zero
        · right
          -- an IPv6 row runs on a device of IP MTU at least 1280 (`v6_device`, RFC 8200 section 5)
          have dev := matched.v6_device four
          revert dev
          cases row.ends.network with
          | V4 _ _ => intro _; show 53 ≤ deviceMtu.val; omega
          | V6 _ _ =>
            intro dev
            show 73 ≤ deviceMtu.val
            rcases dev with z | big
            · rw [z] at low; simp at low
            · omega)
      optionsRep zero).2
  let nm := slotRecordId slot row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  have tsForNewEq : tsForNewAt cs (toHostLog l) nm = TcpLayerUser.connSynTimestampOffer row := by
    unfold tsForNewAt
    rw [currentRow]
    exact tsOfferEq.symm
  have accepted : (⟨tcpToAddr src, tcpToAddr dst, input, spec⟩ : HostForm.Arriving).Accepted :=
    ⟨TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net), pairNet _ _, by
      rw [inputBytes]; exact received⟩
  have pairArrEq : inc.pair = (⟨tcpToAddr src, tcpToAddr dst, input, spec⟩ : HostForm.Arriving).pair := by
    rw [← pairEq]
    have hpL : (endsToPair row.ends).localSocket.port = spec.header.dstPort := by
      unfold endsToPair; rw [destPort, ← localPort]
    have hpR : (endsToPair row.ends).remoteSocket.port = spec.header.srcPort := by
      unfold endsToPair; rw [sourcePort, ← remotePort]
    cases hp : endsToPair row.ends with | mk ls rs =>
    cases ls; cases rs
    simp only [hp] at local_ remote hpL hpR
    subst local_ remote hpL hpR
    rfl
  rw [below]
  exact HostCalls.controlOnly_of_synSentSynNeedsReset reads
    ⟨spec, nm, inc, inc.log, inputLocal, accepted, initSyn, rstOff, matched.in_names, currentRow,
      matched.not_ended, phaseStart, actOpen, pairArrEq, by rw [tsForNewEq]; exact noRoom _⟩

/-- `seat_syn_iss` at `row.now` on an unsent `SYN-SENT` row preserves `SlotInv`
without requiring `row.owes = true`, using `DueInv.active_open_syn_due` with `una = max`. -/
theorem slotInv_seat_syn_iss_unsent_synSent
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row seated : conn.Conn Bf Rn}
    {start chosenAt : U64}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (h : TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clk ro ao i row)
    (hState : row.state = .SynSent)
    (hMaxIss : row.send.max = row.send.iss)
    (hStartLo : seq.CYCLE.val ≤ start.val) (hStartHi : start.val < seq.LIMIT.val - 1)
    (hDue : row.incarnation.isn = conn.Isn.Due) (hStartCy : start.val < seq.CYCLE.val + seq.CYCLE.val)
    (hRed : row.ecn.reduced_until.val < seq.CYCLE.val)
    (hNoRed : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      lastReductionOffset inc.agreed (entries inc.log) = none)
    (hEq : seated = { row with
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := chosenAt,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold })
    (hFresh : row.reopen.from_tw = false →
      FreshIssSelected key seated ∧ chosenAt.val / 1000 ≤ clk.val) :
    TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clk ro ao i seated := by
  have four : HasFourTuple row.state := by rw [hState]; trivial
  have hOrState : row.state = .SynSent ∨ row.state = .SynReceived := Or.inl hState
  have hUnaIss : row.send.una = row.send.iss := (h.syn_una_iss_sync four).1 hOrState
  have hUnaMax : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
  have hUrg : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val :=
    send_buf_len_le_u64_sub_limit h.slot_wf.send_ring
  have hEqNow : seated = { row with
      now := row.now,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := chosenAt,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold } := hEq
  have hback : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i seated inc →
      TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha (by rw [hEq]) (by rw [hEq])
  have hframe : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i seated) seated inc := by
    intro inc ha
    have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? ha.2.1
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ ha.2.2.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [show slotRecordId i seated = slotRecordId i row by simp [slotRecordId, hEq]]
    exact TcpLayerTopTimersOfferRow.rmi_seat_syn_iss ha.2.2 trace.1
      trace.events_ok hOrState hUnaIss hMaxIss hStartLo hStartHi
      (Nat.le_refl _) hRed (hNoRed inc ha.2.1) hUrg (fun hs => absurd (hState.symm.trans hs) (fun h => conn.State.noConfusion h)) hEqNow
  have finUnsent : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i row inc →
      ∀ at', row.send.fin = .Sent at' → False := by
    intro inc ha
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ ha.2.2.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? ha.2.1)
    exact fin_not_sent_of_unsent_synSent ha.2.2 trace.events_ok hState hMaxIss
  have hNextIss : row.send.next = row.send.iss := by
    have unaNext := (h.slot_wf.connected four).una_le_next
    have nextMax := (h.slot_wf.connected four).next_le_max
    rw [hUnaIss] at unaNext; rw [hMaxIss] at nextMax
    exact UScalar.eq_of_val_eq (by omega)
  have rdOf : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i seated inc →
      RowReadyOrDeferred seated := by
    intro inc ha
    rcases h.active_open_syn_due inc (hback inc ha) hState hNextIss with hrd | ⟨hlt, _⟩
    · unfold RowReadyOrDeferred at hrd ⊢
      rw [hEq]
      exact hrd
    · omega
  have hSack : TcpLayerSackInv.SackBoardInv (runsLaw laws) seated := by
    have hS := h.slot_wf.sack_board
    obtain ⟨hLenLe, hApart, hWithin⟩ := hS
    have hBoardNil : TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len = [] := by
      cases hbd : TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len with
      | nil => rfl
      | cons x xs =>
        exfalso
        have hlt : x.1 < x.2 := by
          rw [hbd] at hApart
          cases xs with
          | nil => exact hApart
          | cons _ _ => exact hApart.1
        have hmem : x ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len := by
          rw [hbd]; exact List.mem_cons_self ..
        have ⟨hlo, hhi⟩ := hWithin x hmem
        change row.send.una.val + 1 ≤ x.1 at hlo
        change x.2 ≤ row.send.max.val at hhi
        omega
    refine ⟨by rw [hEq]; exact hLenLe, by rw [hEq]; exact hApart, ?_⟩
    intro x hx
    rw [hEq] at hx
    change x ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len at hx
    rw [hBoardNil] at hx; cases hx
  have hCold : ColdMaskSound seated := by
    have hc := h.cold_mask_sound
    unfold ColdMaskSound at hc ⊢
    rcases hc with ⟨c1, c2⟩
    refine ⟨?_, ?_⟩
    · intro htx
      rw [hEq]; apply c1
      unfold coldTx at htx ⊢
      rw [hEq] at htx
      dsimp only [conn.Conn.send_cold] at htx
      cases hua : row.incarnation.send_cold.urgent_active
      · simp only [hua, Bool.false_eq_true, ↓reduceIte] at htx; exact htx
      · simp
    · intro hrx
      rw [hEq]; apply c2
      unfold coldRx at hrx ⊢
      rw [hEq] at hrx
      dsimp only [conn.Conn.send_cold] at hrx
      cases hua : row.incarnation.send_cold.urgent_active
      · simp only [hua, Bool.false_eq_true, ↓reduceIte] at hrx; exact hrx
      · simp
  subst hEq
  refine
    { h with
      row_fresh_isn := fun f _ _ => hFresh f
      cold_mask_sound := hCold
      iss_lt := by show start.val < _; omega
      syn_una_iss_sync := fun _ => ⟨fun _ => rfl, fun _ => Or.inl hState⟩
      ts_offset_sync := fun hft => by
        dsimp only [conn.Conn.send_cold]
        cases row.incarnation.send_cold.urgent_active <;> exact h.ts_offset_sync hft
      pre_sync_clean := ?_
      send_max_le_buf := fun _ => by unfold textStart; dsimp only; omega
      slot_wf := ?_
      reopen_saved_sync := fun inc active reopened => by
        have e := hState.symm.trans (h.reopen_saved_sync inc (hback inc active) reopened).1
        cases e
      rto_floor := fun inc active finite => h.rto_floor inc (hback inc active) finite
      persist_floor := fun inc active finite => h.persist_floor inc (hback inc active) finite
      persist_at_una := fun inc ha finite => (h.persist_at_una inc (hback inc ha) finite).imp_left fun rest =>
        ⟨rfl, rest.2.mono le_rfl (Nat.sub_self start.val ▸ Nat.zero_le _) rfl fun at_ sent =>
          (finUnsent inc (hback inc ha) at_ sent).elim⟩
      time_wait_exact := fun _ _ htw => by rw [hState] at htw; cases htw
      user_timeout_valid := fun hne => by
        obtain ⟨u1, u2, u3⟩ := h.user_timeout_valid hne
        refine ⟨u1, u2, ?_⟩
        exact u3.imp_left ((undelivered_seatedAt hUnaIss hMaxIss start).trans ·)
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      owed_conn_replies := fun inc ha _ => Or.inl (rdOf inc ha)
      active_open_syn_due := fun inc ha _ _ => Or.inl (rdOf inc ha)
      ack_deadline_armed := fun inc idx rx active received needed unanswered => by
        have hne := (h.ack_deadline_armed inc idx rx (hback inc active) received needed unanswered).2.2.1
        exact absurd hState hne
      unacked_rto_armed := fun inc t0 active hout => by
        have hlt := (h.unacked_rto_armed inc t0 (hback inc active) hout).1
        omega
      unacked_retransmit_armed := fun _ _ hlt => absurd hlt (Nat.lt_irrefl _)
      window_waits := fun inc active => .of_opening active.2.2 (.inr (.inl hState)) (h.window_waits inc (hback inc active)).opening
      fin_queued_progress := fun inc ha _ => Or.inl (rdOf inc ha)
      fin_queued_ready := fun inc ha _ _ _ _ => .inl (rdOf inc ha)
      text_kept := fun inc ha => .of_ready (rdOf inc ha)
      resend_kept := fun inc ha => .of_idle rfl
        ((h.resend_kept inc (hback inc ha)).answered (hUnaIss.trans hMaxIss.symm)) fun _ => by
          dsimp only [conn.Conn.send_cold]
          cases row.incarnation.send_cold.urgent_active <;> exact (h.resend_kept inc (hback inc ha)).stamps.come four
      unsent_progress := fun inc ha _ _ _ _ => Or.inl (rdOf inc ha)
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  · refine ⟨h.pre_sync_clean.1, h.pre_sync_clean.2.1, fun hss => ?_⟩
    obtain ⟨p1, p2, _, p4, p5⟩ := h.pre_sync_clean.2.2 hss
    exact ⟨p1, p2, Nat.le_succ _, p4, p5⟩
  · have bounds := h.slot_wf.connected
    refine { h.slot_wf with
        sack_board := hSack
        flight := h.slot_wf.flight.of_unsent hMaxIss _ _ _ _
        initial_none := fun _ => by
          have none := h.slot_wf.initial_none (by rw [hMaxIss]; exact Nat.le_succ _)
          dsimp only
          split <;> exact none
        deferred_first := fun _ => rfl
        closed := fun hc => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four hc).elim
        listener := fun hl => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four hl).elim
        connected := ?_ }
    intro ft
    obtain ⟨b1, _, _, _, _, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, _, a28, a29,
      inc, last, matched, generation⟩ := bounds ft
    have hact : TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i row inc :=
      ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩
    have hfinNotSent := finUnsent inc hact
    refine ⟨hStartLo, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      by dsimp only [conn.Conn.send]; omega,
      ⟨room_span_le _ (by dsimp only [conn.Conn.send]; omega),
        sendCeil_seat a6.2 hDue b1 hUnaIss hStartCy rfl rfl rfl rfl rfl hfinNotSent⟩,
      a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21, a22, a23, a24, a25,
      (by
        unfold TcpLayerTopInv.CongestionWf at a26 ⊢
        exact ⟨a26.1, hStartLo, Nat.lt_of_lt_of_le hStartHi (Nat.sub_le _ _)⟩),
      fun at' hfs => (hfinNotSent at' hfs).elim, a28, a29,
      inc, last, hframe inc hact, generation⟩
  · intro finite
    obtain ⟨helig, at_, before, bound⟩ := h.idle_positive_and_eligible finite
    refine ⟨?_, at_, before, bound⟩
    obtain ⟨hon, hka | hut⟩ := helig
    · exact ⟨hon, Or.inl ⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.1, rfl⟩⟩
    · refine ⟨hon, Or.inr ⟨hut.1, hut.2.1, hut.2.2.1, ?_, ?_⟩⟩
      · rintro ⟨_, _, hne⟩; exact hne rfl
      · exact hut.2.2.2.2.imp_left ((undelivered_seatedAt hUnaIss hMaxIss start).trans ·)
  · obtain ⟨i1, i2, i3, i4, i5⟩ := h.idle_deadlines_exact
    refine ⟨i1, i2, i3, fun hon => ?_,
      KaOwedDue.frame_send i5 rfl (fun _ => by rw [hMaxIss, hUnaIss]) rfl rfl rfl rfl (le_refl _)
        (ready := fun _ ⟨eligible, _⟩ => by
              change TcpEffect.KeepAliveEligible row.state at eligible
              rw [hState] at eligible
              rcases eligible with is | is | is <;> cases is)⟩
    obtain ⟨ika, iut⟩ := i4 hon
    refine ⟨?_, ?_⟩
    · rw [ika]; unfold keepAliveDeadline; simp [hState]
    · exact iut.trans (userTimeoutDeadline_seatedAt hUnaIss hNextIss hMaxIss start).symm

/-- Bundle of preserved fields and host invariants produced by virtually seating an
unsent `SYN-SENT` row `row` on `base` at `nativeClock` for a bare `<SYN>` arrival. -/
structure SeatedUnsentBase
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (base baseSeated : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (h : List LayerEv)
    (at_ : Usize) (row rowSeat : conn.Conn Bf Rn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (ce : Bool) (nativeClock : U64) : Prop where
  rel : TcpTopRel mem laws config key cookieKey deviceMtu baseSeated l h
  rows : RowsInv mem laws config key cookieKey deviceMtu baseSeated cs l
  notBefore : NotBeforeInv deviceMtu mem laws baseSeated cs l
  due : DueInv deviceMtu mem laws baseSeated cs l
  slot : SlotSome mem baseSeated at_ rowSeat
  clock_eq : baseSeated.clock = base.clock
  owed_eq : baseSeated.owed = base.owed
  owed_start_eq : baseSeated.owed_start = base.owed_start
  owed_len_eq : baseSeated.owed_len = base.owed_len
  key_eq : baseSeated.key = base.key
  host_generation : baseSeated.generation = base.generation := by first | rfl | assumption
  turn_eq : baseSeated.turn = base.turn
  reports_owed_eq : baseSeated.reports_owed = base.reports_owed
  advice_owed_eq : baseSeated.advice_owed = base.advice_owed
  deferred_mask_eq : baseSeated.deferred_mask = base.deferred_mask
  deferred_at_eq : baseSeated.deferred_at = base.deferred_at
  count_eq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count baseSeated.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows
  other_eq : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row baseSeated.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j
  state_eq : rowSeat.state = .SynSent
  max_iss : rowSeat.send.max = rowSeat.send.iss
  now_eq : rowSeat.now = row.now
  gen_eq : rowSeat.generation = row.generation
  ends_eq : rowSeat.ends = row.ends
  timers_eq : rowSeat.timers = row.timers
  recv_eq : rowSeat.recv = row.recv
  recv_cold_eq : rowSeat.recv_cold = row.recv_cold
  agreed_eq : rowSeat.agreed = row.agreed
  ecn_eq : rowSeat.ecn = row.ecn
  retrans_eq : rowSeat.retrans = row.retrans
  opened_eq : rowSeat.opened = row.opened
  settings_eq : rowSeat.settings = row.settings
  tos_eq : rowSeat.tos = row.tos
  hop_eq : rowSeat.hop_limit = row.hop_limit
  reports_eq : rowSeat.reports = row.reports
  ts_bytes_eq : rowSeat.send_cold.ts_bytes = row.send_cold.ts_bytes
  ts_bytes_at_eq : rowSeat.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at
  path_mss_eq : rowSeat.send_cold.path_mss = row.send_cold.path_mss
  active_ts_offer_eq : rowSeat.send_cold.active_ts_offer = row.send_cold.active_ts_offer
  rxRcvNxt_eq : TcpLayerTopDataGeneralRx.rxRcvNxt rowSeat = TcpLayerTopDataGeneralRx.rxRcvNxt row
  rxRcvWnd_eq : TcpLayerTopDataGeneralRx.rxRcvWnd rowSeat = TcpLayerTopDataGeneralRx.rxRcvWnd row
  rxRcvNxt_clk_eq : TcpLayerTopDataGeneralRx.rxRcvNxt { rowSeat with now := nativeClock } =
    TcpLayerTopDataGeneralRx.rxRcvNxt { row with now := nativeClock }
  rxRcvWnd_clk_eq : TcpLayerTopDataGeneralRx.rxRcvWnd { rowSeat with now := nativeClock } =
    TcpLayerTopDataGeneralRx.rxRcvWnd { row with now := nativeClock }
  send_mss_eq : ∀ b v,
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss b = ok v →
    arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowSeat decoded.options.mss b = ok v
  arrive_row_eq : ∀ (offer : Bool),
    arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock } base.key base.micros
      decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
      ce offer nativeClock =
    TcpEffect.thenWaits (arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := nativeClock }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes rowSeat.agreed.receive_shift)
  records : (row.isn = .Due → row.retrans.first_handoff = .None) →
    RecordsInv deviceMtu laws base cs → RecordsInv deviceMtu laws baseSeated cs
  isn_seated : rowSeat.isn = .Seated
  fresh_iss : row.reopen.from_tw = false →
    (row.isn = .Seated → TcpLayerTopTimersEmitRow.FreshIssSelected base.key row ∧
      row.incarnation.isn_chosen_at.val / 1000 ≤ nativeClock.val) →
    TcpLayerTopTimersEmitRow.FreshIssSelected base.key rowSeat ∧
      rowSeat.incarnation.isn_chosen_at.val / 1000 ≤ nativeClock.val
  host_cookies : baseSeated.cookies = base.cookies := by first | rfl | assumption
  host_cookie_ack_mtu : baseSeated.cookie_ack_mtu = base.cookie_ack_mtu := by first | rfl | assumption
  host_device_mtu : baseSeated.device_mtu = base.device_mtu := by first | rfl | assumption

theorem take_general_synSent_unsent_crossing
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row rowSeat : conn.Conn Bf Rn} {clock v : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : rowSeat.send.una = rowSeat.send.iss)
    (unsent : rowSeat.send.max = rowSeat.send.iss)
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (harrEq : ∀ (offer : Bool), arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } s.key s.micros decoded sg bytes
      net decoded.fields.source_port decoded.fields.destination_port ce offer clock =
      TcpEffect.thenWaits (arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift))
    (roomRow : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock }
      decoded.options.mss sg.stamps.isSome = ok v)
    (roomSeat : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : rowSeat.agreed.receive_shift.val ≤ 14) :
    ∃ (after : conn.Conn Bf Rn) (rows_final : _),
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift = ok (.None, after) ∧
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, arrival0⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { rowSeat with now := clock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes rowSeat.agreed.receive_shift v noAck noRst synSet
      roomSeat positive hshift (by
        intro sent
        change rowSeat.send.iss < rowSeat.send.max at sent
        exact (lt_irrefl _ (unsent ▸ sent)).elim)
  obtain ⟨_, _, _, arrival0⟩ := arrival0
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at arrival0
  obtain ⟨after, arrival⟩ : ∃ after,
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift = ok (.None, after) := ⟨_, arrival0⟩
  have rowWith := harrEq (TcpEffect.rowSynOffer stepped sg)
  rw [arrival, TcpEffect.thenWaits_ok, TcpLayerTopHandshakeSynSentCrossingRow.crossing_waits_not _ _ _ _
    (c := { rowSeat with now := clock }) sameUna noAck noRst synSet roomSeat positive hshift arrival] at rowWith
  obtain ⟨rowsTick, back, _, _, _, hout, rowMut, count, other, _, _⟩ :=
    TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_quiet_front_of_lookup
      (wouldReset := false) mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst
      hnow oldClock hwake htw
      (fun ticked read _ =>
        no_reset_of_process mem ticked i stepped sg read
          hst huna noRst
          (fun ackSet => absurd (noAck.symm.trans ackSet) Bool.false_ne_true))
      (fun ticked read _ => by
        rw [TcpLayerTier1.syn_sent_syn_would_owe_reset_spec mem ticked i stepped sg _ read hst v roomRow]
        simp [positive])
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 rowsTick i stepped back rowMut after
  obtain ⟨tos, hop, transmit⟩ : ∃ tos hop, TcpLayerTopHandshakeSynRecvTake.ResetMarks
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      after tos hop := by
    by_cases closed : after.state = .Closed ∨ after.state = .Listen
    · refine ⟨0#u8, none, fun _ => ⟨rfl, rfl⟩, fun live => ?_⟩
      rcases closed with closed | listen
      · exact False.elim (live.1 closed)
      · exact False.elim (live.2 listen)
    · obtain ⟨tos, selectedTos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        after 0#u64 0#u64 arrive.RST
      exact ⟨tos, after.hop_limit, fun inactive => False.elim (closed inactive),
        fun _ => ⟨selectedTos, rfl⟩⟩
  have took := (hout.2 (by rintro ⟨_, hh⟩; cases hh) .None after tos hop rowWith transmit).1 rfl
  refine ⟨after, back (some after), arrival, took, ecount.trans count,
    by rw [eread, ite_eq_left rfl], ?_⟩
  intro j ne
  rw [eread, ite_eq_right ne]
  exact other j ne

/-- The crossing `<SYN>` keeps the ISS choice: `heard` and `agree` keep it, and the
crossing marker and cold mask are the only other writes. -/
theorem crossing_isn {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (bytes : Slice U8)
    (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after)) :
    after.isn = row.isn := by
  obtain ⟨c1, c2, _, _, _, _, _, _, _, _, _, hheard, hagree, _, result⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift v noAck noRst syn room positive
      shiftBound
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst syn room positive shiftBound run)
  obtain ⟨_, _, _, result⟩ := result
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at result
  rw [run] at result
  have afterShape := (Prod.mk.inj (ok_inj result)).2
  obtain ⟨c2', ha, _, _, _, _, _, _, _, _, _, _, _, h2isn, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM _ mss ws seg.stamps sack shift shiftBound
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  have h1isn := heard_isn bR bM eR eM _ _ _ hheard
  rw [afterShape]
  exact h2isn.trans h1isn

end TcpLayerTopHandshakeSynSentPlusJoin
