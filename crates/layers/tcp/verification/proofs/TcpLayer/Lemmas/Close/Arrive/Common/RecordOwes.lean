import RfcFormTcpReading
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Due.TickCloses
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Timers.Tick.Row.FirstProbe
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.WindowWaitsOfProbing

/-! # A segment for a record that a timer may end

A record in TIME-WAIT, with its retransmission timer running, with its keep-alive about to give up, let go in FIN-WAIT-2,
or with unanswered probes of a closed window may end at any time.
Then a segment for its pair, other than a reset, may be answered with a reset. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingDueClose (ProbesUnanswered)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveCommon

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
  {i : Usize} {row : conn.Conn Bf Rn}

/-- A timer may end the record. -/
def MayEnd (inc : Inc Msg) : Prop :=
  timeWait inc.agreed (proj (entries inc.log)) = true ∨
  (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true ∨
  (((userTimeoutNow (entries inc.log)).isSome = true ∨ 2 ≤ keepAlivesUnanswered inc.agreed (entries inc.log)) ∧
    (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true) ∨
  (finWait2 inc.agreed (proj (entries inc.log)) = true ∧ ∃ t, Entry.user t .release ∈ entries inc.log) ∨
  (windowWaits inc.agreed (entries inc.log) = true ∧ (windowProbes inc.agreed (entries inc.log)).2.2.isSome = true)

/-- A segment without RST for the pair of a record that a timer may end. -/
theorem mayOweReset_of_mayEnd {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {source destination : U16}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (sourcePort : UInt16.ofNat source.val = (parseHeader (tcpOcts bytes.val)).srcPort)
    (destinationPort : UInt16.ofNat destination.val = (parseHeader (tcpOcts bytes.val)).dstPort)
    (noReset : (parseHeader (tcpOcts bytes.val)).flags.rst = false)
    (find : Tcp.find_for mem s net source destination = ok (some i)) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (ends : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc → MayEnd inc) :
    MayOweReset (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨inc, last, matched, _⟩ := ((rows.slot_wf i row slot).connected four).matched
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨localPort, remotePort, directions⟩ := find_for_conn_ends mem s net source destination i row find slot four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨input, below, octets, families⟩ := below_transport_eq h proto dg addresses network data
  obtain ⟨remote, local_, _⟩ := pair_addrs_and_network_of_match families reversed
  have pair := matched.pair_eq four
  have current : current (cs (slotRecordId i row)) (subLog (slotRecordId i row) (toHostLog l)).length =
      some (inc, inc.log) := by
    have total := congrArg List.length (reads.1 _ matched.in_names).2.2.2.2.2.1
    rw [show (subLog (slotRecordId i row) (toHostLog l)).length =
        TcpLayerTopHandshakeHostLog.totalOwn (cs (slotRecordId i row)) by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  rw [below]
  exact ⟨cs, reads, .inr (.inr ⟨by rw [octets]; exact noReset, _, matched.in_names, inc, inc.log, current,
    matched.not_ended, pair ▸ local_, pair ▸ remote,
    by rw [octets, ← pair, ← destinationPort]; unfold endsToPair; rw [localPort],
    by rw [octets, ← pair, ← sourcePort]; unfold endsToPair; rw [remotePort], .inr (ends inc last matched)⟩)⟩

/-- The header of a decoded segment has the decoded ports and flags. -/
theorem header_of_decoded {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)) :
    UInt16.ofNat decoded.fields.source_port.val = (parseHeader (tcpOcts bytes.val)).srcPort ∧
      UInt16.ofNat decoded.fields.destination_port.val = (parseHeader (tcpOcts bytes.val)).dstPort ∧
      Flags.ofNat decoded.fields.flags.val = (parseHeader (tcpOcts bytes.val)).flags := by
  obtain ⟨spec, received, header, _⟩ := TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by cases net <;> exact received
  rw [← wire.2.2.2.2.2.1, header]
  exact ⟨rfl, rfl, rfl⟩

/-- A decoded segment without RST has no RST in its header. -/
theorem noReset_of_decoded {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (parseHeader (tcpOcts bytes.val)).flags.rst = false := by
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨_, read, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
  obtain rfl := Result.ok_injective (segment.symm.trans read)
  have rst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerHas.has_eq, noReset, flags] at rst
  rw [← (header_of_decoded decode).2.2]
  exact (Result.ok_injective rst).symm

/-- Outstanding octets, a keep-alive or a user timeout that may give up, FIN-WAIT-2 after the user let go, and
unanswered probes of a closed window. -/
theorem mayEnd_of_row {nm : Nat} {inc : Inc Msg} {ties : Prop} (four : HasFourTuple row.state)
    (connected : ConnectedRowWfWith laws ties row)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (guard : (row.send.una.val < row.send.max.val ∨
      ((row.user_timeout_ms ≠ seq.FAR ∨ 2 ≤ row.probes_unanswered.val) ∧ row.keep_alive_ms ≠ seq.FAR)) ∨
      (row.orphaned = true ∧ row.state = .FinWait2) ∨
      (ProbesUnanswered row ∧ row.state ≠ .TimeWait ∧ TcpLayerTopRowReads.FinPastIss row)) : MayEnd inc := by
  rcases guard with (outstanding | ⟨gives, alive⟩) | ⟨owner, waiting⟩ | ⟨⟨probing, began⟩, notTw, finPast⟩
  · have earliest := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four connected.iss_le_una
      (connected.una_le_next.trans connected.next_le_max) (span_of_room connected.send_room)
    change earliestOutstanding inc.agreed (proj (entries inc.log)) =
      if row.send.una.val < row.send.max.val then some (UInt32.ofNat row.send.una.val) else none at earliest
    rw [ite_eq_left outstanding] at earliest
    exact .inr (.inl (by unfold earliestRtoPosition; rw [earliest]; rfl))
  · refine .inr (.inr (.inl ⟨gives.imp (fun set => ?_) fun probes => ?_, ?_⟩))
    · rw [matched.settings_sync.2.2.2.1, ite_eq_right set]; rfl
    · exact probes.trans (matched.alive_sync four).1
    · rw [matched.settings_sync.2.2.2.2.1]; exact bne_iff_ne.mpr alive
  · obtain ⟨_, t, released, _⟩ := matched.orphan_release four (by rw [waiting]; nofun)
      (matched.fin_in_closing (.inr (.inl waiting))) owner
    exact .inr (.inr (.inr (.inl ⟨(TcpLayerTopDataGeneralGoTakesText.finWait2_record matched waiting).1, t,
      List.mem_of_getElem? released⟩)))
  · have noFin := TcpEffect.fin_not_sent_of_probing probing (fun at' sent => (finPast four at' sent).2)
      (fun at' sent => (connected.fin_sent at' sent).2) connected.una_le_next
    have waits := TcpLayerTopTimersTickRow.windowWaits_true_of_probing matched four notTw
      ⟨connected.una_le_next, connected.next_le_max⟩ probing noFin
    exact .inr (.inr (.inr (.inr ⟨waits, by
      rw [TcpLayerTopTimersTickRow.first_probe matched four notTw probing waits, ite_eq_right began]; rfl⟩)))

end TcpLayerTopCloseArriveCommon
