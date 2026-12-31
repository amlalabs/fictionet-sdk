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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Due.TickCloses
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.RecordOwes
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
open TcpLayerTopCloseArriveClosingDueClose (ProbesUnanswered)

namespace TcpLayerTopCloseArriveOpenDueClose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 3 (close): an open data row whose due tick closes it at the arrival

A segment targets a selected open data row (`ESTABLISHED`, `FIN-WAIT-1`,
`FIN-WAIT-2`, `CLOSE-WAIT`) at slot `i` whose wake timer is due at the arrival.
`TcpEffect.takeGeneral` ticks the row first (`Tcp.tick_row_for_take`). When that tick
closes the row (`closed = true`),
`TcpEffect.takeGeneral` looks the segment up again on the post-tick host, as for a
due `CLOSING` or `LAST-ACK` row (`TcpLayerTopCloseArriveClosingDueClose`):

1. `open_next_listener`: a second match is a listener at another slot.
2. `open_after_closing_tick_lookup`: the second lookup is a listener or the
   closed-port path (`restart`, `receiveReset`, `untaken`).
3. `finish_open_after_closing_tick`: every listener arm and every closed-port
   arm discharges `ArriveObl`, given the tick's records and `controlOnly` for a
   full reset ring.
4. `due_controlOnly`: a non-reset segment for the row is `controlOnly` on the
   pre-arrival log when `SND.UNA < SND.MAX`, both the user timeout and
   keep-alive are configured, the row is a released FIN-WAIT-2 row, or its
   probes of the closed window go unanswered (`TickCloses` gives the cause).

`due_controlOnly` asks only for a connection's state, so the `CLOSING` and
`LAST-ACK` arrival uses it too. Every statement is generic in `hasFin`, so the Phase 2 data arrival can use it as well.
-/

variable {M Bf Rn Rw Ow : Type}

private theorem slot_row_eq
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)


theorem open_four {st : conn.State} (h : IsOpenDataState st) : HasFourTuple st := by
  cases st <;> trivial

/-- A second `find_for` match after the selected connection row
closes is a listener at a different slot: any matching connection at an
untouched slot would violate `RowsInv.unique_tcb`. -/
theorem open_next_listener
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i j : Usize} {old closed listener : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {source destination : U16}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (frame : TickFrame mem s after i)
    (oldSlot : SlotSome mem s i old) (oldFour : HasFourTuple old.state)
    (closedSlot : SlotSome mem after i closed) (closedState : closed.state = .Closed)
    (nextSlot : SlotSome mem after j listener)
    (before : Tcp.find_for mem s net source destination = ok (some i))
    (next : Tcp.find_for mem after net source destination = ok (some j)) :
    j ≠ i ∧ listener.state = .Listen := by
  obtain ⟨count, countRead, inside, oldRead⟩ := oldSlot
  have oldSlot : SlotSome mem s i old := ⟨count, countRead, inside, oldRead⟩
  obtain ⟨afterCount, afterRead, afterInside, closedRead⟩ := closedSlot
  have closedSlot : SlotSome mem after i closed := ⟨afterCount, afterRead, afterInside, closedRead⟩
  obtain ⟨r, read, found, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net source destination
  rw [before] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨first, firstSlot, firstMatch⟩ := found i rfl
  have firstEq := slot_row_eq firstSlot oldSlot
  subst first
  have oldMatch : TcpLayerTopHandshakeSpecs.MatchesPeerConn old net source destination := by
    rcases firstMatch with connection | listen
    · exact connection
    · have state := listen.1.1
      rw [state] at oldFour
      exact False.elim oldFour
  obtain ⟨r, read, found, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after afterCount afterRead
      net source destination
  rw [next] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨second, secondSlot, secondMatch⟩ := found j rfl
  have secondEq := slot_row_eq secondSlot nextSlot
  subst second
  have different : j ≠ i := by
    intro equal
    subst j
    have same := slot_row_eq closedSlot nextSlot
    subst listener
    rcases secondMatch with connection | listen
    · have four := connection.1
      rw [closedState] at four
      exact four
    · have state := listen.1.1
      rw [closedState] at state
      cases state
  refine ⟨different, ?_⟩
  rcases secondMatch with connection | listen
  · have matchedEnds : ∀ row : conn.Conn Bf Rn,
        TcpLayerTopHandshakeSpecs.MatchesPeerConn row net source destination →
        ends_of net source destination = ok row.ends := by
      intro row matched
      obtain ⟨_, localPort, remotePort, sameNetwork⟩ := matched
      apply TcpLayerTopCloseArriveCommon.ends_of_eq_row_ends _ remotePort.symm localPort.symm
      cases rowsNet : row.ends.network <;> cases net <;> simp only [rowsNet, NetMatches] at sameNetwork ⊢
      all_goals exact ⟨sameNetwork.2.symm, sameNetwork.1.symm⟩
    have endsOld := matchedEnds old oldMatch
    have endsNext := matchedEnds listener connection
    rw [endsOld] at endsNext
    exact False.elim (rows.unique_tcb i j old listener (Ne.symm different) oldSlot
      ((frame.slotSome_iff_of_ne different).mp nextSlot) oldMatch.1 connection.1
      (Result.ok_injective endsNext))
  · exact listen.1.1

/-- A non-reset segment targeting a connection row is `controlOnly`
on the pre-arrival log when outstanding data, idle settings, a released
FIN-WAIT-2 row, or unanswered probes of the closed window allow a timeout to
close the connection. -/
theorem due_controlOnly
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (four : HasFourTuple row.state)
    (guard : (row.send.una.val < row.send.max.val ∨
      ((row.user_timeout_ms ≠ seq.FAR ∨ 2 ≤ row.probes_unanswered.val) ∧ row.keep_alive_ms ≠ seq.FAR)) ∨
      (row.orphaned = true ∧ row.state = .FinWait2) ∨
      (ProbesUnanswered row ∧ row.state ≠ .TimeWait ∧ TcpLayerTopRowReads.FinPastIss row))
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (selected : SlotSome mem s i row)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨_, reads, rows, _, _⟩ := rel.witness
  obtain ⟨sourcePort, destinationPort, _⟩ := header_of_decoded decode
  exact mayOweReset_of_mayEnd reads rows addr network data sourcePort destinationPort
    (noReset_of_decoded decode segment noReset) find selected four fun _ _ matched =>
      mayEnd_of_row four ((rows.slot_wf i row selected).connected four) matched guard

/-- Second-lookup classification after a closing `tick_row_for_take` on a
selected connection row: either another slot holds a matching
listener, or `find_for` returns `none` and `takeGeneral` continues on the
no-row path at the device MTU: the take on `after` (`restart`, answered as
`after_tick_no_row_with` says at any cookie key), or a reset dropped
(`receiveReset`). -/
theorem open_after_closing_tick_lookup
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (step : Tcp.step_clock mem s now = ok (effNow s now, stepped s now))
    (tick : Tcp.tick_row_for_take mem (stepped s now) i (effNow s now) = ok (true, after))
    (frame : TickFrame mem (stepped s now) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed) :
    let clock := effNow s now
    let steppedHost := stepped s now
    ∃ proto dg src dst net bytes decoded seg sy,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
      syns_of dg = ok sy ∧ syn_ignored seg.flags sy net = ok false ∧
      Tcp.find_for mem steppedHost net decoded.fields.source_port decoded.fields.destination_port =
        ok (some i) ∧
      ((∃ next nextRow, next ≠ i ∧ SlotSome mem after next nextRow ∧
          nextRow.state = .Listen ∧
          Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
            ok (some next)) ∨
       (Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
          ok none ∧
        (∀ traffic, ((seg.flags &&& arrive.RST) != 0#u8) = false ∨
            after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) →
          TcpEffect.takeGeneral mem s net bytes sy traffic now deviceMtu =
            TcpEffect.takeGeneral mem after net bytes sy traffic clock deviceMtu) ∧
        (∀ traffic, ((seg.flags &&& arrive.RST) != 0#u8) = true → ∃ owed',
          (owedLaw laws).view owed' = (owedLaw laws).view after.owed ∧
          TcpEffect.takeGeneral mem s net bytes sy traffic now deviceMtu =
            ok (.Closed, { after with owed := owed' })))) := by
  dsimp only
  let clock := effNow s now
  let steppedHost := stepped s now
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, _⟩ := target
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨seg, segment, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
  have keepSegment : syn_ignored seg.flags sy net = ok false := by rw [flags]; exact keep
  have rowsSame : steppedHost.rows = s.rows := by
    unfold steppedHost stepped
    split <;> rfl
  have findBefore : Tcp.find_for mem steppedHost net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) := by
    rw [TcpLayerFindFor.find_for_of_rows rowsSame]
    exact find
  refine ⟨proto, dg, src, dst, net, bytes, decoded, seg, sy, input, addresses, network,
    datagram, decode, segment, syns, keepSegment, findBefore, ?_⟩
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after i current true net
    decoded.fields.source_port decoded.fields.destination_port currentSlot with next | ⟨_, noMatch⟩
  · obtain ⟨j, listener, listenerSlot, found⟩ := next
    have steppedSlot : SlotSome mem steppedHost i row := by
      unfold SlotSome
      rwa [rowsSame]
    obtain ⟨cs, reads, rows, notBefore, dueBefore⟩ := rel.witness
    obtain ⟨_, _, _, _, _, _, steppedRows, _, _, _, _⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore dueBefore
    obtain ⟨different, listening⟩ := open_next_listener steppedRows frame steppedSlot four
      currentSlot closed listenerSlot findBefore found
    exact Or.inl ⟨j, listener, different, listenerSlot, listening, found⟩
  · refine Or.inr ⟨noMatch, ?_, ?_⟩
    · have afterClock : after.clock = clock := frame.clock.trans (stepped_clock s now)
      have stepAfter : Tcp.step_clock mem after clock = ok (clock, after) :=
        TcpLayerStepClock.step_clock_at_clock mem afterClock
      intro traffic canContinue
      exact TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
        s steppedHost after net bytes sy traffic now clock deviceMtu decoded seg i step stepAfter
        decode segment keepSegment findBefore tick noMatch canContinue
    · intro traffic rst
      exact TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec mem laws
        s steppedHost after net bytes sy traffic now clock deviceMtu decoded seg i step decode segment
        keepSegment findBefore tick noMatch rst

#print axioms open_next_listener
#print axioms due_controlOnly
#print axioms open_after_closing_tick_lookup
end TcpLayerTopCloseArriveOpenDueClose
