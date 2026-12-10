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
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Close.ClosingTickClosesIff
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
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
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
open TcpLayerTopCloseArriveClosingDueClose (ClosingTickCloses ClosingDeferredDue)

namespace TcpLayerTopCloseArriveOpenDueClose

variable {cookieKey : Option TcpCookieKey}

/-! # Phase 3 (close): an open data row whose due tick closes it at the arrival

A segment targets a selected open data row (`ESTABLISHED`, `FIN-WAIT-1`,
`FIN-WAIT-2`, `CLOSE-WAIT`) at slot `i` whose wake timer is due at the arrival.
`Tcp.take_general` ticks the row first (`Tcp.tick_row_for_take`). When that tick
closes the row (`closed = true`: the user timeout or keep-alive expiry in
`alive.Conn.idle_due`, or the R2 abort of `output.Conn.retransmit_timeout`),
`Tcp.take_general` looks the segment up again on the post-tick host, as for a
due `CLOSING` or `LAST-ACK` row (`TcpLayerTopCloseArriveClosingDueClose`):

1. `open_next_listener`: a second match is a listener at another slot.
2. `open_after_closing_tick_lookup`: the second lookup is a listener or the
   closed-port path (`restart`, `receiveReset`, `untaken`).
3. `finish_open_after_closing_tick`: every listener arm and every closed-port
   arm discharges `ArriveObl`, given the tick's records and `controlOnly` for a
   full reset ring.
4. `open_tick_closes`: on a related open data row a closing tick is one of the
   three `ClosingTickCloses` causes (idle close, outstanding R2, deferred R2).
5. `open_due_controlOnly`: a non-reset segment for the row is `controlOnly` on
   the pre-arrival log when `SND.UNA < SND.MAX` or both the user timeout and
   keep-alive are configured.

The statements carry `HasFourTuple` or `IsOpenDataState` where the `CLOSING`
and `LAST-ACK` versions carry the state; the proofs follow
`TcpLayerTopCloseArriveClosingDueClose` step for step. Every statement is
generic in `hasFin`, so the Phase 2 data arrival can use it as well.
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

private theorem open_ne {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .Closed ∧ st ≠ .TimeWait ∧ st ≠ .SynReceived := by
  cases st <;> first | exact ⟨conn.State.noConfusion, conn.State.noConfusion, conn.State.noConfusion⟩ | exact False.elim h

/-- A second `find_for` match after the selected connection row
closes is a listener at a different slot: any matching connection at an
untouched slot would violate `RowsInv.unique_tcb`. -/
theorem open_next_listener
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i j : Usize} {old closed listener : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {source destination : U16}
    (rows : RowsInv mem laws config key cookieKey s cs l) (frame : TickFrame mem s after i)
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
on the pre-arrival log when outstanding data, idle settings, or a released
FIN-WAIT-2 row allow a timeout to close the connection. -/
theorem open_due_controlOnly
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (four : HasFourTuple row.state)
    (guard : (row.send.una.val < row.send.max.val ∨
      ((row.user_timeout_ms ≠ seq.FAR ∨ 2 ≤ row.probes_unanswered.val) ∧ row.keep_alive_ms ≠ seq.FAR)) ∨
      (row.orphaned = true ∧ row.state = .FinWait2))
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
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    [noCookie : NoCookieKey cookieKey] :
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have hiss_le_una := ((rows.slot_wf i row selected).connected four).iss_le_una
  have huna_le_nxt := ((rows.slot_wf i row selected).connected four).una_le_next
  have hnxt_le_max := ((rows.slot_wf i row selected).connected four).next_le_max
  have hflight := ((rows.slot_wf i row selected).connected four).send_room
  obtain ⟨inc, last, matched, _⟩ := ((rows.slot_wf i row selected).connected four).matched
  have records : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    have nonempty : cs (slotRecordId i row) ≠ [] := by
      intro empty
      rw [empty] at last
      cases last
    rw [List.getLast?_eq_some_getLast nonempty] at last
    exact ⟨_, ((List.dropLast_append_getLast nonempty).symm.trans
      (congrArg (fun c => _ ++ [c]) (Option.some.inj last)))⟩
  obtain ⟨pre, split⟩ := records
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net decoded.fields.source_port decoded.fields.destination_port i row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ := dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  let pair := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerHas.has_eq, noReset] at nativeRst
  have rstFalse : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (Result.ok_injective nativeRst).symm
  have wireSwap := TcpLayerTopCloseArriveCommon.received_netSwap wire
  obtain ⟨input, belowEq, dataRead, _⟩ :=
    TcpLayerTopCloseArriveUntaken.below_transport_eq h proto dg addr network data
  have headerEq : parseHeader input.bytes = spec.header := by
    rw [dataRead]
    exact wireSwap.2.2.2.2.2.1.symm
  let nm := slotRecordId i row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  have reason :
      (((phase inc.agreed (proj (entries inc.log)) = .synSent ∨
          phase inc.agreed (proj (entries inc.log)) = .synReceived ∨
          (phase inc.agreed (proj (entries inc.log)) = .start ∧ activeOpen inc.log = true)) ∧
        (parseHeader input.bytes).flags.ack = true) ∨
       timeWait inc.agreed (proj (entries inc.log)) = true ∨
       (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true ∨
       (((userTimeoutNow (entries inc.log)).isSome = true ∨
         2 ≤ keepAlivesUnanswered inc.agreed (proj (entries inc.log))) ∧
        (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true) ∨
       (finWait2 inc.agreed (proj (entries inc.log)) = true ∧
        ∃ t, Entry.user t .release ∈ entries inc.log)) := by
    rcases guard with (hlt | ⟨hut, hka⟩) | ⟨owner, waiting⟩
    · have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four
        hiss_le_una (Nat.le_trans huna_le_nxt hnxt_le_max) (span_of_room hflight)
      change earliestOutstanding inc.agreed (proj (entries inc.log)) =
        if row.send.una.val < row.send.max.val then some (UInt32.ofNat row.send.una.val) else none at heo
      rw [ite_eq_left hlt] at heo
      exact Or.inr (Or.inr (Or.inl (by unfold earliestRtoPosition; rw [heo]; rfl)))
    · have hut_or_ka : (userTimeoutNow (entries inc.log)).isSome = true ∨
          2 ≤ keepAlivesUnanswered inc.agreed (proj (entries inc.log)) := by
        rcases hut with hut | hprobes
        · exact .inl (by rw [matched.settings_sync.2.2.2.1, ite_eq_right hut]; rfl)
        · have hcounts := (matched.alive_sync four).1
          change row.probes_unanswered.val ≤ keepAlivesUnanswered inc.agreed inc.proto at hcounts
          exact .inr (Nat.le_trans hprobes hcounts)
      have hka_true : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true := by
        rw [matched.settings_sync.2.2.2.2.1]
        exact bne_iff_ne.mpr hka
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hut_or_ka, hka_true⟩)))
    · have notTw : row.state ≠ .TimeWait := by rw [waiting]; intro impossible; cases impossible
      obtain ⟨_, t, released, _⟩ := matched.orphan_release four notTw
        (matched.fin_in_closing (Or.inr (Or.inl waiting))) owner
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨(TcpLayerTopDataGeneralGoTakesText.finWait2_record matched waiting).1,
          t, List.mem_of_getElem? released⟩)))
  rw [belowEq]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [headerEq]; exact rstFalse,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pair ▸ local_, pair ▸ remote,
    by rw [headerEq, ← pair, header]; unfold endsToPair; rw [localPort],
    by rw [headerEq, ← pair, header]; unfold endsToPair; rw [remotePort],
    reason⟩)⟩

/-- Second-lookup classification after a closing `tick_row_for_take` on a
selected connection row: either another slot holds a matching
listener, or `find_for` returns `none` and `take_general` continues on the
closed-port path (`restart`, `receiveReset`, or `untaken`). -/
theorem open_after_closing_tick_lookup
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (step : Tcp.step_clock mem s now = ok (effNow s now, stepped s now))
    (tick : Tcp.tick_row_for_take mem (stepped s now) i (effNow s now) = ok (true, after))
    (frame : TickFrame mem (stepped s now) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    [noCookie : NoCookieKey cookieKey] :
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
        (∀ ce, ((seg.flags &&& arrive.RST) != 0#u8) = false ∨
            after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) →
          Tcp.take_general mem s net bytes sy ce now = Tcp.take_general mem after net bytes sy ce clock) ∧
        (∀ ce, ((seg.flags &&& arrive.RST) != 0#u8) = true → ∃ owed',
          (owedLaw laws).view owed' = (owedLaw laws).view after.owed ∧
          Tcp.take_general mem s net bytes sy ce now =
            ok (.Closed, { after with owed := owed' })) ∧
        (∀ ce, after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          Tcp.take_general mem s net bytes sy ce now = ok (.Untaken, after)))) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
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
  · refine Or.inr ⟨noMatch, ?_, ?_, ?_⟩
    · have afterClock : after.clock = clock := frame.clock.trans (stepped_clock s now)
      have stepAfter : Tcp.step_clock mem after clock = ok (clock, after) :=
        TcpLayerStepClock.step_clock_at_clock mem afterClock
      intro ce canContinue
      exact TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
        s steppedHost after net bytes sy ce now clock decoded seg i step stepAfter
        decode segment keepSegment findBefore tick noMatch canContinue
    · intro ce rst
      exact TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec mem laws
        s steppedHost after net bytes sy ce now clock decoded seg i step decode segment
        keepSegment findBefore tick noMatch rst
    · obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
      intro ce full noReset
      exact (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
        mem laws s steppedHost after net bytes sy ce now clock decoded seg i present echo
        step decode segment keepSegment stamps findBefore tick noMatch).1 full noReset

private theorem ite_incarnation_state {Bf Rn : Type} {P : Prop} {inst : Decidable P}
    {a b : conn.Conn Bf Rn} {s : conn.State}
    (ha : a.incarnation.state = s) (hb : b.incarnation.state = s) :
    (@ite _ P inst a b).incarnation.state = s := by
  cases inst with
  | isFalse _ => exact hb
  | isTrue _ => exact ha

private theorem retransmit_timeout_not_r2_state {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (rowI row2 : conn.Conn Bf Rn) (eff : U64)
    (una : rowI.send.una.val ≤ rowI.send.max.val)
    (flight : rowI.send.max.val - rowI.send.una.val ≤ 1073741826)
    (mss : rowI.congestion.mss.val ≤ 65535)
    (cfg : rowI.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config rowI.rtt_config).Valid)
    (bounded : (RttProofs.tcp rowI.rtt).Bounded)
    (floor : 1000 ≤ rowI.rtt.rto.val) (cap : rowI.rtt.rto.val ≤ 60000)
    (notR2 : ¬ R2Hit rowI eff)
    (run : output.Conn.retransmit_timeout bR bM eR eM rowI eff = ok row2) :
    row2.state = rowI.state := by
  dsimp only [R2Hit] at notR2
  obtain ⟨row2', hok2, _, hBackoff⟩ :=
    TcpLayerTopTimersTickRto.retransmit_timeout_spec bR bM eR eM rowI eff
      una flight mss cfg valid bounded floor cap
  obtain rfl := ok_inj (run.symm.trans hok2)
  change row2.incarnation.state = rowI.incarnation.state
  rcases hBackoff notR2 with ⟨_, _, _, _, _, _, _, _, _, waitingShape⟩ | ⟨_, sent⟩
  · rcases waitingShape with ⟨_, afterEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, afterEq⟩ <;>
      rw [afterEq] <;> exact ite_incarnation_state rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterEq, _⟩ := sent
    rw [afterEq]
    exact ite_incarnation_state rfl rfl

/-- A closing tick on an open data row found an orphan deadline or a close from
the idle or retransmit clocks. -/
theorem open_tick_closes
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (slot : SlotSome mem s i row)
    (openRow : IsOpenDataState row.state)
    (tick : Tcp.tick_row_for_take mem s i eff = ok (closed, after)) :
    closed = true → (TcpEffect.isFinWait2Due row eff = true ∨ ClosingTickCloses row eff) := by
  obtain ⟨_, _, rows, notBefore, dueBefore⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore slot
  have four : HasFourTuple row.state := open_four openRow
  have notClosed : row.state ≠ .Closed := (open_ne openRow).1
  have notTw : row.state ≠ .TimeWait := (open_ne openRow).2.1
  have notSynRecv : row.state ≠ .SynReceived := (open_ne openRow).2.2
  intro isClosed
  by_cases orphanDue : TcpEffect.isFinWait2Due row eff = true
  · exact Or.inl orphanDue
  apply Or.inr
  have notFar : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    intro reached
    by_cases waiting : row.state = .FinWait2
    · cases owner : row.orphaned
      · exact Bool.noConfusion
          ((notBefore.time_wait_only i row slot ⟨notTw, Or.inr owner⟩).2.symm.trans reached.2)
      · exact orphanDue (TcpEffect.isFinWait2Due_iff.mpr ⟨owner, waiting, Or.inr reached⟩)
    · exact Bool.noConfusion
        ((notBefore.time_wait_only i row slot ⟨notTw, Or.inl waiting⟩).2.symm.trans reached.2)
  have notTwDue : ¬ TcpLayerTopTimersTickReturnRun.TwDue row eff := fun tw => notTw tw.1
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have ⟨_, _, _, slotRead⟩ := slot
  rw [slotRead] at read
  obtain rfl := ok_inj read
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  obtain ⟨row', htick, _, _, _, hwk⟩ := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff).trans htick
  have wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val := by
    by_contra notWake
    let row0 : conn.Conn Bf Rn := { row with now := if eff > row.now then eff else row.now }
    have run0 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row0 := by
      unfold TickRun
      rw [ite_eq_right (fun d => d.elim notWake notFar)]
    have spec0 := tick_row_for_take_spec mem s i eff row row0 back readMut run0
    have closedEq := isClosed.symm.trans (Prod.mk.inj (ok_inj (tick.symm.trans spec0))).1
    exact notClosed ((stateClosed_iff row0.state).mp closedEq.symm)
  have run1 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row' := by
    unfold TickRun
    rw [ite_eq_left (Or.inl wake)]
    exact bumped
  have spec1 := tick_row_for_take_spec mem s i eff row row' back readMut run1
  have row'Closed : row'.state = .Closed :=
    (stateClosed_iff row'.state).mp
      ((Prod.mk.inj (ok_inj (tick.symm.trans spec1))).1.symm.trans isClosed)
  refine ⟨wake, ?_⟩
  by_cases idle : ((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row eff) ∨ TcpLayerTopTimersTickRow.KeepAliveAbortDue row eff
  · exact .inl idle
  · right
    have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
      TcpLayerTopTimersTickCalmIdle.IdleNoClose.of_not_due idle
    obtain ⟨closedIdle, rowI, hidl, _, hcf⟩ := hwk ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl wake), notTwDue, orphanDue⟩
    obtain ⟨closedIdle', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { ({ row with now := if row.now.val < eff.val then eff else row.now } : conn.Conn Bf Rn) with
        owes := true } eff p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI))
    have hcf0 : closedIdle = false := by
      cases hc : closedIdle
      · rfl
      · exfalso
        obtain ⟨hreach, _⟩ := hct' hc
        rcases hreach with ⟨hru | hfar, _⟩ | ⟨hka, _⟩
        · exact noIdle.1 ⟨hru.2.1, hru.2.2.1⟩
        · exact noIdle.2.1 hfar
        · exact noIdle.2.2 hka
    obtain ⟨_, hshape⟩ := hcf' hcf0
    obtain ⟨_, _, _, _, _, -, hIeq⟩ := TcpLayerTopTimersTickCloseR2Row.idle_kept_shape hshape
    obtain ⟨row2, hrow2_spec, _, _, _, _, _, _, _, hrow'⟩ := hcf hcf0
    have row2Closed : row2.state = .Closed := by
      have stEq : row'.state = row2.state := by rw [hrow']
      exact stEq.symm.trans row'Closed
    have rowI_notClosed : rowI.state ≠ .Closed := by
      rw [hIeq]
      exact notClosed
    have retransmitI : rowI.incarnation.timers.retransmit.val ≤ eff.val ∧
        rowI.incarnation.timers.retransmit.val < seq.FAR.val := by
      by_contra notRet
      rw [ite_eq_right notRet] at hrow2_spec
      exact rowI_notClosed (hrow2_spec ▸ row2Closed)
    have retransmit : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val := by
      simpa [hIeq] using retransmitI
    rw [ite_eq_left retransmitI] at hrow2_spec
    by_cases hold : (decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true
    · rw [ite_eq_left hold] at hrow2_spec
      have holdParts := Bool.and_eq_true_iff.mp hold
      have maxEqI : rowI.send.max = rowI.send.una := of_decide_eq_true holdParts.1
      have maxEq : row.send.max = row.send.una := by rwa [hIeq] at maxEqI
      have notOut : ¬ row.send.una.val < row.send.max.val := by
        rw [maxEq]
        exact Nat.lt_irrefl _
      have holdRow : row.ecn.timer_hold = true := by
        have hI := holdParts.2
        rwa [hIeq] at hI
      cases hfh : row.retrans.first_handoff with
      | None =>
        have hfhI : rowI.retrans.first_handoff = .None := by rw [hIeq]; exact hfh
        rw [TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI eff hfhI] at hrow2_spec
        obtain ⟨mask, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { rowI with
            incarnation.timers.retransmit := seq.FAR,
            incarnation.ecn := TcpLayerTier1.releasedEcn rowI }
        have sameRow2 := ok_inj (hrow2_spec.symm.trans hmask)
        have stEq : row2.state = rowI.state := by rw [sameRow2]
        exact False.elim (rowI_notClosed (stEq.symm.trans row2Closed))
      | Deferred =>
        have hfhI : rowI.retrans.first_handoff = .Deferred := by rw [hIeq]; exact hfh
        obtain ⟨mask, deadline, hdead, hrel⟩ :=
          TcpLayerTopTimersTickRto.tickEcnRelease_deferred
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            rowI eff hfhI
        rw [hrel] at hrow2_spec
        let ready : conn.Conn Bf Rn := { rowI with
          incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn rowI deadline eff,
          incarnation.timers.retransmit := deadline,
          incarnation.cold_mask := mask }
        have dueDead : deadline.val ≤ eff.val ∧ deadline.val < seq.FAR.val := by
          by_contra notDue
          rw [ite_eq_right notDue] at hrow2_spec
          have sameRow2 : row2 = ready := ok_inj hrow2_spec.symm
          have stEq : row2.state = rowI.state := by rw [sameRow2]
          exact rowI_notClosed (stEq.symm.trans row2Closed)
        rw [ite_eq_left dueDead] at hrow2_spec
        have readyNotClosed : ready.state ≠ .Closed := rowI_notClosed
        have hr2Ready : R2Hit ready eff := by
          by_contra notR2
          have stEq := retransmit_timeout_not_r2_state
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            ready row2 eff
            (by dsimp only [ready]; rw [hIeq]; exact p2)
            (by dsimp only [ready]; rw [hIeq]; exact p3)
            (by dsimp only [ready]; rw [hIeq]; exact p4)
            (by dsimp only [ready]; rw [hIeq]; exact p5)
            (by dsimp only [ready]; rw [hIeq]; exact p6)
            (by dsimp only [ready]; rw [hIeq]; exact p7)
            (by dsimp only [ready]; rw [hIeq]; exact p8)
            (by dsimp only [ready]; rw [hIeq]; exact p9)
            notR2 hrow2_spec
          exact readyNotClosed (stEq.symm.trans row2Closed)
        have hr2 : R2Hit row eff := by
          change R2Hit rowI eff at hr2Ready
          rw [hIeq] at hr2Ready
          exact hr2Ready
        have hdeadRow : deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val := by
          rw [hIeq] at hdead
          exact hdead
        have defDead : DeferredDeadlineDue row eff := by
          unfold DeferredDeadlineDue
          omega
        have release : TcpLayerTopTimersTickEcnShape.TickEcnRelease row eff :=
          { time_wait_not_due := notTwDue, wake_due := wake, user_timeout_not_due := noIdle.1,
            keep_alive_abort_not_due := noIdle.2.2, retransmit_due := retransmit, no_outstanding := notOut, timer_held := holdRow,
            orphan_not_due := orphanDue }
        exact .inr ⟨.inr ⟨⟨release, hfh⟩, defDead⟩, hr2⟩
    · rw [ite_eq_right hold] at hrow2_spec
      have hr2I : R2Hit rowI eff := by
        by_contra notR2
        have stEq := retransmit_timeout_not_r2_state
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI row2 eff (by rw [hIeq]; exact p2) (by rw [hIeq]; exact p3) (by rw [hIeq]; exact p4)
          (by rw [hIeq]; exact p5) (by rw [hIeq]; exact p6) (by rw [hIeq]; exact p7)
          (by rw [hIeq]; exact p8) (by rw [hIeq]; exact p9) notR2 hrow2_spec
        exact rowI_notClosed (stEq.symm.trans row2Closed)
      have hr2 : R2Hit row eff := by rw [hIeq] at hr2I; exact hr2I
      by_cases outstanding : row.send.una.val < row.send.max.val
      · exact .inl ⟨noIdle, retransmit, outstanding, hr2⟩
      · have unaEq : row.send.max = row.send.una :=
          UScalar.eq_of_val_eq (by omega)
        have noHold : row.ecn.timer_hold = false := by
          cases hhold : row.ecn.timer_hold
          · rfl
          · exfalso
            apply hold
            rw [hIeq]
            change (decide (row.send.max = row.send.una) && row.ecn.timer_hold) = true
            simp [unaEq, hhold]
        have unheld : TcpLayerTopTimersTickRtoOk.TickDeferredDue row eff :=
          { time_wait_not_due := notTwDue, wake_due := wake, idle_kept := noIdle, orphan_not_due := orphanDue,
            retransmit_due := retransmit, no_outstanding := outstanding, timer_unheld := noHold }
        exact .inr ⟨.inl unheld, hr2⟩

#print axioms open_next_listener
#print axioms open_due_controlOnly
#print axioms open_after_closing_tick_lookup
#print axioms open_tick_closes
end TcpLayerTopCloseArriveOpenDueClose
