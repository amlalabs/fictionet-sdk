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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Close.ClosingTickClosesIff
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRoom
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRst
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.FinishListenerAccept
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ObserveListenerIgnoredSegment
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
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

namespace TcpLayerTopCloseArriveClosingDueClose

variable {cookieKey : Option TcpCookieKey}

/-! # Phase 3 (close): CLOSING and LAST-ACK arrivals whose due tick closes the row

When a segment targets a selected `CLOSING` or `LAST-ACK` row at slot `i` and
`Tcp.tick_row_for_take` closes that row (`closed = true`: idle user-timeout /
keep-alive expiry in `alive.Conn.idle_due`, or R2 abort in
`output.Conn.retransmit_timeout`), `Tcp.take_general` runs a second
`Tcp.find_for` lookup on the post-tick host (`after`), modeled directly on due
`TIME-WAIT` expiration (`TcpLayerTopCloseArriveDue`, `TcpLayerTopCloseArriveTwLeaves`):

1. If the second lookup finds a slot `j`, `closing_next_listener` proves
   `j ≠ i ∧ listener.state = .Listen`, and `finish_closing_after_closing_tick`
   dispatches all five listener arms:
   - ignored segment (`RST`, or neither `ACK` nor `SYN`),
   - full reset ring when the listener would owe a reset (`Arrived.Untaken`),
   - `<ACK>` with reset-ring room (queued `<RST>`),
   - `<SYN>` with usable MSS (accepted `<SYN>`),
   - `<SYN>` with zero send room and reset-ring room (queued `<RST,ACK>`).
2. If the second lookup finds `none`, `finish_closing_after_closing_tick`
   dispatches all three closed-port arms:
   - incoming `<RST>` (silently consumed on the closed port even if the reset
     ring is full),
   - non-`<RST>` with full reset ring (`Arrived.Untaken`),
   - non-`<RST>` with reset-ring room (closed-port `<RST>` continuation).

`closing_tick_closes_iff` proves that on a related `CLOSING` or `LAST-ACK` row,
`Tcp.tick_row_for_take` returns `closed = true` iff `timers.wake` is due and
either (1) `idle_due` closes, (2) outstanding `R2Hit` (`send.una < send.max`)
closes, or (3) `TickDeferredDue ∧ R2Hit` (`send.una = send.max`) closes. On
`LAST-ACK`, `lastAck_una_lt_max` proves `row.send.una.val < row.send.max.val`
unconditionally, ruling out (3) completely so `arrive_lastAck_due_closed` holds
without `TickDeferredReceipt` or any extra `controlOnly` premise.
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


/-- A second `find_for` match after the selected `CLOSING` or `LAST-ACK` row
closes is a listener at a different slot: any matching connection at an
untouched slot would violate `RowsInv.unique_tcb`. -/
theorem closing_next_listener
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i j : Usize} {old closed listener : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {source destination : U16}
    (rows : RowsInv mem laws config key cookieKey s cs l) (frame : TickFrame mem s after i)
    (oldSlot : SlotSome mem s i old) (oldState : old.state = .Closing ∨ old.state = .LastAck)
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
      rcases oldState with h | h <;> rw [h] at state <;> cases state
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

/-- A `CLOSING` or `LAST-ACK` row bypasses header prediction (`take_with_ce`
enters `take_general` after releasing the row borrow). -/
theorem closing_public_take_general
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (target : TargetsRow mem s b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b)
    [noCookie : NoCookieKey cookieKey] :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key cookieKey start l h ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ ce_of net dg = ok ce) ∧
      TargetsRow mem start b i row hasFin ∧
      ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
        (tcpTakes mem).arrive s now b = ok (.Done, after) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  have readCe : ce_of net dg = ok ce :=
    TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit addresses network
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    .inl (by rcases state with h | h <;> rw [h] <;> trivial)
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now decode find slot fin closing
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have started : TcpTopRel mem laws config key none start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv (s0 := start) (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl, rfl⟩ rel
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, inside, readRow⟩ := slot
    exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
  refine ⟨net, bytes, sy, ce, rows, started,
    ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
      keep, found, startSlot, readCe⟩,
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
      decode, syns, keep, found, startSlot, fin⟩, ?_⟩
  intro r after run
  have rerun : Tcp.take_general mem { s with clock := effNow s now, rows := rows } net bytes sy ce
      (effNow s now) = Tcp.take_general mem start net bytes sy ce now := by
    exact (TcpLayerTakeGeneral.take_general_step mem start net bytes sy ce now).symm
  rw [input]
  exact takes_arrive_of_take_with_ce mem s after now proto dg addresses network datagram syns readCe
    (raw.trans (rerun.trans run)) (unicast _ _ _ _ _ input addresses network)

/-- A non-reset segment targeting a `CLOSING` or `LAST-ACK` row whose current
incarnation satisfies `TimerCloseCond ... .r2Timeout` (including a `CLOSING` row
whose deferred first send reached R2) is `controlOnly` on the pre-arrival log,
using the exact `earliestRtoPosition` origin witnessed inside `TimerCloseCond`. -/
theorem closing_due_controlOnly_of_timerCloseCond
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {t : Nat}
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (r2Cond : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersCloseRfc.TimerCloseCond tcpEndpointConfig inc.agreed
          (entries inc.log) t .r2Timeout)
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
  refine closing_due_controlOnly_of_log rel state (fun cs reads _ inc last _ => ?_)
    addr network data decode segment find selected noReset
  obtain ⟨_, ⟨episode⟩, _⟩ := r2Cond cs reads inc last
  exact .inl (by rw [episode.selected_position]; rfl)

/-- `R2RetryMatches` depends on `l` only through `toHostLog l`. -/
theorem r2RetryMatches_of_same_host
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l l' : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (same : toHostLog l' = toHostLog l)
    (retry : TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row now) :
    TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l' i row now := by
  intro inc hm
  exact retry inc
    { hm with
      in_names := by rw [← same]; exact hm.in_names
      listen_sync := fun hlis => by
        obtain ⟨h1, h2, h3⟩ := hm.listen_sync hlis
        exact ⟨h1, h2, by rw [← same]; exact h3⟩
      passive_binding_sync := by rw [← same]; exact hm.passive_binding_sync
      syn_recv_listen_carried := fun h1 h2 => by
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hm.syn_recv_listen_carried h1 h2
        exact ⟨c1, c2, c3, c4, by rw [← same]; exact c5, c6⟩ }

/-- Second-lookup classification after a closing `tick_row_for_take` on a
selected `CLOSING` or `LAST-ACK` row: either another slot holds a matching
listener, or `find_for` returns `none` and `take_general` continues on the
closed-port path (`restart`, `receiveReset`, or `untaken`). -/
theorem closing_after_closing_tick_lookup
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (target : TargetsRow mem s b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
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
    obtain ⟨different, listening⟩ := closing_next_listener steppedRows frame steppedSlot state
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

/-- Complete post-closing-tick `ArriveObl` dispatcher for a `CLOSING` or
`LAST-ACK` arrival whose `tick_row_for_take` closed slot `i`, covering all
second-lookup listener arms and all closed-port arms (`Untaken`, `<RST>` drop,
and queued `<RST>`). -/
theorem finish_closing_after_closing_tick
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool} {rows : Rw}
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (prepare : 0 < s.owed_len.val → Machines.Calls.OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b)
    (startRel : TcpTopRel mem laws config key cookieKey { s with rows := rows } l h)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem { s with rows := rows } i row ∧ ce_of net dg = ok ce)
    (startTarget : TargetsRow mem { s with rows := rows } b i row hasFin)
    (publicRun : ∀ r final, Tcp.take_general mem { s with rows := rows } net bytes sy ce now =
        ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final))
    (step : Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now))
    (tick : Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (true, after))
    (frame : TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val)
    (controlOf : ∀ proto dg src dst decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    keep, _, _, ceRead⟩ := observed
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', keepSeg, findStepped, lookup⟩ :=
      closing_after_closing_tick_lookup now b startRel startTarget state step tick frame currentSlot closed
  have consistent := input.symm.trans transport
  injection consistent with upwardEq
  injection upwardEq with _ _
  subst p
  subst d
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  rw [decode] at decode'
  injection (Result.ok_injective decode') with _
  subst decoded'
  rw [syns] at syns'
  obtain rfl := Result.ok_injective syns'
  have inputEq : b = .Upward (.Transport proto dg) := input
  subst input
  have broadcastFree := unicast _ _ _ _ _ rfl addresses network
  have clockAfter : after.clock = effNow start now := frame.clock.trans (stepped_clock start now)
  have clockBefore : (effNow start now).val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv
  have sameLen : after.owed_len = s.owed_len := by
    rw [frame.owed_len]
    unfold stepped
    split <;> rfl
  have sameOwed : after.owed = s.owed := by
    rw [frame.owed]
    unfold stepped
    split <;> rfl
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]
    exact full
  have atTime' : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).At
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now) events := by
    rw [← clockBefore]
    exact atTime
  have onTime' : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags none)) l events
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now) := by
    rw [← clockBefore]
    exact onTime
  rcases lookup with ⟨index, listener, _, slot, listening, found⟩ |
      ⟨unmatched, restart, receiveReset, untaken⟩
  · -- Second lookup found a matching listener at another slot.
    by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
        (seg.flags &&& arrive.ACK) = 0#u8 ∧
        ((seg.flags &&& arrive.SYN) = 0#u8 ∨ (seg.flags &&& arrive.FIN) ≠ 0#u8))
    · exact TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored now (effNow start now)
        proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped
        tick found slot listening ignore clockAfter clockBefore kept atTime onTime publicRun
    · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := by
        by_contra set
        exact ignore (.inl set)
      have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨
          ((seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8) := by
        by_contra none
        simp only [not_or, not_and, not_not] at none
        by_cases synSet : (seg.flags &&& arrive.SYN) = 0#u8
        · exact ignore (.inr ⟨noRst, none.1, .inl synSet⟩)
        · exact ignore (.inr ⟨noRst, none.1, .inr (none.2 synSet)⟩)
      have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index =
          ok (some listener) := by
        obtain ⟨_, _, _, read⟩ := slot
        exact read
      have wouldReset : Tcp.row_would_owe_reset mem after index seg =
          ok ((seg.flags &&& arrive.ACK) != 0#u8) :=
        TcpLayerRowWouldOweReset.listen_eq mem readRow listening noRst
      have opening := TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index listener seg
        decoded.options.mss readRow listening
      let open_ := (TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
        decoded.options.mss.any (fun m => decide (m.val + 20 ≤
          TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin
      by_cases offered : after.owed_len = Slice.len ((owedLaw laws).view after.owed) ∧
          (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true
      · obtain ⟨ends, readEnds, _, _, _⟩ :=
          TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port
            decoded.fields.destination_port
        obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        obtain ⟨_, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
        rw [readRow] at readAgain
        obtain rfl := Result.ok_injective readAgain
        have take := (TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec mem laws
          start net bytes sy ce now (effNow start now) decoded seg i index (stepped start now) after
          listener back ends present echo step decode segment keepSeg stamps findStepped tick found
          mutate
          (fun tw => conn.State.noConfusion
            ((show listener.state = conn.State.TimeWait from tw).symm.trans listening)) readEnds ((seg.flags &&& arrive.ACK) != 0#u8) open_
          (fun _ => wouldReset) (fun _ => opening)).1 offered
        have control := controlOf proto dg src dst decoded seg inputEq addresses network data decode
          segment (fullBefore offered.1) (by simp [noRst])
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ rel
          (fullBefore offered.1) prepare control (publicRun _ _ take) kept atTime' onTime'
      · have roomOf (owes : (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true) :
            after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := kept.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same
            apply offered
            refine ⟨UScalar.eq_of_val_eq ?_, owes⟩
            rw [Slice.len_val]
            exact same
          omega
        by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
        · exact TcpLayerTopCloseArriveTwListener.finish_listener_reset_ack now (effNow start now) proto dg
            addresses network data syns decode segment keepSeg broadcastFree step findStepped tick found
            slot listening noRst ackSet (roomOf (by simp [bne_iff_ne.mpr ackSet]))
            clockAfter clockBefore kept atTime onTime publicRun
        · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
          have ⟨synSet, noFin⟩ : (seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8 := by
            rcases flagged with ack | syn
            · exact absurd ack ackSet
            · exact syn
          obtain ⟨_, _, _, _, _, _, _, stamps⟩ :=
            TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
          have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
            rw [stamps, Option.isSome_map]
          by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded
          · exact TcpLayerTopCloseArriveTwListener.finish_listener_accept now (effNow start now) proto dg
              addresses network data syns decode segment keepSeg broadcastFree step findStepped tick found
              slot listening noRst noAck synSet noFin usable clockAfter clockBefore kept atTime onTime publicRun
          · have resetBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
              have test := TcpLayerArrive.has_rst seg.flags
              rw [TcpLayerHas.has_eq] at test
              exact (Result.ok_injective test).symm
            have synBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
              have test := TcpLayerArrive.has_syn seg.flags
              rw [TcpLayerHas.has_eq] at test
              exact (Result.ok_injective test).symm
            have finBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
              have test := TcpLayerArrive.has_fin seg.flags
              rw [TcpLayerHas.has_eq] at test
              exact (Result.ok_injective test).symm
            have small : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
                TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) = true := by
              rw [stampsPresent]
              unfold TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable at usable
              by_contra no
              exact usable (Bool.eq_false_iff.mpr no)
            have opens : open_ = true := by
              simp only [open_, resetBit, synBit, finBit, noRst, noFin, small, bne_iff_ne.mpr synSet]
              rfl
            exact TcpLayerTopCloseArriveTwListener.finish_listener_zero_mss offerRead now (effNow start now)
              proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped tick
              found slot listening noRst noAck synSet noFin usable (roomOf (by rw [opens, Bool.or_true]))
              clockAfter clockBefore kept atTime onTime publicRun
  · -- Second lookup found no matching row after the closing tick.
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · have arrived := publicRun .Untaken after (untaken ce full resetFlag)
        have control := controlOf proto dg src dst decoded seg inputEq addresses network data decode
          segment (fullBefore full) resetFlag
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ rel (fullBefore full)
          prepare control arrived kept atTime' onTime'
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := kept.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same
            apply full
            apply UScalar.eq_of_val_eq
            rw [Slice.len_val]
            exact same
          omega
        have resume (r next) (run : Tcp.take_general mem after net bytes sy ce (effNow start now) =
            ok (r, next)) :
            (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
          apply publicRun r next
          rw [restart ce (.inr full)]
          exact run
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_closed now (effNow start now) proto dg
          addresses network data decode syns ceRead keep broadcastFree unmatched roomAfter
          clockAfter clockBefore kept atTime onTime resume
    · obtain ⟨owed, view, raw⟩ := receiveReset ce resetFlag
      have arrived := publicRun .Closed { after with owed := owed } raw
      obtain ⟨src'', dst'', net'', bytes'', _, _, _, addresses'', network'', data'',
        _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
        TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
      rw [addresses] at addresses''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses'')
      rw [network] at network''
      obtain rfl := Option.some.inj (Result.ok_injective network'')
      rw [data] at data''
      obtain rfl := Result.ok_injective data''
      obtain ⟨wireSegment, received, header, _⟩ :=
        TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
      have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
        cases net <;> exact received
      obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
      obtain ⟨rawSegment, readSegment, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
      rw [segment] at readSegment
      obtain rfl := Result.ok_injective readSegment
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [TcpLayerHas.has_eq, resetFlag] at nativeRst
      have wireRst : wireSegment.header.flags.rst = true := by
        rw [header, ← flags]
        exact (Result.ok_injective nativeRst).symm
      obtain ⟨suffix, related, later, timed, -⟩ :=
        TcpLayerTopHandshakeArriveDispatch.observe_closed_port_reset (effNow start now) proto dg
          kept clockAfter view network unmatched wire (by rw [header]) (by rw [header])
          wireRst inputBytes inputLocal (broadcast.trans broadcastFree) pairNet below
      refine ⟨.Done, _, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa only [answer, ← List.append_assoc] using related
      · rw [← clockBefore]
        intro event member time recorded
        rcases List.mem_append.mp member with early | late
        · exact atTime event early time recorded
        · exact later event late time recorded
      · rw [← clockBefore]
        intro recoverable
        simpa only [List.append_assoc] using timed (onTime recoverable)
      · intro impossible
        cases impossible
      · intro _ impossible
        cases impossible

/-- On any related `CLOSING` or `LAST-ACK` slot, `Tcp.tick_row_for_take`
returns `ok (closed, after)`. -/
theorem closing_tick_for_take_exists
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (slot : SlotSome mem s i row)
    (_state : row.state = .Closing ∨ row.state = .LastAck)
    (eff : U64) :
    ∃ closed after, Tcp.tick_row_for_take mem s i eff = ok (closed, after) := by
  obtain ⟨_, _, rows, notBefore, dueBefore⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore slot
  by_cases due : TcpLayerTopTimersTickEarly.TickDue row eff
  · obtain ⟨_, _, closed, after, _, _, tick, _⟩ :=
      TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s eff inv slot due
    exact ⟨closed, after, tick⟩
  · obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
    have ⟨_, _, _, slotRead⟩ := slot
    rw [read] at slotRead
    obtain rfl := ok_inj slotRead
    have notWake : ¬ (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) :=
      fun w => due (.inl w)
    have notFar : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) :=
      fun far => due (.inr (.inr far))
    let row0 : conn.Conn Bf Rn := { row with now := if eff > row.now then eff else row.now }
    have run : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row0 := by
      unfold TickRun
      rw [ite_eq_right (fun d => d.elim notWake notFar)]
    have spec := tick_row_for_take_spec mem s i eff row row0 back readMut run
    exact ⟨stateClosed row0.state, raiseFlags row0 { s with rows := back (some row0) }, spec⟩

/-- Two hosts holding the same `CLOSING` or `LAST-ACK` row at slot `i` agree on
whether `Tcp.tick_row_for_take` closes slot `i` at `eff`. -/
theorem closing_tick_closed_same
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s₁ s₂ after₁ after₂ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64} {c₁ c₂ : Bool}
    (rel₁ : TcpTopRel mem laws config key cookieKey s₁ l h)
    (slot₁ : SlotSome mem s₁ i row)
    (slot₂ : SlotSome mem s₂ i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (tick₁ : Tcp.tick_row_for_take mem s₁ i eff = ok (c₁, after₁))
    (tick₂ : Tcp.tick_row_for_take mem s₂ i eff = ok (c₂, after₂)) :
    c₁ = c₂ := by
  obtain ⟨_, _, rows, notBefore, dueBefore⟩ := rel₁.witness
  have inv := slotInv_of_invs rel₁.clock_inv rel₁.host_queue rows notBefore dueBefore slot₁
  have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  obtain ⟨row', actual⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst eff inv four
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff).trans actual
  let trigger : Prop := (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∨
    (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)
  let row1 : conn.Conn Bf Rn :=
    if trigger then row' else { row with now := if eff > row.now then eff else row.now }
  have run : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row1 := by
    unfold TickRun
    by_cases ht : trigger
    · simp only [trigger] at ht
      simp only [row1, trigger, ht, ↓reduceIte]
      exact bumped
    · simp only [trigger] at ht
      simp only [row1, trigger, ht, ↓reduceIte]
  obtain ⟨_, back₁, read₁, mut₁⟩ := laws.rows.1 s₁.rows i
  have ⟨_, _, _, slotRead₁⟩ := slot₁
  rw [slotRead₁] at read₁
  obtain rfl := ok_inj read₁
  obtain ⟨_, back₂, read₂, mut₂⟩ := laws.rows.1 s₂.rows i
  have ⟨_, _, _, slotRead₂⟩ := slot₂
  rw [slotRead₂] at read₂
  obtain rfl := ok_inj read₂
  have spec₁ := tick_row_for_take_spec mem s₁ i eff row row1 back₁ mut₁ run
  have spec₂ := tick_row_for_take_spec mem s₂ i eff row row1 back₂ mut₂ run
  have eq₁ := (Prod.mk.inj (ok_inj (tick₁.symm.trans spec₁))).1
  have eq₂ := (Prod.mk.inj (ok_inj (tick₂.symm.trans spec₂))).1
  exact eq₁.trans eq₂.symm

#print axioms closing_next_listener
#print axioms closing_public_take_general
#print axioms closing_due_controlOnly_of_timerCloseCond
#print axioms r2RetryMatches_of_same_host
#print axioms closing_after_closing_tick_lookup
#print axioms finish_closing_after_closing_tick
#print axioms closing_tick_for_take_exists
#print axioms closing_tick_closed_same
end TcpLayerTopCloseArriveClosingDueClose
