import TcpLayerTopHandshakeSynRecvConnected
import TcpLayerTopCloseArriveTwNoRoom
import TcpLayerTopCloseArriveTwLeaves
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopHandshakeSynRecvBoundLocal
import TcpLayerTopDataGeneralDefs

/-! # SYN-RECEIVED arrival with a due timer (`TcpLayerTopHandshakeSynRecvDue`)

Proves the `due` route of
`TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes`: when a
decoded unicast transport segment arrives for a `SYN-RECEIVED` row whose
`<SYN,ACK>` has already been sent (`row.send.iss < row.send.max`) and whose
timer is due at the stepped arrival clock (`row.timers.wake ≤ max now s.clock`
with `row.timers.wake < seq.FAR`), `Tcp.tick_row_for_take` runs first and the
arrival then continues on the ticked host.

Because `row.state = .SynReceived` and `row.send.iss < row.send.max`,
`syn_una_iss_sync` gives `row.send.una < row.send.max`, so neither the
TIME-WAIT deadline nor the ECN-release / deferred-first-send timer branches can
fire. The six reachable branches of `tick_row_for_take` leave slot `slot` in one
of four states:

* **Closed** (`closed = true`): idle/user-timeout close, active R2 abort, or an
  R2 return to LISTEN/TIME-WAIT that closes immediately (overlapping listener or
  expired 2 MSL). A second `find_for` then dispatches either to the CLOSED-port
  path (room, RST, or full-ring offered) or to a redispatched listener (ignored,
  full-ring offered, ACK→RST, accepted SYN, or zero-MSS SYN→RST).
* **Listen** (`closed = false`, R2 passive return kept): slot `slot` stays open
  in `LISTEN` and handles all five listener outcomes directly via
  `take_general_listen_spec`.
* **TimeWait** (`closed = false`, R2 reopen return kept): slot `slot` restores
  the saved live `TIME-WAIT` incarnation (not yet past 2 MSL, `retransmit = FAR`,
  `user_timeout_at = FAR`) and routes to the live `TIME-WAIT` continuation.
* **SynReceived** (`closed = false`, calm tick or RTO backoff): slot `slot`
  stays `SYN-RECEIVED` with `send.iss < send.max` and no timer due at `eff`,
  and dispatches through the quiet `SYN-RECEIVED` arms (full-ring untaken,
  `nonProc`, `reset`, `toListenPassive`, `toListenRestore`, `replyRst`, and the
  open `process` / `crossing` continuations).

All new proofs live here without editing existing modules.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveUntaken (NetMatches SameRows find_for_conn_ends below_transport_eq find_for_congr_ok)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerTopTimersChosen (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDue

open TcpLayerArrive (ok_inj)

/-! ## Section 1: Taken arrival obligations and common helpers -/

/-- The taken (`Or.inl`) branch of `ArriveObl` for a `.Done` arrival: the
segment is accepted into the host history (`.below b`) rather than left offered. -/
def TakenArriveObl {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let m := tcpTakes mem
  let r := tcpHostForm config.receive_bytes key
  ∃ s' es, m.arrive s now b = ok (.Done, s') ∧
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

private theorem has_flag (flags flag : U8) :
    arrive.has flags flag = ok ((flags &&& flag) != 0#u8) := by
  unfold arrive.has
  simp [lift]

private theorem slot_row_eq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = ok b) : ∃ a, x = ok a ∧ f a = ok b :=
  TcpLayerScoreboard.bind_ok_inv h

/-- A non-reset arrival on the selected SYN-RECEIVED row is control-only
when its current log has an earliest retransmission position or the arrival
carries ACK. The position can come from an outstanding SYN or a deferred retry. -/
theorem synRecv_controlOnly_of_rto_or_ack {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived)
    (last : (cs (slotRecordId slot row)).getLast? = some inc)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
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
    (control : (∃ pos, earliestRtoPosition inc.agreed (entries inc.log) = some pos) ∨
      ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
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
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  have pairEq := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noReset] at nativeRst
  have noRstSpec : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (Result.ok_injective nativeRst).symm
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
  refine ⟨cs, reads, Or.inr (Or.inr ⟨by rw [parsed]; exact noRstSpec,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pairEq ▸ local_, pairEq ▸ remote,
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [localPort],
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [remotePort],
    ?_⟩)⟩
  rcases control with ⟨pos, rto⟩ | ack
  · exact Or.inr (Or.inr (Or.inl (by rw [rto]; rfl)))
  · have nativeAck := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, ack] at nativeAck
    have ackSpec : spec.header.flags.ack = true := by
      rw [header, ← flags]
      exact (Result.ok_injective nativeAck).symm
    have phaseEq : phase inc.agreed inc.proto = .synReceived := by
      rw [matched.phase_eq, rowPhase, state]
    exact Or.inl ⟨Or.inr (Or.inl phaseEq), by rw [parsed]; exact ackSpec⟩

/-- A sent SYN or an incoming ACK makes a non-reset SYN-RECEIVED arrival control-only. -/
theorem synRecv_controlOnly_of_sent_or_ack {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived)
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
    (control : row.send.iss.val < row.send.max.val ∨ ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have wf := (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
  obtain ⟨_, _, _, _, _, hdiff, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, inc, last, matched, _⟩ := wf
  apply synRecv_controlOnly_of_rto_or_ack reads selected state last matched addr network data decode
    segment find ?_ noReset
  rcases control with sent | ack
  · have unaEqIss : row.send.una = row.send.iss :=
      (rows.syn_una_iss_sync slot row selected four).1 (Or.inr state)
    have unaLtMax : row.send.una.val < row.send.max.val := by rw [unaEqIss]; exact sent
    have eo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
      have h0 := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four (by rw [unaEqIss])
        (Nat.le_of_lt unaLtMax) hdiff
      simpa only [unaLtMax, ↓reduceIte] using h0
    refine Or.inl ⟨UInt32.ofNat row.send.una.val, ?_⟩
    unfold earliestRtoPosition
    change (earliestOutstanding inc.agreed inc.proto).or _ = _
    rw [eo]
    rfl
  · exact Or.inr ack

/-- A due sent SYN in SYN-RECEIVED makes a non-reset segment control-only. -/
theorem synRecv_sent_controlOnly {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived)
    (sent : row.send.iss.val < row.send.max.val)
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
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
  synRecv_controlOnly_of_sent_or_ack rel selected state addr network data decode segment find
    (Or.inl sent) noReset

/-- Generalization of `TcpLayerTopCloseArriveDue.time_wait_next_listener` to any
4-tuple connection state (including `SYN-RECEIVED`): a second `find_for` match
after the selected slot closes must be a listener in a different slot. -/
theorem synRecv_next_listener {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i j : Usize} {old closed listener : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {source destination : U16}
    (rows : RowsInv mem laws config key s cs l) (frame : TickFrame mem s after i)
    (oldSlot : SlotSome mem s i old) (oldFour : HasFourTuple old.state)
    (closedSlot : SlotSome mem after i closed) (closedState : closed.state = .Closed)
    (nextSlot : SlotSome mem after j listener)
    (before : Tcp.find_for mem s net source destination = ok (some i))
    (next : Tcp.find_for mem after net source destination = ok (some j)) :
    j ≠ i ∧ listener.state = .Listen := by
  obtain ⟨count, countRead, inside, oldRead⟩ := oldSlot
  have oldSlot' : SlotSome mem s i old := ⟨count, countRead, inside, oldRead⟩
  obtain ⟨afterCount, afterRead, afterInside, closedRead⟩ := closedSlot
  have closedSlot' : SlotSome mem after i closed := ⟨afterCount, afterRead, afterInside, closedRead⟩
  obtain ⟨r, read, found, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net source destination
  rw [before] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨first, firstSlot, firstMatch⟩ := found i rfl
  have firstEq := slot_row_eq firstSlot oldSlot'
  subst first
  have oldMatch : TcpLayerTopHandshakeSpecs.MatchesPeerConn old net source destination := by
    rcases firstMatch with connection | listen
    · exact connection
    · have st := listen.1.1
      rw [st] at oldFour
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
    have same := slot_row_eq closedSlot' nextSlot
    subst listener
    rcases secondMatch with connection | listen
    · have four := connection.1
      rw [closedState] at four
      exact four
    · have st := listen.1.1
      rw [closedState] at st
      cases st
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
    exact False.elim (rows.unique_tcb i j old listener (Ne.symm different) oldSlot'
      ((frame.slotSome_iff_of_ne different).mp nextSlot) oldMatch.1 connection.1
      (Result.ok_injective endsNext))
  · exact listen.1.1

private theorem matched_conn_ends_eq {B E : Type} {r1 r2 : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (h1 : TcpLayerTopHandshakeSpecs.MatchesPeerConn r1 net sp dp)
    (h2 : TcpLayerTopHandshakeSpecs.MatchesPeerConn r2 net sp dp) :
    r1.ends = r2.ends := by
  have toEnds : ∀ r : conn.Conn B E,
      TcpLayerTopHandshakeSpecs.MatchesPeerConn r net sp dp →
      ends_of net sp dp = ok r.ends := by
    intro r hm
    obtain ⟨_, hlp, hrp, hnet⟩ := hm
    apply TcpLayerTopCloseArriveCommon.ends_of_eq_row_ends _ hrp.symm hlp.symm
    cases rn : r.ends.network <;> cases net <;> simp only [rn, NetMatches] at hnet ⊢
    all_goals exact ⟨hnet.2.symm, hnet.1.symm⟩
  exact Result.ok_injective ((toEnds r1 h1).symm.trans (toEnds r2 h2))

/-- If a tick leaves slot `slot` in a 4-tuple state (`SynReceived` or `TimeWait`)
with the same `ends`, `find_for` on `after` still selects `slot`. -/
theorem find_for_after_same_ends {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (rowsAfter : RowsInv mem laws config key after cs' l')
    (oldSlot : SlotSome mem s slot row) (oldFour : HasFourTuple row.state)
    (newSlot : SlotSome mem after slot current) (newFour : HasFourTuple current.state)
    (sameEnds : current.ends = row.ends)
    (before : Tcp.find_for mem s net sp dp = ok (some slot)) :
    Tcp.find_for mem after net sp dp = ok (some slot) := by
  have oldSlot' := oldSlot
  obtain ⟨count, countRead, _, _⟩ := oldSlot'
  obtain ⟨res0, hres0, hsome0, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net sp dp
  rw [before] at hres0
  obtain rfl := (Result.ok_injective hres0).symm
  obtain ⟨r0, hs0, hm0⟩ := hsome0 slot rfl
  obtain rfl := (slot_row_eq hs0 oldSlot).symm
  have hmc0 : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net sp dp := by
    rcases hm0 with hc | hl
    · exact hc
    · rw [hl.1.1] at oldFour; exact False.elim oldFour
  have hmc1 : TcpLayerTopHandshakeSpecs.MatchesPeerConn current net sp dp :=
    ⟨newFour, by rw [sameEnds]; exact hmc0.2.1, by rw [sameEnds]; exact hmc0.2.2.1,
      by rw [sameEnds]; exact hmc0.2.2.2⟩
  have newSlot' := newSlot
  obtain ⟨count', countRead', _, _⟩ := newSlot'
  obtain ⟨res1, hres1, hsome1, hnone1⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after count' countRead' net sp dp
  cases res1 with
  | none =>
    exact False.elim ((hnone1 rfl slot current newSlot).1 hmc1)
  | some j =>
    by_cases hji : j = slot
    · subst hji; exact hres1
    · exfalso
      obtain ⟨rj, hsj, hmj⟩ := hsome1 j rfl
      rcases hmj with hcj | hlj
      · exact rowsAfter.unique_tcb j slot rj current hji hsj newSlot hcj.1 newFour
          (matched_conn_ends_eq hcj hmc1)
      · exact hlj.2 slot current newSlot hmc1

private theorem bounds_overlap_of_both_match_listen {B E : Type} {r1 r2 : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {dp : U16}
    (h1 : TcpLayerTopHandshakeSpecs.MatchesPeerListen r1 net dp)
    (h2 : TcpLayerTopHandshakeSpecs.MatchesPeerListen r2 net dp) :
    bounds_overlap r1.bound r2.bound = ok true := by
  have hm1 := h1.2.2
  have hm2 := h2.2.2
  cases hb1 : r1.bound with
  | Any => simp [bounds_overlap]
  | V4 a1 =>
    cases hb2 : r2.bound with
    | Any => simp [bounds_overlap]
    | V4 a2 =>
      cases net with
      | V4 _ dst =>
        simp only [hb1, hb2] at hm1 hm2
        subst hm1; subst hm2
        simp [bounds_overlap]
      | V6 _ _ =>
        simp [hb1] at hm1
    | V6 a2 =>
      cases net with
      | V4 _ _ => simp [hb2] at hm2
      | V6 _ _ => simp [hb1] at hm1
  | V6 a1 =>
    cases hb2 : r2.bound with
    | Any => simp [bounds_overlap]
    | V4 a2 =>
      cases net with
      | V4 _ _ => simp [hb1] at hm1
      | V6 _ _ => simp [hb2] at hm2
    | V6 a2 =>
      cases net with
      | V4 _ _ => simp [hb1] at hm1
      | V6 _ dst =>
        simp only [hb1, hb2] at hm1 hm2
        subst hm1; subst hm2
        simp [bounds_overlap]

private def BoundMatches (b : conn.Bound) (net : fictionet_proto_tcp.segment.Network) : Prop :=
  match b, net with
  | .Any, _ => True
  | .V4 a, .V4 _ d => a = d
  | .V6 a, .V6 _ d => a = d
  | _, _ => False

private theorem bound_matches_net_of_local {B E : Type} {row : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {netI : TcpProtoSpec.Network}
    (hbl : ∀ a, boundToAddr row.bound = some a → netI.localAddress = a)
    (hloc : netI.localAddress =
      (match row.ends.network with | .V4 l _ => .v4 l.bv | .V6 l _ => .v6 l.bv))
    (hnetM : match row.ends.network, net with
      | .V4 l r, .V4 s d => l = d ∧ r = s
      | .V6 l r, .V6 s d => l = d ∧ r = s
      | _, _ => False) :
    BoundMatches row.bound net := by
  unfold BoundMatches
  cases hb : row.bound with
  | Any => trivial
  | V4 a =>
    have ha : netI.localAddress = .v4 a.bv := hbl (.v4 a.bv) (by simp [boundToAddr, hb])
    rw [hloc] at ha
    cases hrn : row.ends.network with
    | V4 l r =>
      rw [hrn] at ha hnetM; dsimp only at ha
      injection ha with hbv
      have hl : l = a := (TcpLayerDispatch.bv32_inj l a).mp hbv
      cases net with
      | V4 src dst => exact hl.symm.trans hnetM.1
      | V6 _ _ => exact False.elim hnetM
    | V6 _ _ => rw [hrn] at ha; cases ha
  | V6 a =>
    have ha : netI.localAddress = .v6 a.bv := hbl (.v6 a.bv) (by simp [boundToAddr, hb])
    rw [hloc] at ha
    cases hrn : row.ends.network with
    | V4 _ _ => rw [hrn] at ha; cases ha
    | V6 l r =>
      rw [hrn] at ha hnetM; dsimp only at ha
      injection ha with hbv
      have hl : l = a := (TcpLayerDispatch.bv128_inj l a).mp hbv
      cases net with
      | V4 _ _ => exact False.elim hnetM
      | V6 src dst => exact hl.symm.trans hnetM.1

/-- If an R2 passive return leaves slot `slot` in `LISTEN` (with the same
`local_port` and `bound`), `find_for` on `after` still selects `slot`. -/
theorem find_for_after_return_listen {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (readsBefore : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsBefore : RowsInv mem laws config key s cs l)
    (rowsAfter : RowsInv mem laws config key after cs' l')
    (frame : TickFrame mem s after slot)
    (oldSlot : SlotSome mem s slot row)
    (oldSr : row.state = .SynReceived) (oldPassive : row.opened = conn.Opened.Passive)
    (oldNotTw : row.reopen.from_tw = false)
    (newSlot : SlotSome mem after slot current) (newListen : current.state = .Listen)
    (samePort : current.ends.local_port = row.ends.local_port)
    (sameBound : current.bound = row.bound)
    (before : Tcp.find_for mem s net sp dp = ok (some slot)) :
    Tcp.find_for mem after net sp dp = ok (some slot) := by
  have oldFour : HasFourTuple row.state := by rw [oldSr]; trivial
  have oldSlot' := oldSlot
  obtain ⟨count, countRead, _, _⟩ := oldSlot'
  obtain ⟨res0, hres0, hsome0, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net sp dp
  rw [before] at hres0
  obtain rfl := (Result.ok_injective hres0).symm
  obtain ⟨r0, hs0, hm0⟩ := hsome0 slot rfl
  obtain rfl := (slot_row_eq hs0 oldSlot).symm
  have hmc0 : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net sp dp := by
    rcases hm0 with hc | hl
    · exact hc
    · rw [hl.1.1] at oldFour; exact False.elim oldFour
  obtain ⟨inc, hlast, hrm, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsBefore oldSlot oldFour
  have hmem : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? hlast
  obtain ⟨netI, hnetI, _, htrace⟩ :=
    (readsBefore.1 (slotRecordId slot row) hrm.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hopen := TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace htrace
  have hbl := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hrm oldSr oldPassive oldNotTw
    netI (entries inc.log) (List.Sublist.refl _) hopen
  have hpairEq := hrm.pair_eq oldFour
  have hloc : netI.localAddress =
      (match row.ends.network with | .V4 l _ => .v4 l.bv | .V6 l _ => .v6 l.bv) := by
    rw [← hpairEq] at hnetI
    unfold endsToPair at hnetI
    cases hrn : row.ends.network with
    | V4 l r =>
      rw [hrn] at hnetI; dsimp only [HostForm.network] at hnetI
      injection hnetI with hnetI; subst hnetI; rfl
    | V6 l r =>
      rw [hrn] at hnetI; dsimp only [HostForm.network] at hnetI
      injection hnetI with hnetI; subst hnetI; rfl
  have hbm : BoundMatches current.bound net := by
    rw [sameBound]
    exact bound_matches_net_of_local hbl hloc hmc0.2.2.2
  have hml1 : TcpLayerTopHandshakeSpecs.MatchesPeerListen current net dp :=
    ⟨newListen, by rw [samePort]; exact hmc0.2.1, hbm⟩
  have newSlot' := newSlot
  obtain ⟨count', countRead', _, _⟩ := newSlot'
  obtain ⟨res1, hres1, hsome1, hnone1⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after count' countRead' net sp dp
  cases res1 with
  | none =>
    exact False.elim ((hnone1 rfl slot current newSlot).2 hml1)
  | some j =>
    by_cases hji : j = slot
    · subst hji; exact hres1
    · exfalso
      obtain ⟨rj, hsj, hmj⟩ := hsome1 j rfl
      rcases hmj with hcj | hlj
      · have hsj_before : SlotSome mem s j rj := (frame.slotSome_iff_of_ne hji).mp hsj
        exact rowsBefore.unique_tcb j slot rj row hji hsj_before oldSlot hcj.1 oldFour
          (matched_conn_ends_eq hcj hmc0)
      · have hov := bounds_overlap_of_both_match_listen hlj.1 hml1
        have huniq := rowsAfter.unique_listen j slot rj current hji hsj newSlot hlj.1.1 newListen
          (hlj.1.2.1.trans hml1.2.1.symm)
        rw [hov] at huniq
        cases ok_inj huniq

/-- Helper: from `¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)`, recover
`t = seq.FAR ∨ eff.val < t.val`. -/
private theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

/-- After an RTO backoff or calm tick that keeps a `SYN-RECEIVED` row in
`SYN-RECEIVED` at clock `eff`, no timer on the ticked row is due at `eff`. -/
theorem synRecv_stay_not_due_of_timers {B E : Type} {current : conn.Conn B E} {eff : U64}
    (hwake : current.timers.wake.val = min current.timers.retransmit.val
      (min current.timers.ack.val (min current.timers.time_wait.val
        (min current.timers.persist.val current.timers.idle.val))))
    (hrt : current.timers.retransmit = seq.FAR ∨ eff.val < current.timers.retransmit.val)
    (hak : current.timers.ack = seq.FAR ∨ eff.val < current.timers.ack.val)
    (htw : current.timers.time_wait = seq.FAR)
    (hpe : current.timers.persist = seq.FAR ∨ eff.val < current.timers.persist.val)
    (hid : current.timers.idle = seq.FAR ∨ eff.val < current.timers.idle.val) :
    ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake < seq.FAR) := by
  rintro ⟨hle, hlt⟩
  have hlt' : current.timers.wake.val < seq.FAR.val := hlt
  have allGtOrFar : ∀ x : U64, (x = seq.FAR ∨ eff.val < x.val) → eff.val < x.val ∨ x.val = seq.FAR.val := by
    intro x hx
    rcases hx with rfl | hg
    · exact Or.inr rfl
    · exact Or.inl hg
  have c1 := allGtOrFar _ hrt
  have c2 := allGtOrFar _ hak
  have c3 : current.timers.time_wait.val = seq.FAR.val := congrArg UScalar.val htw
  have c4 := allGtOrFar _ hpe
  have c5 := allGtOrFar _ hid
  rw [hwake] at hle hlt'
  omega

/-! ## Section 2: Pure Aeneas `TcpRowsEquiv` transfer for open ticks (`closed = false`) -/

theorem rowsInv_of_rowsEquiv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hrows : RowsInv mem laws config key s cs l) :
    RowsInv mem laws config key s0 cs l := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcnt, hrow⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  have hown_iff : ∀ nm inc, ActiveRowOwns mem laws s0 l nm inc ↔ ActiveRowOwns mem laws s l nm inc := by
    intro nm inc; simp only [ActiveRowOwns, hslot_iff]
  exact
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt.trans h1, h2⟩
      gen_mono := fun i r g hs => hrows.gen_mono i r g ((hslot_iff i r).mp hs)
      cold_mask_sound := fun i r hs => hrows.cold_mask_sound i r ((hslot_iff i r).mp hs)
      live_no_reset := fun i r hs => hrows.live_no_reset i r ((hslot_iff i r).mp hs)
      live_no_close_report := fun i r hs => hrows.live_no_close_report i r ((hslot_iff i r).mp hs)
      est_fin_none := fun i r hs => hrows.est_fin_none i r ((hslot_iff i r).mp hs)
      est_recv_fin := fun i r hs => hrows.est_recv_fin i r ((hslot_iff i r).mp hs)
      rx_shift_eq := fun i r hs => hrows.rx_shift_eq i r ((hslot_iff i r).mp hs)
      retrans_limits_wf := fun i r hs => hrows.retrans_limits_wf i r ((hslot_iff i r).mp hs)
      syn_una_iss_sync := fun i r hs => hrows.syn_una_iss_sync i r ((hslot_iff i r).mp hs)
      ts_offset_sync := fun i r hs => hrows.ts_offset_sync i r ((hslot_iff i r).mp hs)
      receive_shift_sync := fun i r hs => hrows.receive_shift_sync i r ((hslot_iff i r).mp hs)
      pre_sync_clean := fun i r hs => hrows.pre_sync_clean i r ((hslot_iff i r).mp hs)
      send_max_le_buf := fun i r hs => hrows.send_max_le_buf i r ((hslot_iff i r).mp hs)
      reopen_no_syn_data := hrows.reopen_no_syn_data
      listen_start_clean := hrows.listen_start_clean
      all_syns_ws := hrows.all_syns_ws
      slot_wf := fun i r hs => hrows.slot_wf i r ((hslot_iff i r).mp hs)
      closed_inc_ended := fun nm hnm inc hinc hna =>
        hrows.closed_inc_ended nm hnm inc hinc (fun h => hna ((hown_iff nm inc).mpr h))
      unique_tcb := fun i j r1 r2 hne hs1 hs2 =>
        hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
      unique_listen := fun i j r1 r2 hne hs1 hs2 =>
        hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
      reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc ((hact_iff i r inc).mp ha) }

theorem notBeforeInv_of_rowsEquiv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s0 s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hnb : NotBeforeInv mem laws s cs l) :
    NotBeforeInv mem laws s0 cs l := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hclk, hcnt, hrow⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  exact
    { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hact_iff i r inc).mp ha)
      persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hact_iff i r inc).mp ha)
      persist_at_una := fun i r inc ha => by rw [hclk]; exact hnb.persist_at_una i r inc ((hact_iff i r inc).mp ha)
      time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hact_iff i r inc).mp ha)
      time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot_iff i r).mp hs)
      user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot_iff i r).mp hs)
      idle_positive_and_eligible := fun i r hs => hnb.idle_positive_and_eligible i r ((hslot_iff i r).mp hs)
      idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot_iff i r).mp hs)
      rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot_iff i r).mp hs)
      timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot_iff i r).mp hs) }

theorem dueInv_of_rowsEquiv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s0 s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hdue : DueInv mem laws s cs l) :
    DueInv mem laws s0 cs l := by
  obtain ⟨_, _, _, _, _, _, _, hrep, _, _, _, hclk, hcnt, hrow⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  exact
    { owed_conn_replies := fun i r inc ha => hdue.owed_conn_replies i r inc ((hact_iff i r inc).mp ha)
      active_open_syn_due := fun i r inc ha => by
        rw [hclk]; exact hdue.active_open_syn_due i r inc ((hact_iff i r inc).mp ha)
      ack_deadline_armed := fun i r inc idx rx ha => by
        rw [hclk]; exact hdue.ack_deadline_armed i r inc idx rx ((hact_iff i r inc).mp ha)
      unacked_rto_armed := fun i r inc t0 ha => by
        rw [hclk]; exact hdue.unacked_rto_armed i r inc t0 ((hact_iff i r inc).mp ha)
      unacked_retransmit_armed := fun i r inc ha => by
        rw [hclk]; exact hdue.unacked_retransmit_armed i r inc ((hact_iff i r inc).mp ha)
      zwp_armed := fun i r inc b ha => by
        rw [hclk]; exact hdue.zwp_armed i r inc b ((hact_iff i r inc).mp ha)
      fin_queued_progress := fun i r inc ha => by
        rw [hclk]; exact hdue.fin_queued_progress i r inc ((hact_iff i r inc).mp ha)
      fin_queued_ready := fun i r inc ha => hdue.fin_queued_ready i r inc ((hact_iff i r inc).mp ha)
      unsent_progress := fun i r inc ha => by
        rw [hclk]; exact hdue.unsent_progress i r inc ((hact_iff i r inc).mp ha)
      pending_reset_tracked := fun i r hs => hdue.pending_reset_tracked i r ((hslot_iff i r).mp hs)
      pending_report_pullable := fun i r inc ha hnp => by
        rw [hrep]; exact hdue.pending_report_pullable i r inc ((hact_iff i r inc).mp ha) hnp }

theorem tcpRowsEquiv_symm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {a b : Tcp M Bf Rn Rw Ow} (h : TcpRowsEquiv mem a b) : TcpRowsEquiv mem b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, fun j => (h.2.2.2.2.2.2.2.2.2.2.2.2.2 j).symm⟩

private theorem tcpRowsEquiv_with_rows {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {a b : Tcp M Bf Rn Rw Ow} {rA rB : Rw} (h : TcpRowsEquiv mem a b)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count rA =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rB)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row rA j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rB j) :
    TcpRowsEquiv mem { a with rows := rA } { b with rows := rB } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, hcnt, hrow⟩

private theorem row_would_owe_reset_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (at_ : Usize) (sg : arrive.Seg) :
    Tcp.row_would_owe_reset mem a at_ sg = Tcp.row_would_owe_reset mem b at_ sg := by
  unfold Tcp.row_would_owe_reset
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_]

private theorem listen_syn_would_owe_reset_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (at_ : Usize) (sg : arrive.Seg) (mss : Option U16) :
    Tcp.listen_syn_would_owe_reset mem a at_ sg mss =
      Tcp.listen_syn_would_owe_reset mem b at_ sg mss := by
  unfold Tcp.listen_syn_would_owe_reset
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_]

private theorem has_listen_conflict_loop_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b)
    (at_ : Usize) (port : U16) (bound : conn.Bound) (count : Usize) :
    Tcp.has_listen_conflict_loop mem a.rows at_ port bound count 0#usize =
      Tcp.has_listen_conflict_loop mem b.rows at_ port bound count 0#usize := by
  have ha : ∀ j : Usize, ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row a.rows j = ok o := by
    intro j; obtain ⟨o, _, hr, _⟩ := laws.rows.1 a.rows j; exact ⟨o, hr⟩
  have hb : ∀ j : Usize, ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row b.rows j = ok o := by
    intro j; obtain ⟨o, _, hr, _⟩ := laws.rows.1 b.rows j; exact ⟨o, hr⟩
  obtain ⟨va, hva, hiffa⟩ := TcpLayerTopHandshakeSynRecvSettle.has_listen_conflict_loop_spec
    mem a.rows at_ port bound count ha count.val 0#usize (by omega)
  obtain ⟨vb, hvb, hiffb⟩ := TcpLayerTopHandshakeSynRecvSettle.has_listen_conflict_loop_spec
    mem b.rows at_ port bound count hb count.val 0#usize (by omega)
  rw [hva, hvb]
  congr 1
  have hiff : va = true ↔ vb = true := by
    rw [hiffa, hiffb]
    unfold TcpLayerTopHandshakeSynRecvSettle.ConflictFrom
    simp only [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2]
  cases va <;> cases vb <;> simp_all

private theorem settle_listen_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b b' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {closed : Bool}
    (hobs : TcpRowsEquiv mem a b)
    (hset : Tcp.settle_listen mem b at_ = ok (closed, b')) :
    ∃ a', Tcp.settle_listen mem a at_ = ok (closed, a') ∧ TcpRowsEquiv mem a' b' := by
  unfold Tcp.settle_listen at hset ⊢
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_]
  obtain ⟨o, ho, hset⟩ := bind_ok_inv hset
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hset)
    exact ⟨a, rfl, hobs⟩
  | some row =>
    dsimp only at hset ⊢
    obtain ⟨cfl, hcfl, hbr⟩ := bind_ok_inv hset
    have hcflA : Tcp.has_listen_conflict mem a at_ row.incarnation.ends.local_port row.bound = ok cfl := by
      unfold Tcp.has_listen_conflict at hcfl ⊢
      obtain ⟨cnt, hcnt, hloop⟩ := bind_ok_inv hcfl
      rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.1, hcnt, bind_ok]
      rw [has_listen_conflict_loop_equiv laws hobs at_ row.incarnation.ends.local_port row.bound cnt]
      exact hloop
    rw [hcflA, bind_ok]
    cases cfl with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hbr)
      exact ⟨a, rfl, hobs⟩
    | true =>
      simp only [↓reduceIte] at hbr ⊢
      obtain ⟨⟨ob, backb⟩, hmutb, hbr⟩ := bind_ok_inv hbr
      simp only [uncurry_apply_pair] at hbr
      obtain ⟨oa, backa, hrda, hmuta⟩ := laws.rows.1 a.rows at_
      have hoa_eq : oa = ob := by
        obtain ⟨ob', _, hrdb, hmutb'⟩ := laws.rows.1 b.rows at_
        rw [hmutb] at hmutb'
        have h1 : ob' = ob := (Prod.mk.inj (ok_inj hmutb')).1.symm
        have h2 := hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_
        rw [hrda, hrdb, h1] at h2
        exact ok_inj h2
      subst hoa_eq
      rw [hmuta, bind_ok]; simp only [uncurry_apply_pair]
      cases oa with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hbr)
        have hba : backa none = a.rows := laws.rows.2.2.2 a.rows at_ backa hmuta
        have hbb : backb none = b.rows := laws.rows.2.2.2 b.rows at_ backb hmutb
        refine ⟨{ a with rows := backa none }, rfl, ?_⟩
        rw [hba, hbb]; exact hobs
      | some row1 =>
        dsimp only at hbr ⊢
        obtain ⟨row2, hcl, hbr⟩ := bind_ok_inv hbr
        rw [hcl, bind_ok]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hbr)
        obtain ⟨hca, hra⟩ := laws.rows.2.1 a.rows at_ row1 backa hmuta row2
        obtain ⟨hcb, hrb⟩ := laws.rows.2.1 b.rows at_ row1 backb hmutb row2
        refine ⟨{ a with rows := backa (some row2) }, rfl, tcpRowsEquiv_with_rows hobs
          (hca.trans (hobs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hcb.symm)) fun j => ?_⟩
        rw [hra j, hrb j]
        split
        · rfl
        · exact hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 j

private theorem owe_with_ts_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {a b b' : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b)
    (ends : conn.Ends) (reply : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (howe : Tcp.owe_with_ts mem b ends reply tos hop ts_p ts_v ts_e = ok b') :
    ∃ a', Tcp.owe_with_ts mem a ends reply tos hop ts_p ts_v ts_e = ok a' ∧
      TcpRowsEquiv mem a' b' := by
  obtain ⟨hoved, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩ := hobs
  unfold Tcp.owe_with_ts at howe ⊢
  obtain ⟨⟨places, back⟩, hasm, howe⟩ := bind_ok_inv howe
  rw [hoved, hasm, bind_ok]; simp only [uncurry_apply_pair] at howe ⊢
  have hfull_iff : a.owed_len >= Slice.len places ↔ b.owed_len >= Slice.len places := by rw [hlen]
  by_cases hfull : b.owed_len >= Slice.len places
  · have hfullA : a.owed_len >= Slice.len places := hfull_iff.mpr hfull
    simp only [hfull, ↓reduceIte] at howe
    simp only [hfullA, ↓reduceIte]
    obtain rfl := ok_inj howe
    exact ⟨{ a with owed := back places }, rfl,
      ⟨rfl, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩⟩
  · have hfullA : ¬ (a.owed_len >= Slice.len places) := mt hfull_iff.mp hfull
    simp only [hfull, ↓reduceIte] at howe
    simp only [hfullA, ↓reduceIte]
    cases reply with
    | None =>
      dsimp only at howe ⊢
      obtain rfl := ok_inj howe
      exact ⟨{ a with owed := back places }, rfl,
        ⟨rfl, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩⟩
    | Reset seq =>
      dsimp only at howe ⊢
      obtain ⟨at0, hat0, howe⟩ := bind_ok_inv howe
      obtain ⟨at1, hat1, howe⟩ := bind_ok_inv howe
      obtain ⟨places1, hpl1, howe⟩ := bind_ok_inv howe
      obtain ⟨len1, hlen1, howe⟩ := bind_ok_inv howe
      obtain rfl := ok_inj howe
      have hat0' : a.owed_start + a.owed_len = ok at0 := by rw [hstart, hlen]; exact hat0
      have hlen1' : a.owed_len + 1#usize = ok len1 := by rw [hlen]; exact hlen1
      rw [hat0', bind_ok, hat1, bind_ok, hpl1, bind_ok, hlen1', bind_ok]
      exact ⟨{ a with owed := back places1, owed_len := len1 }, rfl,
        ⟨rfl, hstart, rfl, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩⟩
    | ResetAck ack =>
      dsimp only at howe ⊢
      obtain ⟨fl, hfl, howe⟩ := bind_ok_inv howe
      obtain ⟨at0, hat0, howe⟩ := bind_ok_inv howe
      obtain ⟨at1, hat1, howe⟩ := bind_ok_inv howe
      obtain ⟨places1, hpl1, howe⟩ := bind_ok_inv howe
      obtain ⟨len1, hlen1, howe⟩ := bind_ok_inv howe
      obtain rfl := ok_inj howe
      have hat0' : a.owed_start + a.owed_len = ok at0 := by rw [hstart, hlen]; exact hat0
      have hlen1' : a.owed_len + 1#usize = ok len1 := by rw [hlen]; exact hlen1
      rw [hfl, bind_ok, hat0', bind_ok, hat1, bind_ok, hpl1, bind_ok, hlen1', bind_ok]
      exact ⟨{ a with owed := back places1, owed_len := len1 }, rfl,
        ⟨rfl, hstart, rfl, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩⟩

/-- Pure Aeneas `TcpRowsEquiv` transfer across an open tick (`closed = false`):
if `tick_row_for_take mem s0 slot eff = ok (false, after)` and `after0` is
`TcpRowsEquiv` to `after` with `current` quiet at `eff`, then any run of
`Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after)`
induces `Tcp.take_general mem s0 net bytes sy ce eff = ok (res, final_s0)` with
`TcpRowsEquiv mem final_s0 final_after`. -/
theorem take_general_obsEq_of_open_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s0 after after0 final_after : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {eff : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {slot : Usize} {res : Arrived}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (hobs : TcpRowsEquiv mem after0 after)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_after0 : ∃ after1, Tcp.tick_row_for_take mem after0 slot eff = ok (false, after1) ∧
      TcpRowsEquiv mem after1 after)
    (htg_after0 : Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after)) :
    ∃ final_s0, Tcp.take_general mem s0 net bytes sy ce eff = ok (res, final_s0) ∧
      TcpRowsEquiv mem final_s0 final_after := by
  obtain ⟨after1, htick1, hobs1⟩ := htick_after0
  have hafter0_clk : Tcp.step_clock mem after0 eff = ok (eff, after0) := by
    have hc0 : after0.clock = eff := hobs.2.2.2.2.2.2.2.2.2.2.2.1.trans hafter_clk
    unfold Tcp.step_clock
    simp [hc0]
  have hfind0 : Tcp.find_for mem after0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) := by
    have hrowsSame : SameRows mem after0.rows after.rows :=
      ⟨hobs.2.2.2.2.2.2.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    exact find_for_congr_ok mem hrowsSame net _ _ hfind_after
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  unfold Tcp.take_general at htg_after0 ⊢
  rw [hafter0_clk, bind_ok] at htg_after0; simp only [uncurry_apply_pair] at htg_after0
  rw [hs0_clk, bind_ok]; simp only [uncurry_apply_pair]
  rw [hdec, bind_ok] at htg_after0 ⊢; dsimp only at htg_after0 ⊢
  rw [hseg, bind_ok, hign, bind_ok] at htg_after0 ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at htg_after0 ⊢
  rcases hmarks with ⟨hs, rfl, rfl⟩ | ⟨e0, hs, rfl⟩
  all_goals simp only [hs, bind_ok, uncurry_apply_pair] at htg_after0 ⊢
  all_goals first
    | (rw [TcpLayerTopHandshakeTakeRow.seg_stamps_none sg hs] at htg_after0 ⊢)
    | (rw [TcpLayerTopHandshakeTakeRow.seg_stamps_some sg _ hs] at htg_after0 ⊢)
  all_goals
    rw [hfind0, bind_ok] at htg_after0; dsimp only at htg_after0
    rw [htick1, bind_ok] at htg_after0
    rw [hfind_s0, bind_ok]; dsimp only
    rw [htick_s0, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at htg_after0 ⊢
    have hobsA : TcpRowsEquiv mem after after1 := tcpRowsEquiv_symm hobs1
    have howed_eq : after.owed = after1.owed := hobsA.1
    have hlen_eq : after.owed_len = after1.owed_len := hobsA.2.2.1
    have hkey_eq : after.key = after1.key := hobsA.2.2.2.1
    obtain ⟨places, hasr, htg_after0⟩ := bind_ok_inv htg_after0
    have hasrA : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref after.owed = ok places := by
      rw [howed_eq]; exact hasr
    rw [hasrA, bind_ok]
    have hbody : ∀ (p_ts : Bool) (e_ts : U32),
        (do
          let (o, row_mut_back) ←
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut after1.rows slot
          let (t, reply, reported, rst_tos, rst_hop, rst_ts_val, relisten) ←
            match o with
            | none =>
              let t1 := row_mut_back none
              ok (t1, arrive.Reply.None, false, 0#u8, none, 0#u32, false)
            | some row =>
              let (st, was_syn_recv) ←
                match row.incarnation.state with
                | conn.State.Closed => ok (conn.State.Closed, false)
                | conn.State.Listen => ok (conn.State.Listen, false)
                | conn.State.SynSent => ok (conn.State.SynSent, false)
                | conn.State.SynReceived => ok (conn.State.SynReceived, true)
                | conn.State.Established => ok (conn.State.Established, false)
                | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                | conn.State.Closing => ok (conn.State.Closing, false)
                | conn.State.LastAck => ok (conn.State.LastAck, false)
                | conn.State.TimeWait => ok (conn.State.TimeWait, false)
              let (r1, row1) ←
                arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  { row with incarnation := { row.incarnation with state := st } }
                  after1.key decoded sg bytes net decoded.fields.source_port
                  decoded.fields.destination_port ce eff
              let (st1, b2) ←
                match row1.incarnation.state with
                | conn.State.Closed => ok (conn.State.Closed, true)
                | conn.State.Listen => ok (conn.State.Listen, true)
                | conn.State.SynSent => ok (conn.State.SynSent, false)
                | conn.State.SynReceived => ok (conn.State.SynReceived, false)
                | conn.State.Established => ok (conn.State.Established, false)
                | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                | conn.State.Closing => ok (conn.State.Closing, false)
                | conn.State.LastAck => ok (conn.State.LastAck, false)
                | conn.State.TimeWait => ok (conn.State.TimeWait, false)
              let (s2, tos, hop, ts_val) ←
                if b2 then ok (row1.settings, 0#u8, none, 0#u32)
                else do
                  let i2 ← conn.Conn.tx_tos
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst
                    row1 0#u64 0#u64 arrive.RST
                  let i3 ← conn.Conn.reset_tsval
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst
                    row1
                  ok (row1.settings, i2, row1.settings.hop_limit, i3)
              let b3 ←
                match st1 with
                | conn.State.Closed => ok false
                | conn.State.Listen => ok true
                | conn.State.SynSent => ok false
                | conn.State.SynReceived => ok false
                | conn.State.Established => ok false
                | conn.State.FinWait1 => ok false
                | conn.State.FinWait2 => ok false
                | conn.State.CloseWait => ok false
                | conn.State.Closing => ok false
                | conn.State.LastAck => ok false
                | conn.State.TimeWait => ok false
              let t1 := row_mut_back (some { row1 with settings := s2 })
              ok (t1, r1, row1.reports.pending, tos, hop, ts_val, was_syn_recv && b3)
          let self3 ←
            if relisten then do
              let (_, self4) ← Tcp.settle_listen mem { after1 with rows := t } slot
              ok self4
            else ok { after1 with rows := t }
          let self4 ←
            if reported then ok { self3 with reports_owed := true }
            else ok self3
          let b2 ←
            match reply with
            | arrive.Reply.None => ok true
            | arrive.Reply.Reset _ => ok false
            | arrive.Reply.ResetAck _ => ok false
          if b2 then ok (Arrived.Row slot, self4)
          else do
            let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
            let self5 ← Tcp.owe_with_ts mem self4 ends reply rst_tos rst_hop p_ts rst_ts_val e_ts
            ok (Arrived.Row slot, self5)) = ok (res, final_after) →
        ∃ final_s0,
          (do
            let (o, row_mut_back) ←
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut after.rows slot
            let (t, reply, reported, rst_tos, rst_hop, rst_ts_val, relisten) ←
              match o with
              | none =>
                let t1 := row_mut_back none
                ok (t1, arrive.Reply.None, false, 0#u8, none, 0#u32, false)
              | some row =>
                let (st, was_syn_recv) ←
                  match row.incarnation.state with
                  | conn.State.Closed => ok (conn.State.Closed, false)
                  | conn.State.Listen => ok (conn.State.Listen, false)
                  | conn.State.SynSent => ok (conn.State.SynSent, false)
                  | conn.State.SynReceived => ok (conn.State.SynReceived, true)
                  | conn.State.Established => ok (conn.State.Established, false)
                  | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                  | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                  | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                  | conn.State.Closing => ok (conn.State.Closing, false)
                  | conn.State.LastAck => ok (conn.State.LastAck, false)
                  | conn.State.TimeWait => ok (conn.State.TimeWait, false)
                let (r1, row1) ←
                  arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst
                    { row with incarnation := { row.incarnation with state := st } }
                    after.key decoded sg bytes net decoded.fields.source_port
                    decoded.fields.destination_port ce eff
                let (st1, b2) ←
                  match row1.incarnation.state with
                  | conn.State.Closed => ok (conn.State.Closed, true)
                  | conn.State.Listen => ok (conn.State.Listen, true)
                  | conn.State.SynSent => ok (conn.State.SynSent, false)
                  | conn.State.SynReceived => ok (conn.State.SynReceived, false)
                  | conn.State.Established => ok (conn.State.Established, false)
                  | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                  | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                  | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                  | conn.State.Closing => ok (conn.State.Closing, false)
                  | conn.State.LastAck => ok (conn.State.LastAck, false)
                  | conn.State.TimeWait => ok (conn.State.TimeWait, false)
                let (s2, tos, hop, ts_val) ←
                  if b2 then ok (row1.settings, 0#u8, none, 0#u32)
                  else do
                    let i2 ← conn.Conn.tx_tos
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst
                      row1 0#u64 0#u64 arrive.RST
                    let i3 ← conn.Conn.reset_tsval
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst
                      row1
                    ok (row1.settings, i2, row1.settings.hop_limit, i3)
                let b3 ←
                  match st1 with
                  | conn.State.Closed => ok false
                  | conn.State.Listen => ok true
                  | conn.State.SynSent => ok false
                  | conn.State.SynReceived => ok false
                  | conn.State.Established => ok false
                  | conn.State.FinWait1 => ok false
                  | conn.State.FinWait2 => ok false
                  | conn.State.CloseWait => ok false
                  | conn.State.Closing => ok false
                  | conn.State.LastAck => ok false
                  | conn.State.TimeWait => ok false
                let t1 := row_mut_back (some { row1 with settings := s2 })
                ok (t1, r1, row1.reports.pending, tos, hop, ts_val, was_syn_recv && b3)
            let self3 ←
              if relisten then do
                let (_, self4) ← Tcp.settle_listen mem { after with rows := t } slot
                ok self4
              else ok { after with rows := t }
            let self4 ←
              if reported then ok { self3 with reports_owed := true }
              else ok self3
            let b2 ←
              match reply with
              | arrive.Reply.None => ok true
              | arrive.Reply.Reset _ => ok false
              | arrive.Reply.ResetAck _ => ok false
            if b2 then ok (Arrived.Row slot, self4)
            else do
              let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
              let self5 ← Tcp.owe_with_ts mem self4 ends reply rst_tos rst_hop p_ts rst_ts_val e_ts
              ok (Arrived.Row slot, self5)) = ok (res, final_s0) ∧
          TcpRowsEquiv mem final_s0 final_after := by
      intro p_ts e_ts hrun1
      obtain ⟨⟨o1, back1⟩, hmut1, hrun1⟩ := bind_ok_inv hrun1
      simp only [uncurry_apply_pair] at hrun1
      obtain ⟨oA, backA, hrdA, hmutA⟩ := laws.rows.1 after.rows slot
      have hoEq : oA = o1 := by
        obtain ⟨o1', _, hrd1, hmut1'⟩ := laws.rows.1 after1.rows slot
        rw [hmut1] at hmut1'
        have h1 : o1' = o1 := (Prod.mk.inj (ok_inj hmut1')).1.symm
        have h2 := hobsA.2.2.2.2.2.2.2.2.2.2.2.2.2 slot
        rw [hrdA, hrd1, h1] at h2
        exact ok_inj h2
      subst hoEq
      rw [hmutA, bind_ok]; simp only [uncurry_apply_pair]
      have hfinish : ∀ {tA t1 : Rw} {reply : arrive.Reply} {reported : Bool}
          {rst_tos : U8} {rst_hop : Option U8} {rst_ts_val : U32} {relisten : Bool},
          TcpRowsEquiv mem { after with rows := tA } { after1 with rows := t1 } →
          (do
            let self3 ←
              if relisten then do
                let (_, self4) ← Tcp.settle_listen mem { after1 with rows := t1 } slot
                ok self4
              else ok { after1 with rows := t1 }
            let self4 ←
              if reported then ok { self3 with reports_owed := true }
              else ok self3
            let b2 ←
              match reply with
              | arrive.Reply.None => ok true
              | arrive.Reply.Reset _ => ok false
              | arrive.Reply.ResetAck _ => ok false
            if b2 then ok (Arrived.Row slot, self4)
            else do
              let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
              let self5 ← Tcp.owe_with_ts mem self4 ends reply rst_tos rst_hop p_ts rst_ts_val e_ts
              ok (Arrived.Row slot, self5)) = ok (res, final_after) →
          ∃ final_s0 : Tcp M Bf Rn Rw Ow,
            (do
              let self3 ←
                if relisten then do
                  let (_, self4) ← Tcp.settle_listen mem { after with rows := tA } slot
                  ok self4
                else ok { after with rows := tA }
              let self4 ←
                if reported then ok { self3 with reports_owed := true }
                else ok self3
              let b2 ←
                match reply with
                | arrive.Reply.None => ok true
                | arrive.Reply.Reset _ => ok false
                | arrive.Reply.ResetAck _ => ok false
              if b2 then ok (Arrived.Row slot, self4)
              else do
                let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
                let self5 ← Tcp.owe_with_ts mem self4 ends reply rst_tos rst_hop p_ts rst_ts_val e_ts
                ok (Arrived.Row slot, self5)) = ok (res, final_s0) ∧
            TcpRowsEquiv mem final_s0 final_after := by
        intro tA t1 reply reported rst_tos rst_hop rst_ts_val relisten hobsT htail
        obtain ⟨self3_1, hself3_1, htail⟩ := bind_ok_inv htail
        obtain ⟨self3_A, hself3_A, hobs3⟩ :
            ∃ self3_A, (if relisten then do
                let (_, self4) ← Tcp.settle_listen mem { after with rows := tA } slot
                ok self4
              else ok { after with rows := tA }) = ok self3_A ∧ TcpRowsEquiv mem self3_A self3_1 := by
          cases relisten with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself3_1 ⊢
            obtain rfl := ok_inj hself3_1
            exact ⟨{ after with rows := tA }, rfl, hobsT⟩
          | true =>
            simp only [↓reduceIte] at hself3_1 ⊢
            obtain ⟨⟨cl, s4_1⟩, hset1, hok4⟩ := bind_ok_inv hself3_1
            simp only [uncurry_apply_pair] at hok4
            obtain rfl := ok_inj hok4
            obtain ⟨s4_A, hsetA, hobs4⟩ := settle_listen_equiv laws hobsT hset1
            exact ⟨s4_A, by rw [hsetA, bind_ok]; rfl, hobs4⟩
        rw [hself3_A, bind_ok]
        obtain ⟨self4_1, hself4_1, htail⟩ := bind_ok_inv htail
        obtain ⟨self4_A, hself4_A, hobs4⟩ :
            ∃ self4_A, (if reported then ok { self3_A with reports_owed := true } else ok self3_A) =
                ok self4_A ∧ TcpRowsEquiv mem self4_A self4_1 := by
          cases reported with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself4_1 ⊢
            obtain rfl := ok_inj hself4_1
            exact ⟨self3_A, rfl, hobs3⟩
          | true =>
            simp only [↓reduceIte] at hself4_1 ⊢
            obtain rfl := ok_inj hself4_1
            exact ⟨{ self3_A with reports_owed := true }, rfl,
              ⟨hobs3.1, hobs3.2.1, hobs3.2.2.1, hobs3.2.2.2.1, hobs3.2.2.2.2.1, hobs3.2.2.2.2.2.1,
               hobs3.2.2.2.2.2.2.1, rfl, hobs3.2.2.2.2.2.2.2.2.1, hobs3.2.2.2.2.2.2.2.2.2.1,
               hobs3.2.2.2.2.2.2.2.2.2.2.1, hobs3.2.2.2.2.2.2.2.2.2.2.2.1,
               hobs3.2.2.2.2.2.2.2.2.2.2.2.2.1, hobs3.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
        rw [hself4_A, bind_ok]
        cases reply with
        | None =>
          simp only [bind_ok, ↓reduceIte] at htail ⊢
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htail)
          exact ⟨self4_A, rfl, hobs4⟩
        | Reset seq =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at htail ⊢
          obtain ⟨ends, hends, htail⟩ := bind_ok_inv htail
          obtain ⟨s5_1, howe1, htail⟩ := bind_ok_inv htail
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htail)
          obtain ⟨s5_A, howeA, hobs5⟩ := owe_with_ts_equiv hobs4 ends (.Reset seq) rst_tos rst_hop p_ts rst_ts_val e_ts howe1
          exact ⟨s5_A, by rw [hends, bind_ok, howeA, bind_ok], hobs5⟩
        | ResetAck ack =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at htail ⊢
          obtain ⟨ends, hends, htail⟩ := bind_ok_inv htail
          obtain ⟨s5_1, howe1, htail⟩ := bind_ok_inv htail
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htail)
          obtain ⟨s5_A, howeA, hobs5⟩ := owe_with_ts_equiv hobs4 ends (.ResetAck ack) rst_tos rst_hop p_ts rst_ts_val e_ts howe1
          exact ⟨s5_A, by rw [hends, bind_ok, howeA, bind_ok], hobs5⟩
      cases oA with
      | none =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
        have hba : backA none = after.rows := laws.rows.2.2.2 after.rows slot backA hmutA
        have hb1 : back1 none = after1.rows := laws.rows.2.2.2 after1.rows slot back1 hmut1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrun1)
        refine ⟨{ after with rows := backA none }, rfl, ?_⟩
        rw [hba, hb1]; exact hobsA
      | some row =>
        dsimp only at hrun1 ⊢
        obtain ⟨⟨t1_out, r1_out, rep1_out, tos1_out, hop1_out, ts1_out, relis1_out⟩, hmatch1, hrun1⟩ :=
          bind_ok_inv hrun1
        simp only [uncurry_apply_pair] at hrun1
        obtain ⟨⟨st, was_sr⟩, hst, hmatch1⟩ := bind_ok_inv hmatch1
        simp only [uncurry_apply_pair] at hmatch1
        obtain ⟨⟨r1, row1⟩, harr, hmatch1⟩ := bind_ok_inv hmatch1
        simp only [uncurry_apply_pair] at hmatch1
        obtain ⟨⟨st1, b2⟩, hst1, hmatch1⟩ := bind_ok_inv hmatch1
        simp only [uncurry_apply_pair] at hmatch1
        obtain ⟨⟨s2, tos, hop, tsv⟩, hs2, hmatch1⟩ := bind_ok_inv hmatch1
        simp only [uncurry_apply_pair] at hmatch1
        obtain ⟨b3, hb3, hmatch1⟩ := bind_ok_inv hmatch1
        have h0 := ok_inj hmatch1
        simp only [Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h0
        have hmatchA : (do
            let (st, was_syn_recv) ←
              match row.incarnation.state with
              | conn.State.Closed => ok (conn.State.Closed, false)
              | conn.State.Listen => ok (conn.State.Listen, false)
              | conn.State.SynSent => ok (conn.State.SynSent, false)
              | conn.State.SynReceived => ok (conn.State.SynReceived, true)
              | conn.State.Established => ok (conn.State.Established, false)
              | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
              | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
              | conn.State.CloseWait => ok (conn.State.CloseWait, false)
              | conn.State.Closing => ok (conn.State.Closing, false)
              | conn.State.LastAck => ok (conn.State.LastAck, false)
              | conn.State.TimeWait => ok (conn.State.TimeWait, false)
            let (r1, row1) ←
              arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                { row with incarnation := { row.incarnation with state := st } }
                after.key decoded sg bytes net decoded.fields.source_port
                decoded.fields.destination_port ce eff
            let (st1, b2) ←
              match row1.incarnation.state with
              | conn.State.Closed => ok (conn.State.Closed, true)
              | conn.State.Listen => ok (conn.State.Listen, true)
              | conn.State.SynSent => ok (conn.State.SynSent, false)
              | conn.State.SynReceived => ok (conn.State.SynReceived, false)
              | conn.State.Established => ok (conn.State.Established, false)
              | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
              | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
              | conn.State.CloseWait => ok (conn.State.CloseWait, false)
              | conn.State.Closing => ok (conn.State.Closing, false)
              | conn.State.LastAck => ok (conn.State.LastAck, false)
              | conn.State.TimeWait => ok (conn.State.TimeWait, false)
            let (s2, tos, hop, ts_val) ←
              if b2 then ok (row1.settings, 0#u8, none, 0#u32)
              else do
                let i2 ← conn.Conn.tx_tos
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row1 0#u64 0#u64 arrive.RST
                let i3 ← conn.Conn.reset_tsval
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row1
                ok (row1.settings, i2, row1.settings.hop_limit, i3)
            let b3 ←
              match st1 with
              | conn.State.Closed => ok false
              | conn.State.Listen => ok true
              | conn.State.SynSent => ok false
              | conn.State.SynReceived => ok false
              | conn.State.Established => ok false
              | conn.State.FinWait1 => ok false
              | conn.State.FinWait2 => ok false
              | conn.State.CloseWait => ok false
              | conn.State.Closing => ok false
              | conn.State.LastAck => ok false
              | conn.State.TimeWait => ok false
            let t1 := backA (some { row1 with settings := s2 })
            ok (t1, r1, row1.reports.pending, tos, hop, ts_val, was_syn_recv && b3)) =
            ok (backA (some { row1 with settings := s2 }), r1, row1.reports.pending, tos, hop, tsv,
              was_sr && b3) := by
          rw [hst, bind_ok]; simp only [uncurry_apply_pair]
          rw [hkey_eq, harr, bind_ok]; simp only [uncurry_apply_pair]
          rw [hst1, bind_ok]; simp only [uncurry_apply_pair]
          rw [hs2, bind_ok]; simp only [uncurry_apply_pair]
          rw [hb3, bind_ok]
        rw [hmatchA, bind_ok]; simp only [uncurry_apply_pair]
        obtain ⟨hcA, hrA⟩ := laws.rows.2.1 after.rows slot row backA hmutA { row1 with settings := s2 }
        obtain ⟨hc1, hr1⟩ := laws.rows.2.1 after1.rows slot row back1 hmut1 { row1 with settings := s2 }
        refine hfinish ?_ hrun1
        refine tcpRowsEquiv_with_rows hobsA (hcA.trans (hobsA.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hc1.symm)) fun j => ?_
        rw [hrA j, hr1 j]; split
        · rfl
        · exact hobsA.2.2.2.2.2.2.2.2.2.2.2.2.2 j
    have hfull_iff : after.owed_len = Slice.len places ↔ after1.owed_len = Slice.len places := by rw [hlen_eq]
    by_cases hfull : after1.owed_len = Slice.len places
    · have hfullA : after.owed_len = Slice.len places := hfull_iff.mpr hfull
      simp only [eq_true hfull, ↓reduceIte] at htg_after0
      simp only [eq_true hfullA, ↓reduceIte]
      rw [row_would_owe_reset_equiv hobsA slot sg]
      obtain ⟨wr, hwr, htg_after0⟩ := bind_ok_inv htg_after0
      rw [hwr, bind_ok]
      cases wr with
      | true =>
        simp only [↓reduceIte] at htg_after0 ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htg_after0)
        exact ⟨after, rfl, hobsA⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at htg_after0 ⊢
        rw [listen_syn_would_owe_reset_equiv hobsA slot sg decoded.options.mss]
        obtain ⟨ow, how, htg_after0⟩ := bind_ok_inv htg_after0
        rw [how, bind_ok]
        cases ow with
        | true =>
          simp only [↓reduceIte] at htg_after0 ⊢
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htg_after0)
          exact ⟨after, rfl, hobsA⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at htg_after0 ⊢
          exact hbody _ _ htg_after0
    · have hfullA : after.owed_len ≠ Slice.len places := mt hfull_iff.mp hfull
      simp only [eq_false hfull, ↓reduceIte] at htg_after0
      simp only [eq_false hfullA, ↓reduceIte]
      exact hbody _ _ htg_after0

/-- Invert `(tcpTakes mem).arrive` on a decoded unicast transport segment
targeting a non-`Established` row to recover `a = .Done` and `Tcp.take_general`. -/
theorem arrive_take_unicast_inv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {after final_after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h : List LayerEv}
    {eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn} {a : fictionet_core.layer.Arrival Ab Rf}
    (hRel : TcpTopRel mem laws config key after l' h)
    (hclk : after.clock = eff)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hfind : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem after slot current) (hnotEst : current.state ≠ .Established)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (harr : (tcpTakes mem).arrive after eff (.Upward (.Transport proto dg)) = ok (a, final_after)) :
    a = .Done ∧ ∃ res after0, TcpRowsEquiv mem after0 after ∧
      Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after) := by
  obtain ⟨facts, addressGroup⟩ := Bool.or_eq_false_iff.mp hunicast
  obtain ⟨directed, _⟩ := Bool.or_eq_false_iff.mp facts
  have link : dg.link = .Unicast := by cases hl : dg.link <;> simp [hl] at hunicast ⊢
  have readSource : (if dg.source_directed_broadcast || dg.source_anycast
      then ok Syns.Ignored else ok Syns.Taken) = ok sy := by
    rw [TcpLayerHost.syns_of_eq dg, link, directed] at hsy
    by_cases invalid : (dg.source_directed_broadcast || dg.source_anycast) = true <;>
      simpa [invalid] using hsy
  have same : { dg with link := .Unicast } = dg := by rw [← link]
  have htake_eq :
      (tcpTakes mem).arrive after eff (.Upward (.Transport proto dg)) =
        ((if ce then Tcp.take_with_ce mem after net bytes sy true eff
          else Tcp.take mem after net bytes sy eff) >>= fun p => ok (.Done, p.2)) := by
    change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem after eff (.Upward (.Transport proto dg)) = _
    simp only [Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive]
    rw [TcpLayerHost.transport_network_readback dg src dst net haddr hnet]
    split
    · exfalso
      rename_i hlg
      split at hlg
      · rename_i ht; cases net <;> exact Bool.noConfusion (ht.symm.trans addressGroup)
      · cases hlg
    · rename_i net1 hlg
      split at hlg
      · cases hlg
      · obtain rfl := Option.some.inj hlg
        rw [link]; dsimp only
        rw [bind_ok, uncurry_apply_pair]
        rw [same, directed]
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
        rw [readSource, bind_ok, hce, bind_ok]
        cases ce with
        | true =>
          simp only [↓reduceIte]
          rw [hbytes, bind_ok]
          congr 1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hbytes, bind_ok]
          congr 1
  have htake : a = .Done ∧ ∃ res,
      (if ce then Tcp.take_with_ce mem after net bytes sy true eff
       else Tcp.take mem after net bytes sy eff) = ok (res, final_after) := by
    rw [htake_eq] at harr
    obtain ⟨⟨r, s'⟩, htk, hok⟩ := bind_ok_inv harr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hok)
    exact ⟨rfl, r, htk⟩
  obtain ⟨ha, res, htk⟩ := htake
  obtain ⟨eff', after0, hstep', heq0, htg_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 eff net bytes sy ce decoded seg hRel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj
        obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        exact hnotEst)
      hrec_raw hseg_hdr
  have hstep_self : Tcp.step_clock mem after eff = ok (eff, after) := by
    unfold Tcp.step_clock; simp [hclk]
  rw [hstep_self] at hstep'
  obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hstep')
  have hclkEq : ({ after with clock := eff } : Tcp M Bf Rn Rw Ow) = after := by
    have hclk' : after.clock = eff := hclk
    cases after; simp only [Tcp.mk.injEq, true_and, and_true]; exact hclk'.symm
  rw [hclkEq] at heq0
  rw [htg_eq] at htk
  exact ⟨ha, res, after0, heq0, htk⟩

/-- Quiet-row `tick_row_for_take` lemma for `after0` when `current` is quiet
at `eff` (`¬ (wake ≤ eff ∧ wake < FAR)` and `¬ (eff = FAR ∧ tw_at_far = true)`). -/
theorem tick_row_for_take_quiet_of_open {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {after after0 : Tcp M Bf Rn Rw Ow} {slot : Usize} {current : conn.Conn Bf Rn} {eff : U64}
    (hobs : TcpRowsEquiv mem after0 after)
    (hslot : SlotSome mem after slot current)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hneClosed : current.state ≠ .Closed)
    (hrep : current.reports.pending = true → after.reports_owed = true)
    (hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true) :
    ∃ after1, Tcp.tick_row_for_take mem after0 slot eff = ok (false, after1) ∧
      TcpRowsEquiv mem after1 after := by
  obtain ⟨ho, hos, hol, hk, ht, hp, hb, hre, hae, hdm, hda, hclk, hcnt0, hrow0⟩ := hobs
  obtain ⟨_, _, _, hread⟩ := hslot
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 after0.rows slot
  have hread0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after0.rows slot = ok (some current) :=
    (hrow0 slot).trans hread
  rw [hread0] at hrd
  obtain rfl := ok_inj hrd
  have hrun : TcpLayerTopTimersTickTake.TickRun
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      current eff current := by
    unfold TcpLayerTopTimersTickTake.TickRun
    have hnot : ¬ ((current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :=
      fun h0 => h0.elim hnotWake hnotFar
    simp only [hnot, ↓reduceIte]
    have hlt : ¬ eff > current.now := by rw [hnow]; exact Nat.lt_irrefl _
    simp only [hlt, ↓reduceIte]
  have hback : TcpLayerTopTimersTickTake.backToListen current.state current.state = false := by
    unfold TcpLayerTopTimersTickTake.backToListen
    cases current.state <;> rfl
  have hcl : TcpLayerTopTimersTickTake.stateClosed current.state = false := by
    cases hst : current.state <;> simp only [TcpLayerTopTimersTickTake.stateClosed]
    exact absurd hst hneClosed
  have htk := TcpLayerTopTimersTickTake.tick_row_for_take_spec mem after0 slot eff current current back hmut hrun
  simp only [hback, Bool.false_eq_true, ↓reduceIte, hcl] at htk
  refine ⟨TcpLayerTopTimersTickTake.raiseFlags current { after0 with rows := back (some current) },
    htk, ?_⟩
  obtain ⟨hcnt, hrow⟩ := laws.rows.2.1 after0.rows slot current back hmut current
  have hrep0 : (current.reports.pending || after0.reports_owed) = after.reports_owed := by
    rw [hre]
    cases hp : current.reports.pending
    · rfl
    · rw [hrep hp]; rfl
  have hadv0 : (current.retrans.negative_advice_owed || after0.advice_owed) = after.advice_owed := by
    rw [hae]
    cases ha : current.retrans.negative_advice_owed
    · rfl
    · rw [hadv ha]; rfl
  refine ⟨ho, hos, hol, hk, ht, hp, hb, hrep0, hadv0, hdm, hda, hclk, hcnt.trans hcnt0, fun j => ?_⟩
  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some current)) j = _
  rw [hrow j]
  split
  · rename_i heq; subst heq; exact hread.symm
  · exact hrow0 j

/-! ## Section 3: Universal open-tick lifters (`TakenArriveObl` and `0 < owed_len`) -/

/-- Lift a `TakenArriveObl` on the open-ticked host `after` (at `eff`, log `l ++ events`)
back to `ArriveObl` on `s` (at `now`, log `l`). -/
theorem arriveObl_of_open_tick_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (htaken : TakenArriveObl mem laws config key after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨final_after, suffix, harr_after, hRel_final, hAt_suf, hOT_suf⟩ := htaken
  obtain ⟨_, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp
    cases hro : after.reports_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after
      rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha
    cases hao : after.advice_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after
      rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hRel_s := tcpTopRel_of_rowsEquiv hobs_final hRel_final
  have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
  rw [hclkAfter] at hAt_suf hOT_suf
  exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
    harr_s (by simpa only [answer] using hRel_s) hAt_suf hOT_suf

/-- When `0 < s.owed_len.val`, lift ANY `ArriveObl` (both `Taken` and `Offered`)
on the open-ticked host `after` back to `ArriveObl` on `s` when control-only
classification for a refused segment carries back to the original log. -/
theorem arriveObl_of_open_tick_owed_pos {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (howed_pos : 0 < s.owed_len.val)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (hcontrol :
      (tcpHostForm config.receive_bytes key).controlOnly (l ++ events)
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hobl : ArriveObl mem laws config key after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨a, final_after, harr_after, _, hbranch⟩ := hobl
  obtain ⟨rfl, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp
    cases hro : after.reports_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after
      rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha
    cases hao : after.advice_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after
      rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
  rcases hbranch with ⟨suffix, hRel_final, hAt_suf, hOT_suf, _, _⟩ | ⟨_, _, hctrl, suffix, hRel_off, hAt_off, hOT_off⟩
  · have hRel_s' := tcpTopRel_of_rowsEquiv hobs_final hRel_final
    rw [hclkAfter] at hAt_suf hOT_suf
    exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
      harr_s (by simpa only [answer] using hRel_s') hAt_suf hOT_suf
  · have hRel_s' := tcpTopRel_of_rowsEquiv hobs_final hRel_off
    rw [hclkAfter] at hAt_off hOT_off
    refine ⟨.Done, final_s0, harr_s, trivial, Or.inr ⟨rfl, hprep howed_pos, hcontrol hctrl,
      events ++ suffix, by simpa only [← List.append_assoc] using hRel_s', ?_, ?_⟩⟩
    · rw [← heff_clk]
      intro ev hev t ht
      rcases List.mem_append.mp hev with h1 | h2
      · exact hAt_tick ev h1 t ht
      · exact hAt_off ev h2 t ht
    · rw [← heff_clk]
      intro hrec
      simpa only [List.append_assoc] using hOT_off (hOT_tick hrec)

/-! ## Section 4: Six-branch Phase 4 due-tick dispatch for sent `SYN-RECEIVED` rows -/

/-- Outcome of `tick_row_for_take` on a due sent `SYN-RECEIVED` row at `eff`. -/
inductive SynRecvDueTickOutcome {Bf Rn : Type} (row : conn.Conn Bf Rn) (eff : U64) :
    Bool → conn.Conn Bf Rn → Prop where
  | closed (current : conn.Conn Bf Rn) (hst : current.state = .Closed) :
      SynRecvDueTickOutcome row eff true current
  | listen (current : conn.Conn Bf Rn)
      (hst : current.state = .Listen)
      (hnow : current.now = eff)
      (hwake : current.timers.wake = seq.FAR)
      (hport : current.ends.local_port = row.ends.local_port)
      (hbound : current.bound = row.bound)
      (hpassive : row.opened = conn.Opened.Passive)
      (hnotTw : row.reopen.from_tw = false) :
      SynRecvDueTickOutcome row eff false current
  | timeWait (current : conn.Conn Bf Rn)
      (hst : current.state = .TimeWait)
      (hnow : current.now = eff)
      (hnotTw : TcpLayerTopCloseSpec.isTimeWaitDue current eff = false)
      (hrtoFar : current.incarnation.timers.retransmit = seq.FAR)
      (hutFar : current.user_timeout_at = seq.FAR)
      (hends : current.ends = row.ends)
      (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
      (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :
      SynRecvDueTickOutcome row eff false current
  | synRecv (current : conn.Conn Bf Rn)
      (hst : current.state = .SynReceived)
      (hnow : current.now = eff)
      (hsent : current.send.iss.val < current.send.max.val)
      (hends : current.ends = row.ends)
      (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake < seq.FAR))
      (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :
      SynRecvDueTickOutcome row eff false current

private theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.now = now := by
  rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

private theorem idleKept_user_timeout_at {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hout : row.send.una.val < row.send.max.val)
    (hUtExact : row.idle = conn.Idle.On → row.user_timeout_at.val = userTimeoutDeadline row)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.user_timeout_at = row.user_timeout_at := by
  rcases hk with rfl | ⟨hon, r1, ka, ut, it, wt, hr1, rfl, _, hut, _⟩
  · rfl
  · apply UScalar.eq_of_val_eq
    change ut.val = row.user_timeout_at.val
    rw [hut, hUtExact hon]
    rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> simp only [userTimeoutDeadline, hout, ↓reduceIte]

private theorem r1Marked_now {B E : Type} {rowI rowR1 : conn.Conn B E} {now : U64}
    (hm : TcpLayerTopTimersTickReturnRun.R1Marked rowI rowR1 now) :
    rowR1.now = rowI.now := by
  by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit rowI now
  · rw [hm.1 h1]
  · rw [hm.2 h1]

private theorem r1Marked_bound {B E : Type} {rowI rowR1 : conn.Conn B E} {now : U64}
    (hm : TcpLayerTopTimersTickReturnRun.R1Marked rowI rowR1 now) :
    rowR1.bound = rowI.bound := by
  by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit rowI now
  · rw [hm.1 h1]
  · rw [hm.2 h1]

private theorem runPre_of_slotInv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize} {row : conn.Conn Bf Rn}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (hft : HasFourTuple row.state) :
    TcpLayerTopTimersTickReturnRun.RunPre row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := hinv.slot_wf
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4⟩ := hinv.idle_deadlines_exact
  exact
    { iss := fun _ => a2
      una := Nat.le_trans a3 a4
      diff := a6
      mss := a26.1
      cfg := hinv.rtt_min_floor.2
      valid := a17
      bounded := a18
      rto_lo := a19
      rto_hi := a20
      idle_exact := ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩ }

private theorem synRecv_idle_not_due_after {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row row1 : conn.Conn Bf Rn} {eff : U64}
    (nb' : NotBeforeInv mem laws s' cs' l')
    (slot' : SlotSome mem s' slot row1)
    (hsr1 : row1.state = .SynReceived)
    (hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff)
    (hut_eq : row1.user_timeout_at = row.user_timeout_at) :
    row1.timers.idle = seq.FAR ∨ eff.val < row1.timers.idle.val := by
  obtain ⟨e1, _, e3, e4⟩ := nb'.idle_deadlines_exact slot row1 slot'
  have hut : row1.user_timeout_at = seq.FAR ∨ eff.val < row1.user_timeout_at.val := by
    rw [hut_eq]; exact far_or_gt_of_not_due hnoIdle.1
  cases hi : row1.idle with
  | Off =>
    have hka := (e3 hi).1
    have hutF := (e3 hi).2.1
    left
    apply UScalar.eq_of_val_eq
    rw [e1, hka, hutF, Nat.min_self]
  | On =>
    have hka : row1.keep_alive_at.val = seq.FAR.val := by
      rw [(e4 hi).1]; unfold keepAliveDeadline; simp [hsr1]
    rcases hut with hutF | hutGt
    · left
      apply UScalar.eq_of_val_eq
      rw [e1, hka, hutF, Nat.min_self]
    · right
      have hfar := TcpLayerTopTimersTickRow.u64_val_le_far row1.user_timeout_at
      rw [e1, hka, Nat.min_eq_right hfar]
      exact hutGt

/-- Dispatch the six reachable branches of `Tcp.tick_row_for_take` on a
clock-stepped host `s0` holding a sent `SYN-RECEIVED` row with a due timer at
`eff = s0.clock` (`TickRecordInputsCs` form). Never touches `TickDeferredReceipt` or `TickEcnRelease`. -/
theorem synRecv_arrival_due_tick_cs {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row eff) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInv mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val ∧
      SynRecvDueTickOutcome row eff closed current := by
  subst hclk
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have houtstanding : row.send.una.val < row.send.max.val := by rw [hunaEq]; exact hsent
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hsr] at this; cases this
  obtain ⟨row1, back, closed, after, hrun0, hmut, htick, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  by_cases hidle : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock
  · -- Branch 1: idle / user-timeout close (`closed = true`).
    obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', _, onTime'⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        hR hRows hNB hDue hRel rfl hslot (Or.inr ⟨⟨hwake.1, hwake.2⟩, hnotTw, hidle⟩) htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
    obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_idle_rel_with_timing
        hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ hnotTw hidle
    have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
      rw [hrow1Cl, hsr]; rfl
    have hcl_true : closed = true := by
      rw [(hdirect hnoLis).1, hrow1Cl]; rfl
    have hstClosed : cur.state = .Closed := closedIff.mp hcl_true
    subst hcl_true
    exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, kept, reads', rows',
      nb', due', atNow, onTime', .closed cur hstClosed⟩
  · have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
      ⟨fun x => hidle (Or.inl x), fun x => hidle (Or.inr x)⟩
    by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases hr2 : TcpLayerTopTimersTickRtoShape.RtoR2Hit row s0.clock
      · have hretDue : TcpLayerTopTimersTickReturnRun.ReturnDue row s0.clock :=
          ⟨hsr, ⟨hwake.1, hwake.2⟩, hnoIdle, hret, houtstanding, hr2⟩
        by_cases hsaved : row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true
        · -- Branch 2: R2 return to TIME-WAIT (keeps `.TimeWait` or closes immediately).
          obtain ⟨out, events, kept, atNow, _, _, cs', reads', rows', nb', due', _, onTime'⟩ :=
            TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_with_timing
              hRel hR hRows hNB hDue rfl hslot ⟨hretDue, hsaved⟩ (hinputs.2.1 hft houtstanding hr2).1 htick
          obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
          have hp := fun hft' hsyn => TcpLayerTopTimersTickReturnOut.syn_probe_not_answered hRel hslot hft' hsyn
          obtain ⟨_, _, _, _, _, hends, hstCases, hslot1, _, _, _⟩ :=
            TcpLayerTopTimersTickReturnTwRel.tick_return_tw_rel_with_timing
              hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hretDue, hsaved⟩ htick (hinputs.2.1 hft houtstanding hr2).1 hp
          obtain rfl := slot_row_eq hslot1 currentSlot
          rcases hstCases with htw | hcl
          · have hclosedF : closed = false := by
              cases closed with
              | false => rfl
              | true => have := closedIff.mp rfl; rw [htw] at this; cases this
            subst hclosedF
            obtain ⟨rowI, rowR1, self1, hk, hmark, hres, hclIfDue, hkeepIfNotDue⟩ :=
              TcpLayerTopTimersTickReturnRun.tick_return_tw_run
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                row row1 s0.clock hle_now hpre ⟨hretDue, hsaved⟩ hrun0
            have hnotTwSelf : ¬ TcpLayerTopTimersTickReturnRun.TwDue self1 s0.clock := by
              intro hdueSelf
              have hclRun := hclIfDue hdueSelf
              obtain ⟨_, r', _, hcl', hr', _, _, _, _⟩ :=
                TcpLayerTopTimersTickRow.close_row_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
              have hr1eq : row1 = r' := ok_inj (hclRun.symm.trans hcl')
              rw [hr1eq, hr'] at htw; cases htw
            have hrow1EqSelf : row1 = self1 := hkeepIfNotDue hnotTwSelf
            obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp hsaved.2
            have hpresR1 : rowR1.reopen.saved = some sv := by
              rw [TcpLayerTopTimersTickReturnRun.marked_restore_saved hk hmark]; exact hsv
            obtain ⟨mask, hactual, _⟩ :=
              TcpLayerTopTimersTickRto.restore_time_wait_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                rowR1 sv hpresR1
            have hselfEq : self1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
                incarnation.cold_mask := mask, changed := true } := ok_inj (hres.symm.trans hactual)
            have hrow1Eq : row1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
                incarnation.cold_mask := mask, changed := true } := hrow1EqSelf.trans hselfEq
            have hnowEq : row1.now = s0.clock := by
              rw [hrow1Eq]; change rowR1.now = s0.clock
              rw [r1Marked_now hmark, idleKept_now hk]
            have hrtoFar : row1.incarnation.timers.retransmit = seq.FAR := by
              rw [hrow1Eq]; simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE]
            have hutFar : row1.user_timeout_at = seq.FAR := by
              rw [hrow1Eq]; simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow]
            have hnotTwRow1 : ¬ TcpLayerTopTimersTickReturnRun.TwDue row1 s0.clock := by
              rw [hrow1EqSelf]; exact hnotTwSelf
            have hnotTwDue : TcpLayerTopCloseSpec.isTimeWaitDue row1 s0.clock = false := by
              by_contra hne
              have ht : TcpLayerTopCloseSpec.isTimeWaitDue row1 s0.clock = true := by
                cases h0 : TcpLayerTopCloseSpec.isTimeWaitDue row1 s0.clock <;> simp_all
              obtain ⟨hst', hcond⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row1 s0.clock).mp ht
              exact hnotTwRow1 ⟨hst', hcond.imp (fun f => ⟨f.2, f.1⟩) id⟩
            have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) :=
              fun hf => hnotTwRow1 ⟨htw, Or.inr hf⟩
            have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧
                row1.timers.wake.val < seq.FAR.val) := by
              intro hw
              have hwkEq : row1.timers.wake = row1.timers.time_wait := by
                rw [hrow1Eq]; simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow]
              rw [hwkEq] at hw
              exact hnotTwRow1 ⟨htw, Or.inl hw⟩
            exact ⟨false, after, row1, events, cs', htick, frame, currentSlot, kept, reads',
              rows', nb', due', atNow, onTime',
              .timeWait row1 htw hnowEq hnotTwDue hrtoFar hutFar hends hnotWake hnotFar⟩
          · have hclosedT : closed = true := closedIff.mpr hcl
            subst hclosedT
            exact ⟨true, after, row1, events, cs', htick, frame, currentSlot, kept, reads',
              rows', nb', due', atNow, onTime', .closed row1 hcl⟩
        · by_cases hpassive : row.opened = conn.Opened.Passive
          · -- Branch 3: R2 passive return to LISTEN (keeps `.Listen` or closes on conflict).
            obtain ⟨out, events, kept, atNow, _, _, cs', reads', rows', nb', due', _, onTime'⟩ :=
              TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing
                hRel hR hRows hNB hDue rfl hslot ⟨hretDue, hsaved, hpassive⟩ (hinputs.2.1 hft houtstanding hr2).1 htick
            obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
            have hp := fun hft' hsyn => TcpLayerTopTimersTickReturnOut.syn_probe_not_answered hRel hslot hft' hsyn
            obtain ⟨_, _, _, _, _, hends, hstCases, cur', hslot', _, hkeep, _, _⟩ :=
              TcpLayerTopTimersTickReturnListenRel.tick_return_listen_rel_with_timing
                hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hretDue, hsaved, hpassive⟩
                (hinputs.2.1 hft houtstanding hr2).1 htick hp
            obtain rfl := (slot_row_eq hslot' currentSlot).symm
            cases hcl : closed with
            | true =>
              rw [hcl] at htick
              have hclSt := closedIff.mp hcl
              exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, kept, reads',
                rows', nb', due', atNow, onTime', .closed cur hclSt⟩
            | false =>
              rw [hcl] at htick
              have hcurEq : cur = row1 := hkeep hcl
              have hlis : cur.state = .Listen := by rw [hcurEq]; exact hstCases
              have hwakeFar : cur.timers.wake = seq.FAR :=
                ((rows'.slot_wf slot cur currentSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis).1
              have hnotTwRow : row.reopen.from_tw = false := by
                cases hf : row.reopen.from_tw with
                | false => rfl
                | true =>
                  exfalso
                  obtain ⟨inc, hlast, hrm, _⟩ :=
                    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
                  have hact : ActiveRowInc mem laws s0 cs l slot row inc :=
                    ⟨hslot, by rw [hsr]; exact conn.State.noConfusion, hlast, hrm⟩
                  obtain ⟨_, _, sv, _, _, hsv, _, _⟩ := hRows.reopen_saved_sync slot row inc hact hf
                  exact hsaved ⟨hf, by rw [hsv]; rfl⟩
              obtain ⟨rowI, rowR1, hk, hmark, hla⟩ :=
                TcpLayerTopTimersTickReturnRun.tick_return_listen_run
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row row1 s0.clock hle_now hpre ⟨hretDue, hsaved, hpassive⟩ hrun0
              obtain ⟨_, row', _, hla', hrow', _, _, _⟩ :=
                TcpLayerTopTimersTickRto.listen_again_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  rowR1
              have hr1eq : row1 = row' := ok_inj (hla.symm.trans hla')
              have hnowEq : cur.now = s0.clock := by
                rw [hcurEq, hr1eq, hrow']
                change rowR1.now = s0.clock
                rw [r1Marked_now hmark, idleKept_now hk]
              have hportEq : cur.ends.local_port = row.ends.local_port := by
                rw [hcurEq, hends]
              have hboundEq : cur.bound = row.bound := by
                rw [hcurEq, hr1eq, hrow']
                change rowR1.bound = row.bound
                rw [r1Marked_bound hmark]
                exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).2.2.2.1
              exact ⟨false, after, cur, events, cs', htick, frame, currentSlot, kept, reads',
                rows', nb', due', atNow, onTime',
                .listen cur hlis hnowEq hwakeFar hportEq hboundEq hpassive hnotTwRow⟩
          · -- Branch 4: R2 active abort (`closed = true`).
            have hnsr : ¬ (row.state = .SynReceived ∧
                ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
                  row.opened = conn.Opened.Passive)) := by
              rintro ⟨_, hsp⟩; exact hsp.elim hsaved hpassive
            obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', _, onTime'⟩ :=
              TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                hR hRows hNB hDue hRel rfl hslot ⟨hwake.1, hwake.2⟩ hnoIdle hret houtstanding hr2
                (hinputs.2.1 hft houtstanding hr2).2 hnsr htick
            obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
            obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
              TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
                hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ hnoIdle
                hret houtstanding hr2 (hinputs.2.1 hft houtstanding hr2).2 hnsr
            have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
              rw [hrow1Cl, hsr]; rfl
            have hcl_true : closed = true := by
              rw [(hdirect hnoLis).1, hrow1Cl]; rfl
            have hstCl : cur.state = .Closed := closedIff.mp hcl_true
            subst hcl_true
            exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, kept, reads',
              rows', nb', due', atNow, onTime', .closed cur hstCl⟩
      · -- Branch 5: RTO backoff (stays `.SynReceived`).
        have hbranch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff row s0.clock :=
          ⟨hnotTw, ⟨hwake.1, hwake.2⟩, hnoIdle, hret, houtstanding, hr2⟩
        obtain ⟨inc, hlast, _, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
        obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
        obtain ⟨out, _, _, _, currentSlot, kept, atNow, _, frame, onTime', cs', reads', rows',
          nb', due', _⟩ :=
          TcpLayerTopTimersTickRtoOk.tick_row_out_backoff hRel hR hRows hNB hDue hslot hmut hcs_last
            hbranch hrun0 htick (hinputs.1 hbranch init inc hcs_last).1
            (hinputs.1 hbranch init inc hcs_last).2
        obtain ⟨_, _, _, _, _, _, cur', currentSlot', closedIff, _⟩ := out
        obtain rfl := (slot_row_eq currentSlot' currentSlot).symm
        obtain ⟨_, rowI, r2, a', at', pt', wt', ⟨hk, _, _, _, hut_r1, _⟩, _, hack_s, hpers_s, _,
          hrow1_tail, _, hrt_val, hrto_val, _, _, _, _, _, _, _, _, _, _, _, _, fields, _, _,
          keptParts⟩ :=
          TcpLayerTopTimersTickRtoShape.tick_rto_shape
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            hinv rfl hbranch hrun0
        have hstSr : row1.state = .SynReceived := (keptParts .state (by decide)).trans hsr
        have hclosedF : closed = false := by
          cases closed with
          | false => rfl
          | true => have := closedIff.mp rfl; rw [hstSr] at this; cases this
        subst hclosedF
        have hnowEq : row1.now = s0.clock := fields.clock_eq
        have hendsEq : row1.ends = row.ends := keptParts .ends (by decide)
        have hsent1 : row1.send.iss.val < row1.send.max.val := by
          have hissEq : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
          have hmaxEq : row1.send.max = row.send.max := keptParts .sendMax (by decide)
          rw [hissEq, hmaxEq]; exact hsent
        have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
          have hrto_lo : 1000 ≤ row.rtt.rto.val := hpre.rto_lo
          have hpos : 0 < row1.rtt.rto.val := by rw [hrto_val]; omega
          by_cases hltF : s0.clock.val + row1.rtt.rto.val < seq.FAR.val
          · right; rw [hrt_val, Nat.min_eq_left (Nat.le_of_lt hltF)]; omega
          · left; apply UScalar.eq_of_val_eq; rw [hrt_val, Nat.min_eq_right (Nat.le_of_not_lt hltF)]
        have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
          have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
          rw [h1]
          split at hack_s
          · exact Or.inl hack_s.2
          · rename_i hna
            rw [hack_s.2]
            exact far_or_gt_of_not_due hna
        have htwFar : row1.timers.time_wait = seq.FAR :=
          (nb'.time_wait_only slot row1 currentSlot (by rw [hstSr]; exact conn.State.noConfusion)).1
        have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
          have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
          have hr2st : r2.state = .SynReceived := by
            have : row1.state = r2.state := by rw [hrow1_tail]
            rw [← this, hstSr]
          rw [h1]
          split at hpers_s
          · exact Or.inl hpers_s
          · rename_i hnp
            rw [hpers_s]
            apply far_or_gt_of_not_due
            intro hdueP
            exact hnp ⟨hdueP, Or.inr (Or.inr (Or.inr hr2st))⟩
        have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
          rw [hut_r1]
          exact idleKept_user_timeout_at houtstanding (fun hon => (hinv.idle_deadlines_exact.2.2.2 hon).2) hk
        have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
          synRecv_idle_not_due_after nb' currentSlot hstSr hnoIdle hut_eq
        have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
          synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
            hrtoGt hackGt htwFar hpersGt hidleGt
        have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
          intro hf
          have htf : row1.incarnation.tw_at_far = false :=
            (nb'.time_wait_only slot row1 currentSlot (by rw [hstSr]; exact conn.State.noConfusion)).2
          rw [htf] at hf; cases hf.2
        exact ⟨false, after, row1, _, cs', htick, frame, currentSlot, kept, reads', rows',
          nb', due', atNow, onTime',
          .synRecv row1 hstSr hnowEq hsent1 hendsEq hnotWake hnotFar⟩
    · -- Branch 6: Calm tick (stays `.SynReceived`, logs `[]`).
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm
          { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
        change TcpLayerTopTimersTickCalm.TickCalm row s0.clock
        exact ⟨hnotTw, fun _ => ⟨hnoIdle.1, hnoIdle.2, hret⟩⟩
      obtain ⟨out, kept, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
      obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
      have hle_b : row.now.val ≤ (if s0.clock > row.now then s0.clock else row.now).val := by
        split
        · rename_i hg; have : row.now.val < s0.clock.val := hg; omega
        · exact le_refl _
      have hclkB : (if s0.clock > row.now then s0.clock else row.now).val ≤ s0.clock.val := by
        split
        · exact le_refl _
        · exact hle_now
      obtain ⟨_, hstEq, _, hendsEq, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalm.slotInv_tick_calm _ _ _ _
          (TcpLayerTopTimersTickNow.slotInv_now_bump hinv hle_b hclkB) hft rfl hcalm hrun_bumped
      have hcurEq : cur = row1 := by
        have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
          rw [hstEq]; unfold TcpLayerTopTimersTickTake.backToListen; cases row.state <;> rfl
        have hafterEq := (hdirect hnoLis).2
        obtain ⟨_, hrowsB⟩ := laws.rows.2.1 s0.rows slot row back hmut row1
        obtain ⟨_, _, _, hreadC⟩ := currentSlot
        rw [hafterEq] at hreadC
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) slot = ok (some cur) at hreadC
        rw [hrowsB slot, ite_eq_left rfl] at hreadC
        exact (Option.some.inj (ok_inj hreadC)).symm
      subst cur
      have hstSr : row1.state = .SynReceived := hstEq.trans hsr
      have hclosedF : closed = false := by
        cases closed with
        | false => rfl
        | true => have := closedIff.mp rfl; rw [hstSr] at this; cases this
      subst hclosedF
      -- Extract `row1` shape from `output_tick_spec`.
      have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        split
        · rfl
        · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
        hpre.rto_lo hpre.rto_hi hpre.idle_exact
      dsimp only at hspec; rw [hnowB] at hspec
      obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
      have hr1eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
      subst hr1eq
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS ⟨⟨hwake.1, hwake.2⟩, hnotTw⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock hpre.iss hpre.idle_exact hnoIdle
      have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      have hclI : clI = false := (Prod.mk.inj hpairI).1
      have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
      subst hclI; subst hrI
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock hpre.iss hpre.idle_exact hI'
      obtain ⟨f1, _, _, _, _, _, _, _, _, f10, _, _, _, _, f15, _, _, f18, _, _, _⟩ :=
        TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, _, hrow1_tail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [f15]; exact hret
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
      subst row2
      have hnowEq : row1.now = s0.clock := by
        rw [hrow1_tail]; change rowI.now = s0.clock; exact idleKept_now hk
      have hsent1 : row1.send.iss.val < row1.send.max.val := by
        have hsendEq : row1.send = row.send := by rw [hrow1_tail]; exact f10
        rw [hsendEq]; exact hsent
      have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
        have hrtEq : row1.timers.retransmit = row.timers.retransmit := by rw [hrow1_tail]; exact f15
        rw [hrtEq]; exact far_or_gt_of_not_due hret
      have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
        have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
        rw [h1]
        split at hack_s
        · exact Or.inl hack_s.2
        · rename_i hna; rw [hack_s.2]; exact far_or_gt_of_not_due hna
      have htwFar : row1.timers.time_wait = seq.FAR :=
        (nb'.time_wait_only slot row1 currentSlot (by rw [hstSr]; exact conn.State.noConfusion)).1
      have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
        have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
        have hrIst : rowI.state = .SynReceived := f1.trans hsr
        rw [h1]
        split at hpers_s
        · exact Or.inl hpers_s
        · rename_i hnp; rw [hpers_s]
          exact far_or_gt_of_not_due (fun hdp => hnp ⟨hdp, Or.inr (Or.inr (Or.inr hrIst))⟩)
      have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
        rw [hrow1_tail]; change rowI.user_timeout_at = row.user_timeout_at
        exact idleKept_user_timeout_at houtstanding (fun hon => (hinv.idle_deadlines_exact.2.2.2 hon).2) hk
      have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
        synRecv_idle_not_due_after nb' currentSlot hstSr hnoIdle hut_eq
      have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
        synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
          hrtoGt hackGt htwFar hpersGt hidleGt
      have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
        intro hf
        have htf : row1.incarnation.tw_at_far = false :=
          (nb'.time_wait_only slot row1 currentSlot (by rw [hstSr]; exact conn.State.noConfusion)).2
        rw [htf] at hf; cases hf.2
      exact ⟨false, after, row1, [], cs, htick, frame, currentSlot,
        by simpa only [List.append_nil] using kept,
        by simpa only [List.append_nil] using hR,
        by simpa only [List.append_nil] using rows',
        by simpa only [List.append_nil] using nb',
        by simpa only [List.append_nil] using due',
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun hr => by simpa only [List.append_nil] using hr,
        .synRecv row1 hstSr hnowEq hsent1 hendsEq hnotWake hnotFar⟩

/-- Legacy `TickRecordInputs` wrapper around `synRecv_arrival_due_tick_cs`. -/
theorem synRecv_arrival_due_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row eff) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInv mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val ∧
      SynRecvDueTickOutcome row eff closed current :=
  synRecv_arrival_due_tick_cs hRel hR hRows hNB hDue hclk hslot hsr hsent hwake
    (hinputs.toCs l hRows hslot)

/-! ## Section 5: Case A — Post-tick closed row (`closed = true`) -/

/-- Case A (`closed = true`): after the due `SYN-RECEIVED` tick closes `slot`,
dispatch either to the CLOSED-port path or to a redispatched listener. -/
theorem finish_synRecv_due_closed_case_of_control {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {cs0 : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key s l h)
    (hprepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hsr : row.state = .SynReceived)
    (hcontrol : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hnow_le : now.val ≤ eff.val)
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hs0_rows : RowsInv mem laws config key s0 cs0 (l ++ (if now > s.clock then [.clockTick now.val] else [])))
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s0 : SlotSome mem s0 slot row)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (true, after))
    (hframe : TickFrame mem s0 after slot)
    (hslot_after : SlotSome mem after slot current)
    (hclosed : current.state = .Closed)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0) := by
    unfold Tcp.step_clock; simp [hs0_clk_eq]
  have hs0_clk_now : Tcp.step_clock mem s0 now = ok (eff, s0) := by
    unfold Tcp.step_clock
    have hng : ¬ now > s0.clock := by rw [hs0_clk_eq]; exact Nat.not_lt.mpr hnow_le
    split
    · rename_i hgt; exact absurd hgt hng
    · rw [hs0_clk_eq]
  have hpublic_now : ∀ r final, Tcp.take_general mem s0 net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    apply hpublic r final
    unfold Tcp.take_general at htg ⊢
    rw [hs0_clk_now, bind_ok] at htg
    rw [hs0_clk, bind_ok]
    exact htg
  have sameLen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
  have sameOwed : after.owed = s.owed := hframe.owed.trans hs0_owed
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have hAt' : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by rw [← heff_clk]; exact hAt
  have hOT' : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by rw [← heff_clk]; exact hOT
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after slot current true net
      decoded.fields.source_port decoded.fields.destination_port hslot_after with
      ⟨index, listener, listenerSlot, found⟩ | ⟨_, unmatched⟩
  · -- Redispatched listener at `index ≠ slot`.
    have hfour : HasFourTuple row.state := by rw [hsr]; trivial
    obtain ⟨_, listening⟩ := synRecv_next_listener hs0_rows hframe hslot_s0 hfour hslot_after
      hclosed listenerSlot hfind_s0 found
    by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
        (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8)
    · exact TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored now eff proto dg
        haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
        listenerSlot listening ignore hafter_clk heff_clk hRel_after hAt hOT hpublic_now
    · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := not_not.mp (fun h0 => ignore (.inl h0))
      have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨ (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
        by_contra hnone
        simp only [not_or, not_not] at hnone
        exact ignore (.inr ⟨noRst, hnone.1, hnone.2⟩)
      have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index =
          ok (some listener) := by obtain ⟨_, _, _, r⟩ := listenerSlot; exact r
      have wouldReset : Tcp.row_would_owe_reset mem after index seg =
          ok ((seg.flags &&& arrive.ACK) != 0#u8) := by
        unfold Tcp.row_would_owe_reset
        rw [readRow, bind_ok, has_flag]
        simp [noRst, show listener.incarnation.state = .Listen from listening, has_flag]
      have opening := TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index listener seg
        decoded.options.mss readRow listening
      let open_ := (TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
        decoded.options.mss.any (fun m => decide (m.val + 20 ≤
          TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome)))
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
          s0 net bytes sy ce eff eff decoded seg slot index s0 after listener back ends present echo
          hs0_clk hdec hseg hign_seg stamps hfind_s0 htick found mutate listening readEnds
          ((seg.flags &&& arrive.ACK) != 0#u8) open_
          (fun _ => wouldReset) (fun _ => opening)).1 offered
        have control := hcontrol (by simp [noRst])
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ hRel_s
          (fullBefore offered.1) hprepare control (hpublic _ _ take) hRel_after hAt' hOT'
      · have roomOf (owes : (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true) :
            after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := hRel_after.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same
            apply offered
            refine ⟨UScalar.eq_of_val_eq ?_, owes⟩
            rw [Slice.len_val]; exact same
          omega
        by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
        · exact TcpLayerTopCloseArriveTwListener.finish_listener_reset_ack now eff proto dg
            haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
            listenerSlot listening noRst ackSet (roomOf (by simp [bne_iff_ne.mpr ackSet]))
            hafter_clk heff_clk hRel_after hAt hOT hpublic_now
        · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
          have synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
            rcases flagged with h1 | h2
            · exact absurd h1 ackSet
            · exact h2
          obtain ⟨_, _, _, _, _, _, _, stamps⟩ :=
            TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg hseg
          have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
            rw [stamps, Option.isSome_map]
          by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded
          · exact TcpLayerTopCloseArriveTwListener.finish_listener_accept now eff proto dg
              haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
              listenerSlot listening noRst noAck synSet usable hafter_clk heff_clk hRel_after
              hAt hOT hpublic_now
          · have resetBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
              have test := TcpLayerArrive.has_rst seg.flags
              rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
              exact (Result.ok_injective test).symm
            have synBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
              have test := TcpLayerArrive.has_syn seg.flags
              rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
              exact (Result.ok_injective test).symm
            have small : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
                TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) = true := by
              rw [stampsPresent]
              unfold TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable at usable
              by_contra no; exact usable (Bool.eq_false_iff.mpr no)
            have opens : open_ = true := by
              simp only [open_, resetBit, synBit, noRst, small, bne_iff_ne.mpr synSet]; rfl
            exact TcpLayerTopCloseArriveTwListener.finish_listener_zero_mss offerRead now eff proto dg
              haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
              listenerSlot listening noRst noAck synSet usable (roomOf (by rw [opens, Bool.or_true]))
              hafter_clk heff_clk hRel_after hAt hOT hpublic_now
  · -- No match after tick: CLOSED port path (RST, full-ring offered, or room).
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        have untaken := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
          mem laws s0 s0 after net bytes sy ce eff eff decoded seg slot present echo
          hs0_clk hdec hseg hign_seg stamps hfind_s0 htick unmatched).1 full resetFlag
        have control := hcontrol resetFlag
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ hRel_s (fullBefore full)
          hprepare control (hpublic .Untaken after untaken) hRel_after hAt' hOT'
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := hRel_after.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := fun same =>
            full (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact same))
          omega
        have stepAfter : Tcp.step_clock mem after eff = ok (eff, after) := by
          unfold Tcp.step_clock; simp [hafter_clk]
        have hrestart := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk stepAfter hdec hseg
          hign_seg hfind_s0 htick unmatched (Or.inl resetFlag)
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_closed now eff proto dg haddr hnet
          hbytes hdec hsy hce hign hunicast unmatched roomAfter hafter_clk heff_clk hRel_after
          hAt hOT (fun r next run => hpublic r next (hrestart.trans run))
    · obtain ⟨owed', view, raw⟩ :=
        TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk hdec hseg hign_seg
          hfind_s0 htick unmatched resetFlag
      have arrived := hpublic .Closed { after with owed := owed' } raw
      obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
        _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
        arrive_transport_setup mem proto dg h
      rw [haddr] at addresses''; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses'')
      rw [hnet] at network''; obtain rfl := Option.some.inj (Result.ok_injective network'')
      rw [hbytes] at data''; obtain rfl := Result.ok_injective data''
      obtain ⟨wireSegment, received, header, _⟩ :=
        TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
      have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
        cases net <;> exact received
      obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
      obtain ⟨rawSeg, readSeg, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
      rw [hseg] at readSeg; obtain rfl := Result.ok_injective readSeg
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, resetFlag] at nativeRst
      have wireRst : wireSegment.header.flags.rst = true := by
        rw [header, ← flags]; exact (Result.ok_injective nativeRst).symm
      obtain ⟨suffix, related, later, timed, -⟩ :=
        TcpLayerTopHandshakeArriveDispatch.observe_closed_port_reset eff proto dg hRel_after
          hafter_clk view hnet unmatched wire (by rw [header]) (by rw [header]) wireRst
          inputBytes inputLocal (broadcast.trans hunicast) pairNet below
      exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt hOT
        arrived related later timed

/-! ## Section 6: Case B — Post-tick open LISTEN row (`closed = false`) -/

/-- The sent SYN supplies control classification before the timer step. -/
theorem finish_synRecv_due_closed_case {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {cs0 : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key s l h)
    (hprepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hfind_s : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s : SlotSome mem s slot row)
    (hsr : row.state = .SynReceived) (hsent : row.send.iss.val < row.send.max.val)
    (hnow_le : now.val ≤ eff.val)
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hs0_rows : RowsInv mem laws config key s0 cs0 (l ++ (if now > s.clock then [.clockTick now.val] else [])))
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s0 : SlotSome mem s0 slot row)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (true, after))
    (hframe : TickFrame mem s0 after slot)
    (hslot_after : SlotSome mem after slot current)
    (hclosed : current.state = .Closed)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  finish_synRecv_due_closed_case_of_control hRel_s hprepare offerRead haddr hnet hbytes hdec hseg
    hsy hce hign hign_seg hunicast hsr
    (synRecv_sent_controlOnly hRel_s hslot_s hsr hsent haddr hnet hbytes hdec hseg hfind_s)
    hnow_le hs0_clk_eq hs0_owed hs0_owed_len hs0_rows hfind_s0 hslot_s0 htick hframe hslot_after
    hclosed hafter_clk heff_clk hRel_after hAt hOT hpublic

/-- When an open tick leaves slot `slot` in `LISTEN` and the reset ring is full
and the listener would owe a reset (`ACK` or zero-MSS `SYN`), `Tcp.take_general`
answers `(.Untaken, after)`. -/
private theorem take_general_open_listen_untaken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s0 after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {eff : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {slot : Usize} {wr ow : Bool}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfull : after.owed_len = Slice.len ((owedLaw laws).view after.owed))
    (hwr : Tcp.row_would_owe_reset mem after slot sg = ok wr)
    (how : Tcp.listen_syn_would_owe_reset mem after slot sg decoded.options.mss = ok ow)
    (hor : (wr || ow) = true) :
    Tcp.take_general mem s0 net bytes sy ce eff = ok (.Untaken, after) := by
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  unfold Tcp.take_general
  rw [hs0_clk, bind_ok]; simp only [uncurry_apply_pair]
  rw [hdec, bind_ok]; dsimp only
  rw [hseg, bind_ok, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hmarks with ⟨hs, rfl, rfl⟩ | ⟨e, hs, rfl⟩
  all_goals simp only [hs, bind_ok, uncurry_apply_pair]
  all_goals first
    | rw [TcpLayerTopHandshakeTakeRow.seg_stamps_none sg hs]
    | rw [TcpLayerTopHandshakeTakeRow.seg_stamps_some sg _ hs]
  all_goals
    rw [hfind, bind_ok]; dsimp only
    rw [htick, bind_ok]; simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [(owedLaw laws).as_ref, bind_ok]; simp only [hfull, ↓reduceIte, hwr, bind_ok]
    cases wr with
    | true => simp
    | false =>
      simp only [Bool.false_or] at hor
      simp only [Bool.false_eq_true, ↓reduceIte, how, bind_ok, hor, ↓reduceIte]

/-- Case B (`closed = false`, `current.state = .Listen`): after an R2 passive
return keeps slot `slot` in `LISTEN`, handle all five listener outcomes directly
through `take_general_listen_spec`. -/
theorem finish_synRecv_due_listen_case_of_control {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key s l h)
    (hprepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hcontrol : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hframe : TickFrame mem s0 after slot)
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hlistens : current.state = .Listen)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have hs0_self : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by
    have hclk : s0.clock = eff := hs0_clk_eq
    cases s0; simp only [Tcp.mk.injEq, true_and, and_true]; exact hclk.symm
  have hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, { s0 with clock := eff }) := by
    rw [hs0_self]; unfold Tcp.step_clock; simp [hs0_clk_eq]
  have sameLen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
  have sameOwed : after.owed = s.owed := hframe.owed.trans hs0_owed
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have hAt' : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by rw [← heff_clk]; exact hAt
  have hOT' : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by rw [← heff_clk]; exact hOT
  have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows slot =
      ok (some current) := by obtain ⟨_, _, _, r⟩ := hslot_after; exact r
  obtain ⟨_, back, readAgain, mutate⟩ := laws.rows.1 after.rows slot
  rw [readRow] at readAgain; obtain rfl := Result.ok_injective readAgain
  obtain ⟨ends, readEnds, endsLocal, endsRemote, endsNet⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have localTime : current.now.val ≤ eff.val := by
    rw [← hafter_clk]; exact hRel_after.clock_inv.row_now_le slot current hslot_after
  obtain ⟨cs0, reads0, rows0, _, _⟩ := hRel_after.witness
  have wakeFar : current.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf slot current hslot_after).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlistens).1
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
    arrive_transport_setup mem proto dg h
  rw [haddr] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [hnet] at network'; obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [hbytes] at data'; obtain rfl := Result.ok_injective data'
  obtain ⟨wireSegment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨observedSeg, readSeg, seqField, ackField, flagsField, windowField, _, _, textField, stampsField⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [hseg] at readSeg; obtain rfl := Result.ok_injective readSeg
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flagsField]
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have accepted : arriving.Accepted := by
    refine ⟨netSwap (TcpSegmentRfc.netOf net), pairNet _ _, ?_⟩
    change Received (netSwap (TcpSegmentRfc.netOf net)) input.bytes (.accept wireSegment)
    rw [inputBytes]; exact TcpLayerTopCloseArriveCommon.received_netSwap wire
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  obtain ⟨mode, readMode, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [hsy] at readMode; obtain rfl := Result.ok_injective readMode
  rw [hign_seg] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network hnet]
    unfold discardsSyn
    cases net <;> exact (Result.ok_injective guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans hunicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
    exact (Result.ok_injective test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
    exact (Result.ok_injective test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
    exact (Result.ok_injective test).symm
  have suffixClock : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
  by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8)
  · -- Branch B1: Ignored segment (RST, or neither ACK nor SYN).
    have hwrF : Tcp.row_would_owe_reset mem after slot seg = ok false := by
      unfold Tcp.row_would_owe_reset
      rw [readRow, bind_ok, has_flag]
      rcases ignore with hr | ⟨hnr, hna, _⟩
      · simp [bne_iff_ne.mpr hr]
      · simp [hnr, show current.incarnation.state = .Listen from hlistens, has_flag, hna]
    have howF : Tcp.listen_syn_would_owe_reset mem after slot seg decoded.options.mss = ok false := by
      rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem after slot current seg decoded.options.mss
        readRow hlistens]
      rcases ignore with hr | ⟨_, _, hns⟩
      · rw [resetBit, bne_iff_ne.mpr hr]; simp
      · rw [synBit, hns]; simp
    have take := TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes sy ce
      eff eff decoded seg slot after current back ends false present echo hs0_clk hdec hseg
      hign_seg stampMarks (by rw [hs0_self]; exact hfind_s0) (by rw [hs0_self]; exact htick)
      mutate hlistens readEnds (fun _ => hwrF) (fun _ => howF)
    let ready : conn.Conn Bf Rn := { current with now := eff }
    have answered : arrive_row_with bR bM eR eM current after.key decoded seg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce eff = ok (.None, ready) := by
      rw [TcpLayerTopCloseArriveTwListener.listener_row_reads bR bM eR eM current after.key
        decoded seg bytes net ce eff ends readEnds hlistens wakeFar localTime]
      have ls := TcpLayerTopHandshakeConnSpecs.listen_spec bR bM eR eM ready after.key
        decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends eff
      rcases ignore with hr | ⟨hnr, hna, hns⟩
      · exact ls.1 (bne_iff_ne.mpr hr)
      · exact ls.2.2.2 hnr hna hns
    have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM ready 0#u8 none :=
      ⟨fun _ => ⟨rfl, rfl⟩, fun st => absurd hlistens st.2⟩
    have run := (take.2 (fun h0 => by cases h0.2) .None ready 0#u8 none answered marks).1 rfl
    have repKeep : (ready.reports.pending || after.reports_owed) = after.reports_owed := by
      cases ho : after.reports_owed
      · rw [hRel_after.host_queue.reports_owed_sound ho slot current hslot_after]; rfl
      · exact Bool.or_true _
    rw [repKeep] at run
    have arrived := hpublic _ _ run
    have ignores (offer : Bool) : TcpProtoSpec.ListenOk offer arriving.arrival .ignore := by
      rcases ignore with hr | ⟨hnr, hna, hns⟩
      · refine .inr (.inr (.inl ?_))
        change wireSegment.header.flags.rst = true; rw [wireFlags, resetBit]; exact bne_iff_ne.mpr hr
      · refine .inr (.inr (.inr ?_))
        change wireSegment.header.flags.rst = false ∧ wireSegment.header.flags.ack = false ∧
          wireSegment.header.flags.syn = false
        rw [wireFlags, resetBit, ackBit, synBit, hnr, hna, hns]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨suffix, related, atSuf, onSuf, -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.observe_listener_ignored_segment eff proto dg hRel_after
        hafter_clk hslot_after hlistens mutate hnet hfind_after pair inputLocal accepted
        (Bool.or_eq_false_iff.mpr ⟨notGroup, noSynDiscard⟩) ignores below
    have repKeep' : (current.reports.pending || after.reports_owed) = after.reports_owed := repKeep
    have related' : TcpTopRel mem laws config key
        { after with rows := back (some ready), reports_owed := after.reports_owed }
        (l ++ events ++ suffix) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) := by
      simpa only [ready, repKeep', answer] using related
    exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt hOT
      arrived related' atSuf onSuf
  · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := not_not.mp (fun h0 => ignore (.inl h0))
    have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨ (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
      by_contra hnone; simp only [not_or, not_not] at hnone
      exact ignore (.inr ⟨noRst, hnone.1, hnone.2⟩)
    have wireRst : wireSegment.header.flags.rst = false := by
      rw [wireFlags, resetBit, noRst]; rfl
    have wouldReset : Tcp.row_would_owe_reset mem after slot seg =
        ok ((seg.flags &&& arrive.ACK) != 0#u8) := by
      unfold Tcp.row_would_owe_reset
      rw [readRow, bind_ok, has_flag]
      simp [noRst, show current.incarnation.state = .Listen from hlistens, has_flag]
    have opening := TcpLayerTier1.listen_syn_would_owe_reset_spec mem after slot current seg
      decoded.options.mss readRow hlistens
    let open_ := (TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
      !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
      decoded.options.mss.any (fun m => decide (m.val + 20 ≤
        TcpProtoSpec.synHdrSize (current.settings.offer_timestamps && seg.stamps.isSome)))
    by_cases offered : after.owed_len = Slice.len ((owedLaw laws).view after.owed) ∧
        (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true
    · -- Branch B2: Full reset ring and listener would owe a reset -> Untaken.
      have take := take_general_open_listen_untaken (laws := laws) (ce := ce)
        (by unfold Tcp.step_clock; simp [hs0_clk_eq]) hdec hseg hign_seg hfind_s0 htick
        offered.1 wouldReset opening offered.2
      have control := hcontrol (by simp [noRst])
      exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ hRel_s
        (fullBefore offered.1) hprepare control (hpublic _ _ take) hRel_after hAt' hOT'
    · have roomOf (owes : (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true) :
          after.owed_len.val < ((owedLaw laws).view after.owed).length := by
        have le := hRel_after.clock_inv.owed_len_le
        have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := fun same =>
          offered ⟨UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact same), owes⟩
        omega
      by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
      · -- Branch B3: Non-RST ACK with room -> queued Reset.
        have room := roomOf (by simp [bne_iff_ne.mpr ackSet])
        have roomNe : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := fun full =>
          (Nat.ne_of_lt room) (by rw [← Slice.len_val]; exact congrArg UScalar.val full)
        have take := TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes sy ce
          eff eff decoded seg slot after current back ends true present echo hs0_clk hdec hseg
          hign_seg stampMarks (by rw [hs0_self]; exact hfind_s0) (by rw [hs0_self]; exact htick)
          mutate hlistens readEnds (fun full => (roomNe full).elim) (fun full => (roomNe full).elim)
        let ready : conn.Conn Bf Rn := { current with now := eff }
        have answered : arrive_row_with bR bM eR eM current after.key decoded seg bytes net
            decoded.fields.source_port decoded.fields.destination_port ce eff = ok (.Reset seg.ack, ready) := by
          rw [TcpLayerTopCloseArriveTwListener.listener_row_reads bR bM eR eM current after.key
            decoded seg bytes net ce eff ends readEnds hlistens wakeFar localTime]
          exact (TcpLayerTopHandshakeConnSpecs.listen_spec bR bM eR eM ready after.key
            decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends eff).2.1
            noRst (bne_iff_ne.mpr ackSet)
        have reportsKeep : (ready.reports.pending || after.reports_owed) = after.reports_owed := by
          cases owedFlag : after.reports_owed
          · rw [hRel_after.host_queue.reports_owed_sound owedFlag slot current hslot_after]; rfl
          · exact Bool.or_true _
        let writes : Tcp M Bf Rn Rw Ow :=
          { after with rows := back (some ready), reports_owed := ready.reports.pending || after.reports_owed }
        obtain ⟨final, enqueue, finalRows, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
          finalDeferred, finalStart, finalCap, _, queued⟩ :=
          TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws writes hRel_after.clock_inv.owed_cap_pos
            hRel_after.clock_inv.owed_cap_ok hRel_after.clock_inv.owed_start_lt room ends
            (.Reset seg.ack) 0#u8 none present 0#u32 echo
        have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM ready 0#u8 none :=
          ⟨fun _ => ⟨rfl, rfl⟩, fun st => absurd hlistens st.2⟩
        have run := (take.2 (fun full => roomNe full.1) (.Reset seg.ack) ready 0#u8 none answered marks).2
          final (fun h0 => by cases h0)
          (by
            have listenZero : TcpLayerTopCloseSpec.resetTimestampValue ready = 0#u32 := by
              unfold TcpLayerTopCloseSpec.resetTimestampValue
              rw [show ready.incarnation.state = .Listen from hlistens]
            rw [listenZero]
            exact enqueue)
        have arrived := hpublic _ _ run
        have finalClock : final.clock = eff :=
          (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock enqueue).trans hafter_clk
        obtain ⟨finalLen, finalOld, item, finalNew, itemEnds, itemTos, itemHop, _, _, _, itemReply⟩ :=
          queued (fun h0 => by cases h0)
        have itemPair : endsToPair item.ends = arriving.pair := by
          rw [itemEnds, pair]; exact TcpLayerTopCloseArriveTwListener.ends_pair hnet readEnds
        obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, _, replyFlags, _, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.build_owed_reset_seg arriving
            (netSwap (TcpSegmentRfc.netOf net)) item (by rw [pair]; exact pairNet _ _)
            itemPair itemTos itemHop
        have wireAck : wireSegment.header.flags.ack = true := by
          rw [wireFlags, ackBit]; exact bne_iff_ne.mpr ackSet
        have resetForm : RstFormOk arriving.seg reply :=
          TcpLayerTopHandshakeArriveDispatch.rstFormOk_of_listen_ack seg wireSegment item reply
            (by rw [header, ackField]) wireAck itemReply.1 itemReply.2.2 sp dp sq replyFlags
        let t := (tcpHostForm config.receive_bytes key).clock (l ++ events) eff
        let record := slotRecordId slot current
        let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
        let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
        let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
        have effective : eff.val = max after.clock.val eff.val := by rw [hafter_clk, Nat.max_self]
        obtain ⟨baseRel, atSuf, onSuf⟩ := TcpLayerTopHandshakeArriveDispatch.step_host_reply_owe
          (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
          eff eff ev he arriving reply replyBytes item hRel_after effective
          rfl (fun _ _ h0 => by simp [he] at h0) rfl rfl (fun _ => rfl) (fun _ => rfl)
          (fun _ _ h0 => by simp [ev] at h0)
          (fun cs reads rows => by
            obtain ⟨_, dispatch⟩ := TcpLayerTopCloseArriveTwListener.listener_dispatch
              reads rows hslot_after hlistens hnet hfind_after
            obtain ⟨listener, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
            exact ⟨inputLocal, accepted, replyOk, listener, routes, holds,
              ⟨noSynDiscard, notGroup, wireRst, Or.inl wireAck, resetForm⟩⟩)
          (fun _ _ _ h0 => by simp [he] at h0)
          (by simp [ev, arriving, CallsEv.below, tookBelow, answer, below])
          (by simp [ev, CallsEv.above, tookAbove, answer])
          (by simp [ev, CallsEv.up, ups, answer])
          (by simp [ev, CallsEv.down, downs, answer])
          rfl finalKey finalTurn (finalReports.trans reportsKeep) finalAdvice finalMask finalDeferred
          finalClock finalStart finalCap finalLen room finalOld finalNew itemMatches
        obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows slot current back mutate ready
        have related := TcpLayerTopHandshakeArriveDispatch.replace_listen_row_now_rel
          (s := after) (s_a := final) (s_b := base) slot eff current hlistens
          rfl rfl rfl rfl rfl rfl rfl rfl rfl finalClock finalClock
          (by rw [finalRows]; exact sameCount) rfl
          (fun j other => by
            change mem.fictionet_corelayerRowsSelf_RowsConnInst.row final.rows j =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows j
            rw [finalRows, rowReads j, ite_eq_right other])
          (by rw [finalRows, rowReads slot, ite_eq_left rfl]) readRow baseRel
        rw [suffixClock] at atSuf onSuf
        exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt hOT
          arrived related atSuf onSuf
      · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
        have synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
          rcases flagged with h1 | h2
          · exact absurd h1 ackSet
          · exact h2
        have wireNoAck : wireSegment.header.flags.ack = false := by
          rw [wireFlags, ackBit, noAck]; rfl
        have wireSyn : wireSegment.header.flags.syn = true := by
          rw [wireFlags, synBit]; exact bne_iff_ne.mpr synSet
        have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
          rw [stampsField]; cases decoded.options.timestamps <;> rfl
        have stampsMap : seg.stamps =
            Option.map (fun timestamp => (timestamp.value, timestamp.echo)) decoded.options.timestamps := by
          rw [stampsField]; cases decoded.options.timestamps <;> rfl
        by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable current decoded
        · -- Branch B4: Accepted SYN.
          let row1 : conn.Conn Bf Rn := { current with now := eff }
          obtain ⟨offsetTs, offsetRun, _⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec after.key ends
          obtain ⟨acceptedRow, acceptRun, acceptedState, _, _, _, _, _, _, _, _, _, _, acceptedReports, _⟩ :=
            TcpLayerTopHandshakeConnOps.accept_syn_spec bR bM eR eM (bufLaw laws) row1
              decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends eff
          let stamped : conn.Conn Bf Rn :=
            { acceptedRow with incarnation.send_cold := { acceptedRow.send_cold with ts_offset := offsetTs } }
          have usableStampMss : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
              synHdrSize (current.settings.offer_timestamps && seg.stamps.isSome))) = false := by
            rw [stampsPresent]; exact usable
          have nonzeroMss : acceptedRow.agreed.send_mss ≠ 0#u64 := by
            intro zero
            obtain ⟨m, decodedMss, small⟩ :=
              TcpLayerDispatch.accept_syn_zero _ _ _ _ row1 acceptedRow _ _ _ seg ends eff acceptRun zero
            rw [decodedMss] at usableStampMss
            have rejectedMss : m.val + 20 ≤ synHdrSize (current.settings.offer_timestamps && seg.stamps.isSome) := by
              rcases small with atZero | ⟨under, offer, stamp⟩
              · rw [atZero]
                cases stampsOn : current.settings.offer_timestamps && seg.stamps.isSome <;> decide
              · change current.settings.offer_timestamps = true at offer
                rw [offer, stamp]; simpa [synHdrSize, fixedHeaderLen] using under
            simp [rejectedMss] at usableStampMss
          have listened : listen bR bM eR eM row1 after.key decoded.options.mss
              decoded.options.window_scale decoded.options.sack_permitted seg ends eff = ok (.None, stamped) := by
            rw [(TcpLayerTopHandshakeConnSpecs.listen_spec bR bM eR eM row1 after.key decoded.options.mss
              decoded.options.window_scale decoded.options.sack_permitted seg ends eff).2.2.1
              noRst noAck (bne_iff_ne.mpr synSet), offsetRun, bind_ok, acceptRun, bind_ok]
            simp only [nonzeroMss, ↓reduceIte]; rfl
          have answered : arrive_row_with bR bM eR eM current after.key decoded seg bytes net
              decoded.fields.source_port decoded.fields.destination_port ce eff = ok (.None, stamped) :=
            (TcpLayerTopCloseArriveTwListener.listener_row_reads bR bM eR eM current after.key
              decoded seg bytes net ce eff ends readEnds hlistens wakeFar localTime).trans listened
          have quietReset : Tcp.row_would_owe_reset mem after slot seg = ok false := by
            rw [wouldReset]; simp [noAck]
          have quietOpening : Tcp.listen_syn_would_owe_reset mem after slot seg decoded.options.mss = ok false := by
            rw [opening, usableStampMss, Bool.and_false]
          have take := TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes sy ce
            eff eff decoded seg slot after current back ends false present echo hs0_clk hdec hseg
            hign_seg stampMarks (by rw [hs0_self]; exact hfind_s0) (by rw [hs0_self]; exact htick)
            mutate hlistens readEnds (fun _ => quietReset) (fun _ => quietOpening)
          obtain ⟨tos, tosRun⟩ : ∃ tos : U8,
              conn.Conn.tx_tos bR bM eR eM stamped 0#u64 0#u64 arrive.RST = ok tos := by
            unfold conn.Conn.tx_tos
            cases stamped.agreed.ecn <;> simp [arrive.RST, arrive.SYN, lift]
          have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM stamped tos stamped.hop_limit := by
            have st : stamped.incarnation.state = .SynReceived := acceptedState
            refine ⟨?_, fun _ => ⟨tosRun, rfl⟩⟩
            intro cl; rw [st] at cl; rcases cl with h0 | h0 <;> cases h0
          have run := (take.2 (fun h0 => by cases h0.2) .None stamped tos stamped.hop_limit
            answered marks).1 rfl
          have reportsKeep : (stamped.reports.pending || after.reports_owed) = after.reports_owed := by
            change (acceptedRow.reports.pending || after.reports_owed) = after.reports_owed
            rw [acceptedReports]
            cases owedFlag : after.reports_owed
            · rw [hRel_after.host_queue.reports_owed_sound owedFlag slot current hslot_after]; rfl
            · exact Bool.or_true _
          rw [reportsKeep] at run
          let final : Tcp M Bf Rn Rw Ow := { after with rows := back (some stamped) }
          have arrived := hpublic _ final run
          obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows slot current back mutate stamped
          have effective : eff.val = max after.clock.val eff.val := by rw [hafter_clk, Nat.max_self]
          have hmeta : input.ip.ipOptions = [] ∧ input.facts.returnRoute = none ∧
              input.facts.sourceUnspecified = unspecifiedSource (tcpToAddr src) := by
            let P : CallsBelow Msg → Prop
              | .host (.segment src' _ si) => si.ip.ipOptions = [] ∧ si.facts.returnRoute = none ∧
                  si.facts.sourceUnspecified = unspecifiedSource src'
              | _ => True
            have : P (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by rw [← below]; exact ⟨rfl, rfl, rfl⟩
            exact this
          have inputAdmitted : discardsSyn
              ({ segment := wireSegment
                 broadcastDestination := input.facts.broadcastDestination
                 sourceValid := input.facts.sourceValid
                 more := input.facts.more
                 ce := input.facts.ce
                 returnRoute := input.facts.returnRoute
                 sourceUnspecified := unspecifiedSource (tcpToAddr src) } : Arrival) = false := by
            simpa only [HostForm.Arriving.arrival, arriving] using noSynDiscard
          have localUnicast : (netSwap (TcpSegmentRfc.netOf net)).localGroup = false :=
            (Bool.or_eq_false_iff.mp hunicast).2
          have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
            cases values <;> simp [OptionChoice]
          have mssChoice : OptionChoice wireSegment.mssValues (decoded.options.mss.map (·.val)) := by
            rw [options.mss]; exact choice wireSegment.mssValues
          have scaleChoice : OptionChoice wireSegment.wsValues (decoded.options.window_scale.map (·.val)) := by
            rw [options.ws]; exact choice wireSegment.wsValues
          have timestampChoice : OptionChoice wireSegment.tsValues (decoded.options.timestamps.map fun ts =>
              (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
            change OptionChoice wireSegment.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
            rw [options.ts]; exact choice wireSegment.tsValues
          obtain ⟨_, readsAfter, rowsAfter, nbAfter, dueAfter⟩ := hRel_after.witness
          obtain ⟨suffix, related, atSuf, onSuf, _⟩ :=
            TcpLayerTopCloseArriveTwAccept.listen_syn_accept_rel eff proto dg src dst net bytes sy input
              decoded wireSegment slot current hRel_after hnet hdec hign hfind_after hslot_after hlistens
              wireRst wireNoAck wireSyn (by cases net <;> exact received) header
              mssChoice scaleChoice timestampChoice options.sp inputBytes inputLocal hmeta.1 hmeta.2.2
              hmeta.2.1
              inputAdmitted notGroup localUnicast below eff offsetTs final acceptedRow seg ends effective
              seqField flagsField stampsMap windowField endsLocal endsRemote (by cases net <;> exact endsNet)
              offsetRun acceptRun rfl rfl rfl rfl rfl rfl rfl rfl rfl hafter_clk sameCount
              (by rw [rowReads slot, ite_eq_left rfl]) (fun j other => by rw [rowReads j, ite_eq_right other])
              readsAfter rowsAfter nbAfter dueAfter
          rw [suffixClock] at atSuf onSuf
          exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt hOT
            arrived related atSuf onSuf
        · -- Branch B5: Zero-MSS SYN with room -> queued ResetAck.
          have small : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
              synHdrSize (current.settings.offer_timestamps && seg.stamps.isSome))) = true := by
            rw [stampsPresent]
            unfold TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable at usable
            by_contra no; exact usable (Bool.eq_false_iff.mpr no)
          have opens : open_ = true := by
            simp only [open_, resetBit, synBit, noRst, small, bne_iff_ne.mpr synSet]; rfl
          have room := roomOf (by rw [opens, Bool.or_true])
          have roomNe : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := fun full =>
            (Nat.ne_of_lt room) (by rw [← Slice.len_val]; exact congrArg UScalar.val full)
          have take := TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes sy ce
            eff eff decoded seg slot after current back ends false present echo hs0_clk hdec hseg
            hign_seg stampMarks (by rw [hs0_self]; exact hfind_s0) (by rw [hs0_self]; exact htick)
            mutate hlistens readEnds (fun full => (roomNe full).elim) (fun full => (roomNe full).elim)
          obtain ⟨_, inc, latest, matched, _⟩ :=
            (rows0.slot_wf slot current hslot_after).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlistens
          have rowOpen : current.opened = .Passive := by
            have logListens := (matched.listen_sync hlistens).2.1
            unfold listening at logListens
            simp only [Bool.and_eq_true, beq_iff_eq] at logListens
            have passive : openedPassively (entries inc.log) = true := by
              unfold openedPassively; rw [logListens.1.1.1]; rfl
            have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
            rw [passive] at native
            cases mode : current.opened with
            | Active => rw [mode] at native; cases native
            | Passive => rfl
          have ordinary : current.reopen.from_tw = false := by
            cases read : current.reopen.from_tw
            · rfl
            · have conflicting := rows0.reopen_saved_sync slot current inc
                ⟨hslot_after, by rw [hlistens]; exact conn.State.noConfusion, latest, matched⟩ read
              rw [hlistens] at conflicting; cases conflicting.1
          have textWire : seg.text.val = wireSegment.data.length := by
            rw [wire.2.2.2.2.2.2.1, textField]
            unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
            have hdo := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
            dsimp only [parseHeader] at hdo
            rw [List.length_drop, hdo]
            simp only [tcpOcts, List.length_map, Slice.length]
          have textBound : seg.text.val < 4294967296 := by
            have longest := wire.2.1
            have bound : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
              cases net <;> exact Nat.le_of_ble_eq_true rfl
            simp only [tcpOcts, List.length_map] at longest
            rw [textField, Slice.length]
            omega
          obtain ⟨final, listener', answerAck, item, taken, finalRows, _, _, _, _, _, sameReports,
            _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
            acceptedRow, restored, _, _, accepts, restore, shape, clear, enqueue⟩ :=
            TcpLayerTopHandshakeArriveListenSyn.take_listener_zero_mss_with_room laws s0 after net bytes
              sy ce eff eff decoded seg wireSegment slot current back ends false present echo take
              readEnds room hRel_after.clock_inv.owed_cap_ok hRel_after.clock_inv.owed_start_lt
              localTime wakeFar hlistens rowOpen ordinary usable stampsMap wireFlags
              (by rw [header, seqField]) textWire textBound wireRst wireNoAck wireSyn
          have arrived := hpublic _ _ taken
          let writes : Tcp M Bf Rn Rw Ow :=
            { after with rows := back (some listener'),
                         reports_owed := listener'.reports.pending || after.reports_owed }
          obtain ⟨queued, enqueueRun, _, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
            finalDeferred, finalStart, finalCap, _, queuedMarks⟩ :=
            TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws writes hRel_after.clock_inv.owed_cap_pos
              hRel_after.clock_inv.owed_cap_ok hRel_after.clock_inv.owed_start_lt room ends
              (.ResetAck answerAck) 0#u8 none present 0#u32 echo
          have queuedEq := Result.ok_injective (enqueueRun.symm.trans enqueue)
          subst queued
          obtain ⟨finalLen, finalOld, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, _⟩ :=
            queuedMarks (fun h0 => by cases h0)
          have itemEq := Option.some.inj (itemStored.symm.trans stored)
          subst queuedItem
          have itemPair : endsToPair item.ends = arriving.pair := by
            rw [itemEnds, pair]; exact TcpLayerTopCloseArriveTwListener.ends_pair hnet readEnds
          obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
            TcpLayerTopHandshakeArriveDispatch.build_owed_reset_seg arriving
              (netSwap (TcpSegmentRfc.netOf net)) item (by rw [pair]; exact pairNet _ _)
              itemPair itemTos itemHop
          have exactReset : RstFormOk wireSegment reply :=
            TcpLayerTopHandshakeArriveDispatch.rstFormOk_of_reset_for seg wireSegment (.ResetAck answerAck)
              item reply (by rw [header, seqField]) (by rw [header, ackField]) wireFlags
              textWire textBound wireRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
          have finalClock : final.clock = eff :=
            (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock enqueue).trans hafter_clk
          have reportsKeep : final.reports_owed = after.reports_owed := by
            rw [finalReports]
            change (listener'.reports.pending || after.reports_owed) = after.reports_owed
            rw [sameReports]
            cases owedFlag : after.reports_owed
            · rw [hRel_after.host_queue.reports_owed_sound owedFlag slot current hslot_after]; rfl
            · exact Bool.or_true _
          let t := (tcpHostForm config.receive_bytes key).clock (l ++ events) eff
          let record := slotRecordId slot current
          let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
          let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
          let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
          have effective : eff.val = max after.clock.val eff.val := by rw [hafter_clk, Nat.max_self]
          obtain ⟨baseRel, atSuf, onSuf⟩ := TcpLayerTopHandshakeArriveDispatch.step_host_reply_owe
            (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
            eff eff ev he arriving reply replyBytes item hRel_after effective
            rfl (fun _ _ h0 => by simp [he] at h0) rfl rfl (fun _ => rfl) (fun _ => rfl)
            (fun _ _ h0 => by simp [ev] at h0)
            (fun cs reads rows => by
              obtain ⟨_, dispatch⟩ := TcpLayerTopCloseArriveTwListener.listener_dispatch
                reads rows hslot_after hlistens hnet hfind_after
              obtain ⟨awaits, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
              have offer : current.settings.offer_timestamps =
                  tsForNewAt cs (toHostLog (l ++ events)) (slotRecordId slot current) :=
                TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback slot current
                  hslot_after hlistens reads rows (fun inc matched => offerRead _ _ _ inc matched)
              exact ⟨inputLocal, accepted, replyOk, awaits, routes, holds,
                TcpLayerTopHandshakeArriveListenSyn.listen_zero_mss_reply_ok current decoded
                  arriving.arrival reply _ usable options offer noSynDiscard notGroup wireSyn
                  wireRst exactReset⟩)
            (fun _ _ _ h0 => by simp [he] at h0)
            (by simp [ev, arriving, CallsEv.below, tookBelow, answer, below])
            (by simp [ev, CallsEv.above, tookAbove, answer])
            (by simp [ev, CallsEv.up, ups, answer])
            (by simp [ev, CallsEv.down, downs, answer])
            rfl finalKey finalTurn reportsKeep finalAdvice finalMask finalDeferred finalClock finalStart
            finalCap finalLen room finalOld stored itemMatches
          obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows slot current back mutate listener'
          have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base final slot listener' := by
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
            · rw [finalRows]; exact sameCount
            · intro j different; rw [finalRows, rowReads j, ite_eq_right different]
            · rw [finalRows, rowReads slot, ite_eq_left rfl]
          have port : ends.local_port = current.ends.local_port :=
            endsLocal.trans (TcpLayerTopCloseArriveTwListener.listener_dispatch
              reads0 rows0 hslot_after hlistens hnet hfind_after).1.symm
          have related := TcpLayerTopHandshakeArriveListenSyn.replace_listener_after_zero_mss baseRel
            (show SlotSome mem base slot current from hslot_after) hlistens port finalClock
            accepts restore shape cold clear replaced rfl rfl
          rw [suffixClock] at atSuf onSuf
          exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt hOT
            arrived related atSuf onSuf

/-- The sent SYN supplies control classification before the timer step. -/
theorem finish_synRecv_due_listen_case {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key s l h)
    (hprepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hfind_s : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s : SlotSome mem s slot row)
    (hsr : row.state = .SynReceived) (hsent : row.send.iss.val < row.send.max.val)
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hframe : TickFrame mem s0 after slot)
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hlistens : current.state = .Listen)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  finish_synRecv_due_listen_case_of_control hRel_s hprepare offerRead haddr hnet hbytes hdec hseg
    hsy hign hign_seg hunicast
    (synRecv_sent_controlOnly hRel_s hslot_s hsr hsent haddr hnet hbytes hdec hseg hfind_s)
    hs0_clk_eq hs0_owed hs0_owed_len hfind_s0 htick hframe hfind_after hslot_after hlistens
    hafter_clk heff_clk hRel_after hAt hOT hpublic

/-! ## Section 7: Case D — Post-tick quiet `SYN-RECEIVED` row (`closed = false`) -/

/-- The `TakenArriveObl` version of `SynRecvProcArm` (since `Outcome.process`
always takes the segment and never returns `Untaken`). -/
def SynRecvProcArmTaken : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool},
    SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    NotBeforeInv mem laws s cs l →
    DueInv mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    segIn.facts.ce = ce →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    (∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false) →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c') →
    (ce' = true → ce = true) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c') →
    (rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs) →
    (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
    (∀ ceHon q samp,
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp)) →
    (∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = sg.window.val * 2 ^ row.agreed.send_shift.val ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      (step ≠ .Go → reply = TcpLayerTopDataGeneralOpenBranch.stepReply step ∧
        c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
      (step = .Go → reply = .None)) →
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))

/-- All five proved taken outcomes of `synRecv_of_outcome` (plus `hprocTaken`)
satisfy `TakenArriveObl` directly (without passing through `Or.inr`). -/
theorem synRecv_of_outcome_taken {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : ce_of net dg = ok ce)
    (hce_eq : segIn.facts.ce = ce)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hseg_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hsegrel : SegRel sg seg)
    (hnc : ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival →
      crossingSynAck inc.proto y = false)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c'))
    (hce' : ce' = true → ce = true)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c'))
    (hO : TcpLayerTopHandshakeSynRecvClassifyEnv.Outcome mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
      { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival sg sack sack_len reply)
    (hprocTaken : SynRecvProcArmTaken)
    (hchallenge : row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnetI : network inc.pair = some (netSwap (netOf net)) := by
    rw [TcpLayerTopHandshakeSynRecvArmOtherRx.pair_of_front F hft hm]; exact hnet_pair _ _
  have hrecvAll : ∀ {x : Rx},
      RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x →
      ∀ net', network inc.pair = some net' →
        RecvOk net' (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro x hx net' hn'; rw [hnetI] at hn'; obtain rfl := Option.some.inj hn'; exact hx
  have hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood := by
    intro hs; rw [hret] at hs; cases hs
  have hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro hfull; cases wr with | false => exact hrw hfull | true => exact absurd ⟨hfull, rfl⟩ hnot
  cases hO with
  | nonProc act ceHon throttled hnone hact hrecv hrow hece hreply hwithheld =>
    subst hnone
    have checkedThrottle := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } segIn.bytes (arrOf srcA dstA segIn seg).arrival act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hchallenge.1 hchallenge.2.1 hchallenge.2.2 (fun hs => (hwithheld hs).2.2)
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    have hle : row.now.val ≤ eff.val := by
      have := hRel.clock_inv.row_now_le at_ row hslot; rw [F.eff_eq]; omega
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        c' = TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm :=
      ⟨_, _, _, _, _, hrow.eq⟩
    have htk := TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen
      (by show row.state ≠ .Listen; rw [hsr]; exact conn.State.noConfusion)
    have harr := htake_arr _ _ htk
    obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg)
        F hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair act ceHon rs.queued none
    have hon_of : row.agreed.stamps = conn.Stamps.On → rxTsOn { row with now := eff } = true := by
      intro hst; show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    obtain ⟨hR1, hAt1, hOT1⟩ := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel
      (x := openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        act ceHon rs.queued none throttled)
      (m := segIn.ip)
      (s' := { ({ s2 with rows := back2 (some (TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm)) } :
        Tcp M Bf Rn Rw Ow) with
          reports_owed := (TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm).reports.pending || s2.reports_owed })
      hRel hR hRows hNB hDue hslot hft (by rw [hsr]; exact conn.State.noConfusion)
      (by rw [env.phase]; intro h0; cases h0) hcs_nm hm hact.symm (hnc _ rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hxt hb hfits hretR hdisp checkedThrottle
      (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecv)
      (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
      F.owed F.owed_start F.owed_len F.key_eq F.turn
      (by
        show (row.reports.pending || s2.reports_owed) = s.reports_owed
        rw [F.reports_owed]
        cases hp : row.reports.pending with
        | false => rfl
        | true =>
          cases hro : s.reports_owed with
          | true => rfl
          | false =>
            have := hRel.host_queue.reports_owed_sound hro at_ row hslot
            rw [hp] at this; cases this)
      F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl hrow.challenge_le (by show eff.val ≤ s2.clock.val; rw [F.clock2])
      hle hrow.deferred hrow.cold hrow.owes_mono hrow.ack_mono
      (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2)
      (by
        intro hst tc htc
        have hT := tsState_snoc_open_stay inc.agreed inc.proto { row with now := eff }
          (TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm) _
          (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
          env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _) (hon_of hst) tc htc
        have hts := hm.ts_sync hft hst
        obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 (by rw [hsr]; exact conn.State.noConfusion))
        have h6 := hts.2.2.2.2.2.2 tc0 htc0
        exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩)
      (by
        show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
        rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
        simp only [openRxWithThrottle, openRx]
        have hece' : ece = (row.ecn.ece_owed || ceHon) := hece
        have hbeq : (act == .process) = false := by simpa using hne
        cases ceHon with
        | true => simp [hece']
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
          rw [hece', Bool.or_false]
          exact (hm.ecn_sync hft).2.2.2.1)
    exact ⟨_, _, harr, hR1, hAt1, hOT1⟩
  | reset hnone hrecv _ _ _ _ hrow =>
    subst hnone
    obtain ⟨_, hcold, m, rs', hc', hm0, _, _⟩ := hrow
    subst hc'
    have hne_cl : row.state ≠ .Closed := by rw [hsr]; exact conn.State.noConfusion
    have hlive : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
    have hwf := hRows.slot_wf at_ row hslot
    have htk := TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen
      (by show conn.State.Closed ≠ .Listen; exact conn.State.noConfusion)
    have harr := htake_arr _ _ htk
    obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg)
        F hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .reset false rs.queued none
    obtain ⟨hR1, hAt1, hOT1⟩ := TcpLayerTopDataArriveRst.arrive_reset_step_rel
      (x := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .reset false
        rs.queued none)
      (m := segIn.ip)
      (row' := refusedRow { row with now := eff } m rs')
      (s' := { ({ s2 with rows := back2 (some (refusedRow { row with now := eff } m rs')) } :
        Tcp M Bf Rn Rw Ow) with
          reports_owed := (refusedRow { row with now := eff } m rs').reports.pending || s2.reports_owed })
      hRel hR hRows hNB hDue hslot hft (by rw [hsr]; exact conn.State.noConfusion)
      (by rw [env.phase]; intro h0; cases h0) hcs_nm hm rfl
      hxt hb hfits hretR hdisp (by simp [ChallengeArrivalOk, openRx])
      (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecv)
      (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
      F.owed F.owed_start F.owed_len F.key_eq F.turn rfl
      F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
      rfl rfl (by show (match row.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) = false; rw [hlive])
      rfl (fun h0 => hRel.host_queue.advice_owed_sound h0 at_ row hslot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      env.challenge_le rfl (Or.inr ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.1)
      (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.2.1)
      rfl rfl rfl rfl rfl rfl hm0 hcold
      (by show eff.val ≤ s2.clock.val; rw [F.clock2])
    exact ⟨_, _, harr, hR1, hAt1, hOT1⟩
  | toListenPassive hnone hrecv hpassive hnotw hrow =>
    subst hnone
    let x : Rx := openRx { row with now := eff } eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival .toListen false rs.queued none
    exact TcpLayerTopHandshakeSynRecvArmListen.arm_toListen_passive_taken
      (x := x) F hRel hR hRows hNB hDue hslot hsr sendMax hpassive hnotw hcs_nm hm
      hbelow_eq hloc_eq hretRoute htake_arr hwr hopen rfl rfl rfl rfl
      (by simp [ChallengeArrivalOk, x, openRx]) (hrecvAll hrecv) hrow
  | toListenRestore hnone hrecv hreopen hrow =>
    subst hnone
    let x : Rx := openRx { row with now := eff } eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival .toListen false rs.queued none
    obtain ⟨hb, hfits, hretR, hdisp, hxt⟩ := TcpLayerTopHandshakeSynRecvArmListenBase.arm_inputs
      (x := x) F hR hRows hft hm hbelow_eq hloc_eq hretRoute rfl rfl rfl
    have hneClosed : row.state ≠ .Closed := by rw [hsr]; exact conn.State.noConfusion
    have active : ActiveRowInc mem laws s cs l at_ row inc :=
      ⟨hslot, hneClosed, by rw [hcs_nm]; simp, hm⟩
    obtain ⟨_, _, sv, _, _, present, _, saved⟩ :=
      TcpLayerTopHandshakeSynRecvEndNextResumed.savedTw_of_rowsInv hRows active hreopen
    have restoreWf : TcpLayerTopTimersTickSlot.SavedRestoreWf sv row.now.val := by
      have body := saved
      unfold TcpLayerTopHandshakeSynRecvEndNextResumed.SavedTw TcpLayerTopTimersTickSlot.ReopenBody at body
      dsimp only at body
      repeat (first | exact body | replace body := body.2)
    have noProbe : sv.keep_alive_owed = .No := restoreWf.probe_clear
    let timed := { row with now := eff }
    obtain ⟨mask, restore, hmask, refresh⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst timed sv present
    rw [restore] at hrow; obtain rfl := ok_inj hrow
    have hcold : ColdMaskSound (TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow timed sv mask) :=
      (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ refresh).2
    obtain ⟨presentStamp, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
    have hspec := (F.take_spec hsr false presentStamp ecr hmarks hwr).2 (fun h0 => by cases h0.2)
    let tos := (TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow timed sv mask).tos &&& 252#u8
    have hrm : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow timed sv mask) tos row.settings.hop_limit :=
      ⟨(fun h0 => by rcases h0 with h0 | h0 <;> cases h0),
        fun _ => ⟨TcpLayerTopHandshakeSynRecvArmRstItem.tx_tos_rst_spec _ _ _ _ _, rfl⟩⟩
    have htk := (hspec .None _ tos _ _ hopen hrm
      ⟨(fun h0 => by have h1 := h0.2; cases h1), fun _ => rfl⟩).1 rfl
    have hn : row.now.val ≤ eff.val :=
      Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [F.eff_eq]; exact Nat.le_max_right _ _)
    have hclk2 : s2.clock.val = max now.val s.clock.val := by rw [F.clock2]; exact F.eff_eq
    have hrep : (row.reports.pending || s2.reports_owed) = s.reports_owed :=
      TcpLayerTopHandshakeSynRecvArmListenBase.reports_back hRel.host_queue hslot _ F.reports_owed
    have htimes : ∀ pre prev, cs (slotRecordId at_ row) = pre ++ [prev, inc] →
        ∀ ev ∈ prev.proto, ev.time ≤ eff.val := by
      intro pre prev hcs ev hev
      have hprev : prev ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
      have hent := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR
        hRel.clock_inv.host_time_le hm.in_names prev hprev
      have hle := TcpLayerTopHandshakeSynRecvArmListenTimes.proj_time_le hent ev hev
      rw [F.eff_eq]; exact Nat.le_trans hle (Nat.le_max_right _ _)
    refine ⟨_, [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip],
      htake_arr _ _ htk, ?_⟩
    exact TcpLayerTopHandshakeSynRecvEndNextCases.arrive_toListen_restore_step_rel
      sv mask present hRel hR hRows hNB hDue hslot hsr hreopen hcs_nm hm rfl hxt hb hfits hretR hdisp
      (by simp [ChallengeArrivalOk, x, openRx]) (hrecvAll hrecv) hclk2 F.owed F.owed_start F.owed_len
      F.key_eq F.turn hrep F.advice_owed F.deferred_mask F.deferred_at (F.back_count _)
      (F.back_other _) eff hn (Nat.le_of_eq (congrArg UScalar.val F.clock2).symm) (F.back_at _) noProbe
      hmask (fun pre prev hcs => ⟨TcpLayerTopHandshakeSynRecvArmListenTimes.rxs_dropLast_time_le (htimes pre prev hcs),
        TcpLayerTopHandshakeSynRecvArmListenTimes.lastKeepAliveTime_dropLast_le (htimes pre prev hcs)⟩) hcold
  | replyRst hreply hrecv _ hrow hack hrst0 hrange =>
    subst hreply; subst hrow
    have hflags := hsegrel.flags
    have hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hflags]; exact hrst0
    have hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hflags]; exact hack
    have hle2 : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length := by
      rw [F.owed_len, F.owed]; exact hRel.clock_inv.owed_len_le
    have hroom2 := TcpLayerTopHandshakeSynRecvArmRstRoom.room_of_replyRst laws s2 at_
      { row with now := eff } sg wr F.at2 hsr hrstF hackF hrange hrw hnot hle2
    have hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
      rw [F.owed_len, F.owed] at hroom2; exact hroom2
    have hclk := hRel.clock_inv
    have heff_le : s.clock.val ≤ eff.val := by rw [F.eff_eq]; exact Nat.le_max_right _ _
    have hn : row.now.val ≤ eff.val := Nat.le_trans (hclk.row_now_le at_ row hslot) heff_le
    have hpair : (arrOf srcA dstA segIn seg).pair = inc.pair := F.pair_eq.trans (hm.pair_eq hft)
    obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
    let c1' : conn.Conn Bf Rn := { row with now := eff, owes := row.ack_owed || row.owes }
    let s3 : Tcp M Bf Rn Rw Ow := { s2 with rows := back2 (some c1') }
    let s3' : Tcp M Bf Rn Rw Ow := { s3 with reports_owed := c1'.reports.pending || s3.reports_owed }
    obtain ⟨s4, howe, rowsEq, keyEq, turnEq, _, _, reportsEq, adviceEq, maskEq, atEq, startEq,
      hcap4, _, hsome4⟩ :=
      TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws s3'
        (by show 0 < ((owedLaw laws).view s2.owed).length; rw [F.owed]; exact hclk.owed_cap_pos)
        (by show ((owedLaw laws).view s2.owed).length ≤ Usize.max / 2; rw [F.owed]; exact hclk.owed_cap_ok)
        (by show s2.owed_start.val < ((owedLaw laws).view s2.owed).length; rw [F.owed, F.owed_start]; exact hclk.owed_start_lt)
        (by show s2.owed_len.val < ((owedLaw laws).view s2.owed).length; rw [F.owed, F.owed_len]; exact hroom)
        ends (.Reset sg.ack) (row.tos &&& 252#u8) row.hop_limit present
        (TcpLayerTopCloseSpec.resetTimestampValue c1') ecr
    obtain ⟨hlen4, hold4, item, hnew4, hie, hit, hih, hip, hiv, hiec, hiseq, hiack, hifl⟩ :=
      hsome4 (fun h0 => by cases h0)
    have hnot_full : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ false = true) :=
      fun h0 => by cases h0.2
    have hrw' : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
        Tcp.row_would_owe_reset mem s2 at_ sg = ok false := fun h0 => by
      exfalso; have h1 := congrArg UScalar.val h0; rw [Slice.len_val, F.owed, F.owed_len] at h1; omega
    have hmarksR : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c1' (row.tos &&& 252#u8) row.hop_limit := by
      have hst1 : c1'.incarnation.state = .SynReceived := hsr
      refine ⟨fun h0 => ?_, fun _ => ⟨TcpLayerTopHandshakeSynRecvArmRstItem.tx_tos_rst_spec _ _ _ _ c1', rfl⟩⟩
      rw [hst1] at h0; rcases h0 with h0 | h0 <;> cases h0
    have hsettle : TcpLayerTopHandshakeSynRecvTake.SettleStep mem s3 at_ { row with now := eff } c1' s3 :=
      ⟨fun h0 => absurd h0.2 (by show row.state ≠ .Listen; rw [hsr]; exact conn.State.noConfusion), fun _ => rfl⟩
    have htake := ((SynRecvFront.take_spec F hsr false present ecr hmarks hrw').2 hnot_full
      (.Reset sg.ack) c1' (row.tos &&& 252#u8) row.hop_limit s3 hopen hmarksR hsettle).2 s4
      (fun h0 => by cases h0) howe
    have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s4) :=
      TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s s4 now proto dg haddr hnet_of
        hbytes hsyns hce (by rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact htake) hunicast
    have h4clk : s4.clock = eff := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock howe).trans F.clock2
    have h4rep : s4.reports_owed = s.reports_owed := by
      rw [reportsEq]; show (row.reports.pending || s2.reports_owed) = s.reports_owed
      rw [F.reports_owed]
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false => have := hRel.host_queue.reports_owed_sound hro at_ row hslot; rw [hp] at this; cases this
    have hview : (owedLaw laws).view s3'.owed = (owedLaw laws).view s.owed := congrArg (owedLaw laws).view F.owed
    have hstart3 : s3'.owed_start = s.owed_start := F.owed_start
    have hlen3 : s3'.owed_len = s.owed_len := F.owed_len
    rw [hview, hstart3, hlen3] at hold4 hnew4
    rw [hview] at hcap4
    rw [hlen3] at hlen4
    let x : Rx := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
      .replyRst false rs.queued none
    have hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now := F.clock_eq.symm
    have hb : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input segIn.ip)) := by
      rw [hbelow_eq, ← hpair, show x.input segIn.ip = segIn from
        TcpLayerTopHandshakeSynRecvArmOtherRx.input_arrOf _ _ _ _ _ _ _ _ _ _ F.source_eq]; rfl
    have hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
        x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
        segIn.ip.localAddress = inc.pair.localSocket.address := by rw [← hpair]; exact ⟨rfl, rfl, hloc_eq⟩
    have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) := by
      have hd := (F.dispatch cs hR hRows).1; rw [hpair] at hd; exact hd
    have hq : ∀ rs', receiveState inc.agreed inc.proto = some rs' → x.d.queued = rs'.queued := by
      intro rs' h0; rw [env.rcv] at h0; obtain rfl := Option.some.inj h0; rfl
    have hts : row.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
          tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
          tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < eff.val - row.recv_cold.ts_recent_at.val) ∧
          row.last_ack_sent.val ≤ row.recv.next.val ∧
          row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 := by
      intro hon tc htc
      have hon' : rxTsOn { row with now := eff } = true := by
        show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hon]
      have hsync := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto
        { row with now := eff } { row with now := eff } x
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
        env.ts_some env.ts_sync rfl (by intro h0; cases h0) rfl rfl rfl (Nat.le_refl _) hon' tc htc
      obtain ⟨hsome, -, -, -, -, -, hall⟩ := hm.ts_sync hft hon
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hsome (by rw [hsr]; exact conn.State.noConfusion))
      obtain ⟨-, -, -, -, a5, a6⟩ := hall tc0 htc0
      exact ⟨hsync.1, hsync.2.1, hsync.2.2.1, hsync.2.2.2, a5, a6⟩
    have hece : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true := by
      have h0 : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
        rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
        simp only [show x.d.ceHonored = false from rfl, show (x.d.action == RxAction.process) = false from rfl,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [h0]; exact (hm.ecn_sync hft).2.2.2.1
    have htsv := TcpLayerTopHandshakeSynRecvArmRstItem.resetTsval_ok (c := c1')
      (t := (tcpHostForm config.receive_bytes key).clock l now)
      hRows hslot hm hft (by rw [hsr]; intro h0; cases h0) hnetI hfits.1 hfits.2.1 rfl rfl rfl
      F.clock_eq.symm
    have hitem := TcpLayerTopHandshakeSynRecvArmRstItem.owedItem_replyRst_ts item x segIn.ip
      ((tcpHostForm config.receive_bytes key).clock l now) present ecr
      (TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x]))
      hm hft hnetI (by rw [hie]; exact F.row_ends.symm) hit hih hip hiv hiec
      (by show seg.header.ack = UInt32.ofNat item.seq.val; rw [hseg_hdr, hiseq, F.sg_fields.2.1])
      hiack hifl hfits.1 hfits.2.1
    have hipf := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
      inc.pair.localSocket.address (entries inc.log ++ [.received x segIn.ip])
    obtain ⟨hrel4, hat4, hon4⟩ := TcpLayerTopHandshakeSynRecvRstArm.arrive_replyRst_synRecv_step_rel
      (s' := s4) (x := x) (m := segIn.ip)
      (stamp := TcpLayerTopHandshakeSynRecvArmRstItem.rstStamp present ecr)
      (more := TcpLayerTopHandshakeSynRecvArmRstItem.rstMore inc x segIn.ip)
      (item := item) (b := .Upward (.Transport proto dg))
      (tsval := UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c1').val)
      hRel hR hRows hNB hDue hslot hsr hcs_nm hm hnetI rfl hack (fun _ => htsv.1.imp id fun h0 => ⟨h0.1, h0.2 _⟩) (fun _ => htsv.2)
      (hnc x rfl) hq hxt hb hfits
      hretRoute hdispatch (by simp [x, ChallengeArrivalOk, openRx]) hrecv eff hn
      (Nat.le_of_eq (by rw [h4clk])) hts hece rfl hipf (by rw [h4clk]; exact F.eff_eq)
      (startEq.trans F.owed_start) hcap4 hlen4 hroom hold4 hnew4 hitem
      (keyEq.trans F.key_eq) (turnEq.trans F.turn) h4rep (adviceEq.trans F.advice_owed)
      (maskEq.trans F.deferred_mask) (atEq.trans F.deferred_at)
      (by rw [rowsEq]; exact F.back_count c1') (fun j hj => by rw [rowsEq]; exact F.back_other c1' j hj)
      (by rw [rowsEq]; exact F.back_at c1')
    exact ⟨s4, _, harr, hrel4, hat4, hon4⟩
  | process hverd hflags hact hstep =>
    exact hprocTaken F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq hnet_pair
      htake_arr wr hrw hnot env hnc hopen hce' hgen hverd hflags hact hstep

/-! ## Section 8: Top-level `arrive_synRecv_due_sent` and `arrive_synRecv_due` -/

/-- Named post-tick continuations for `arrive_synRecv_due_sent` — collecting the
observer reads and open arms that the four post-tick branches read on the ticked
host `after`. -/
structure SynRecvDueInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  /-- Phase 4 `TickRecordInputs` for any due sent `SYN-RECEIVED` row of `s` at `effNow s now`. -/
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    SlotSome mem s slot row → row.state = .SynReceived →
    TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row (effNow s now)
  /-- Live TIME-WAIT stay observer facts after an R2 return to TIME-WAIT. -/
  twStay : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
    {c' : conn.Conn Bf Rn} {rx : Rx} {clk : U64},
    TcpTopRel mem laws config key after l' h →
    ActiveRowInc mem laws after cs' l' slot current inc →
    current.state = .TimeWait →
    TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc rx →
    TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc rx
  /-- Live TIME-WAIT challenge-ACK observer facts after an R2 return to TIME-WAIT. -/
  twChallenge : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    ActiveRowInc mem laws after cs' l' slot current inc →
    current.state = .TimeWait →
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val
  /-- Live TIME-WAIT `TakenArriveObl` when either `after.owed_len = 0` or the
  segment carries `RST` (in both cases no arrival can be left `.offered`;
  `arrive_phase3_timeWait`, `arrive_phase3_timeWait_stale`, and
  `arrive_phase3_reopen` each construct `Or.inl` directly). -/
  twTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
    (after.owed_len.val = 0 ∨
      ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = true) →
    TcpTopRel mem laws config key after l' h →
    TargetsRow mem after b slot current hasFin →
    current.state = .TimeWait →
    TcpLayerTopCloseSpec.isTimeWaitDue current (effNow s now) = false →
    current.incarnation.timers.retransmit = seq.FAR →
    current.user_timeout_at = seq.FAR →
    TakenArriveObl mem laws config key after l' h (effNow s now) b
  /-- `Layer.prepare` totality for `0 < owed_len` on the ticked TIME-WAIT host. -/
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopRel mem laws config key after l' h →
    0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now)
  /-- `awaited` arm (`crossing = .Awaited`, taken) on a ticked `SYN-RECEIVED` row. -/
  awaitedTaken : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopRel mem laws config key after l' h →
    after.clock = effNow s now →
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem after slot current → current.state = .SynReceived →
      current.incarnation.send_cold.crossing = .Awaited →
      TakenArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg))
  /-- `synRecv_dispatch`'s `CrossingOffers` premise on a ticked `SYN-RECEIVED` row. -/
  hco : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' →
    RowsInv mem laws config key after cs' l' →
    SlotSome mem after slot current → current.state = .SynReceived →
    (cs' (slotRecordId slot current)).getLast? = some inc →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers current inc.agreed inc.proto
  /-- `synRecv_dispatch`'s `hnc` premise on a ticked `SYN-RECEIVED` row. -/
  hnc : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {slot : Usize} {current : conn.Conn Bf Rn} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    current.incarnation.send_cold.crossing ≠ .Awaited →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    (ourSyns inc.proto).any (·.isInitialSyn) = true → (peerSyns inc.proto).any (·.isSynAck) = true
  /-- `synRecv_dispatch`'s challenge-ACK observer facts on a ticked `SYN-RECEIVED` row. -/
  hchallenge : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val
  /-- Open `Outcome.process` arm (taken) for a ticked quiet `SYN-RECEIVED` row. -/
  hprocTaken : SynRecvProcArmTaken
  /-- The selected row still has only its SYN,ACK in flight after the tick. -/
  sendMax : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {slot : Usize} {current : conn.Conn Bf Rn},
    TcpTopRel mem laws config key after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    current.send.max.val ≤ current.send.iss.val + 1

/-- `TickRecordInputsCs` counterpart of `SynRecvDueInputs`. -/
structure SynRecvDueInputsCs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    SlotSome mem s slot row → row.state = .SynReceived →
    TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now)
  twStay : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
    {c' : conn.Conn Bf Rn} {rx : Rx} {clk : U64},
    TcpTopRel mem laws config key after l' h →
    ActiveRowInc mem laws after cs' l' slot current inc →
    current.state = .TimeWait →
    TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc rx →
    TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc rx
  twChallenge : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    ActiveRowInc mem laws after cs' l' slot current inc →
    current.state = .TimeWait →
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val
  twTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
    (after.owed_len.val = 0 ∨
      ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = true) →
    TcpTopRel mem laws config key after l' h →
    TargetsRow mem after b slot current hasFin →
    current.state = .TimeWait →
    TcpLayerTopCloseSpec.isTimeWaitDue current (effNow s now) = false →
    current.incarnation.timers.retransmit = seq.FAR →
    current.user_timeout_at = seq.FAR →
    TakenArriveObl mem laws config key after l' h (effNow s now) b
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopRel mem laws config key after l' h →
    0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now)
  awaitedTaken : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopRel mem laws config key after l' h →
    after.clock = effNow s now →
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem after slot current → current.state = .SynReceived →
      current.incarnation.send_cold.crossing = .Awaited →
      TakenArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg))
  hco : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' →
    RowsInv mem laws config key after cs' l' →
    SlotSome mem after slot current → current.state = .SynReceived →
    (cs' (slotRecordId slot current)).getLast? = some inc →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers current inc.agreed inc.proto
  hnc : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {slot : Usize} {current : conn.Conn Bf Rn} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    current.incarnation.send_cold.crossing ≠ .Awaited →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    (ourSyns inc.proto).any (·.isInitialSyn) = true → (peerSyns inc.proto).any (·.isSynAck) = true
  hchallenge : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val
  hprocTaken : SynRecvProcArmTaken
  sendMax : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {slot : Usize} {current : conn.Conn Bf Rn},
    TcpTopRel mem laws config key after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    current.send.max.val ≤ current.send.iss.val + 1

/-- **Main theorem (`TickRecordInputsCs` form, sent `<SYN,ACK>`):** a decoded unicast transport
segment arriving for a `SYN-RECEIVED` row whose `<SYN,ACK>` has already been sent and whose timer
is due at `max now s.clock` satisfies `ArriveObl`. -/
theorem arrive_synRecv_due_sent_cs {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (inputs : SynRecvDueInputsCs mem laws config key s l h now) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.iss.val < row.send.max.val ∧
        row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr ⟨hsent, hwake_le, hwake_lt⟩
  -- Set up the datagram reading and wire segment.
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  -- Fall through `Tcp.take` / `Tcp.take_with_ce` to `Tcp.take_general` on `s0`.
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hsr]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max now.val s.clock.val := TcpLayerTopTimersChosen.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  -- Step the clock in the host relation and transfer to `s0`.
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨cs, reads, rows, nb, due⟩ := rel.witness
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0Rows := rowsInv_of_rowsEquiv heq0_stepped steppedRows
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) := by
    unfold Tcp.step_clock; simp [hs0_clk_eq]
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  -- Run the 6-branch Phase 4 due-tick dispatch on `s0`.
  have htickInputs := inputs.tickInputs cs slot row reads rows hslot hsr
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after,
    afterRel, afterReads, afterRows, afterNB, afterDue, atTick, onTimeTick, outcome⟩ :=
    synRecv_arrival_due_tick_cs s0Rel steppedReads s0Rows s0NB s0Due hs0_clk_eq hslot_s0 hsr hsent
      ⟨by rw [heff_val]; exact hwake_le, hwake_lt⟩ htickInputs
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hRel_after : TcpTopRel mem laws config key after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterRel
  have hAt : (tcpHostForm config.receive_bytes key).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes key) l events (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hR_after : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs' := by simpa only [events, List.append_assoc] using afterReads
  have hRows_after : RowsInv mem laws config key after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterRows
  have hNB_after : NotBeforeInv mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterNB
  have hDue_after : DueInv mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterDue
  have hfour_s : HasFourTuple row.state := by rw [hsr]; trivial
  have hofferRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  -- Dispatch on the four post-tick outcomes.
  cases outcome with
  | closed _ hcl =>
    exact finish_synRecv_due_closed_case rel prepare hofferRead haddr hnet hbytes hdec hsg
      hsy ceRead hign hign_sg hunicast hfind hslot hsr hsent (by rw [heff_val]; exact Nat.le_max_left _ _)
      hs0_clk_eq hs0_owed hs0_owed_len s0Rows
      hfind_s0 hslot_s0 htick hframe hslot_after hcl hafter_clk heff_clk hRel_after hAt hOT hpublic
  | listen _ hlis _ _ hport hbound hpassive hnotTwRow =>
    have hfind_after := find_for_after_return_listen steppedReads s0Rows hRows_after hframe hslot_s0
      hsr hpassive hnotTwRow hslot_after hlis hport hbound hfind_s0
    exact finish_synRecv_due_listen_case rel prepare hofferRead haddr hnet hbytes hdec hsg
      hsy hign hign_sg hunicast hfind hslot hsr hsent hs0_clk_eq hs0_owed hs0_owed_len hfind_s0
      htick hframe hfind_after hslot_after hlis hafter_clk heff_clk hRel_after hAt hOT hpublic
  | timeWait _ htw hnowEq hnotTwDue hrtoFar hutFar hends hnotWake hnotFar =>
    have hfour_tw : HasFourTuple current.state := by rw [htw]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_tw
      hends hfind_s0
    have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current
        ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
        hfind_after, hslot_after, rfl⟩
    have hnotEst : current.state ≠ .Established := by rw [htw]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [htw]; exact conn.State.noConfusion
    by_cases hposRst : 0 < s.owed_len.val ∧ ((sg.flags &&& arrive.RST) != 0#u8) = false
    · -- `0 < s.owed_len.val` and `RST = false`: use `arrive_phase3_timeWait_live` on `after` and lift.
      have hclk_if : (if effNow s now > after.clock then effNow s now else after.clock) = effNow s now := by
        rw [hafter_clk]; simp
      have hnot_tw_if : TcpLayerTopCloseSpec.isTimeWaitDue current
          (if effNow s now > after.clock then effNow s now else after.clock) = false := by
        rw [hclk_if]; exact hnotTwDue
      have hnot_ut_if : ¬ (current.user_timeout_at.val < seq.FAR.val ∧
          current.user_timeout_at.val ≤ (if effNow s now > after.clock then effNow s now else after.clock).val) := by
        rw [hutFar]; intro h0; exact Nat.lt_irrefl _ h0.1
      have hunicast_b : TcpLayerTopCloseArriveCommon.DestinationUnicast (.Upward (.Transport proto dg)) := by
        intro p' d' s' d2' n' heq ha' hn'
        injection heq with hu; injection hu with hp hd; subst p'; subst d'
        rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
        rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
        exact hunicast
      have hoffer_after : ∀ cs1 inc1, ActiveRowInc mem laws after cs1 (l ++ events) slot current inc1 →
          current.settings.offer_timestamps = tsOfferSetting inc1.agreed (entries inc1.log) inc1.start.isReopened :=
        fun _ inc1 hact => hact.2.2.2.settings_reads.1
      have htwLive : ArriveObl mem laws config key after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) :=
        TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait_live mem laws config key (effNow s now)
          (.Upward (.Transport proto dg)) hRel_after htarg_after htw hnot_tw_if hnot_ut_if hunicast_b
          hrtoFar hoffer_after (inputs.prepareAfter hRel_after)
          (fun hroom hzero =>
            TcpLayerTopCloseArriveTwNoRoom.arrive_phase3_timeWait_noRoom mem laws config key
              (effNow s now) (.Upward (.Transport proto dg)) hRel_after htarg_after htw hnot_tw_if
              hnot_ut_if hunicast_b hrtoFar hzero hroom hoffer_after)
          (fun hord =>
            TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait mem laws config key (effNow s now)
              (.Upward (.Transport proto dg)) hRel_after htarg_after htw hnot_tw_if hnot_ut_if hunicast_b
              hrtoFar hoffer_after
              ⟨cs', hR_after, hRows_after, hNB_after, hDue_after,
                fun _ hact => inputs.twChallenge hRel_after hact htw⟩
              hord
              (fun cs1 inc1 c' rx clk hact hstay => inputs.twStay hRel_after hact htw hstay))
      exact arriveObl_of_open_tick_owed_pos hposRst.1 prepare hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWake hnotFar hnowEq hRel_after
        hAt hOT hpublic
        (fun _ => synRecv_sent_controlOnly rel hslot hsr hsent haddr hnet hbytes hdec
          hsg hfind hposRst.2) htwLive
    · -- Either `s.owed_len.val = 0` or `RST = true`: lift `twTakenEmptyQueue` directly via `arriveObl_of_open_tick_taken`.
      have hcond : after.owed_len.val = 0 ∨
          ∀ decoded' seg', TcpLayerTopCloseArriveReopen.ReopenInput mem after (.Upward (.Transport proto dg))
            slot decoded' seg' → ((seg'.flags &&& arrive.RST) != 0#u8) = true := by
        by_cases hpos : 0 < s.owed_len.val
        · right
          have hrstT : ((sg.flags &&& arrive.RST) != 0#u8) = true := by
            cases h0 : ((sg.flags &&& arrive.RST) != 0#u8)
            · exact absurd ⟨hpos, h0⟩ hposRst
            · rfl
          rintro decoded' seg' ⟨proto', dg', src', dst', net', bytes', sy', heq, ha', hn', hb', hd', hs', _, _, _⟩
          injection heq with hu; injection hu with hp hd; subst proto'; subst dg'
          rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
          rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
          rw [hbytes] at hb'; obtain rfl := ok_inj hb'
          rw [hdec] at hd'; obtain rfl := core.result.Result.Ok.inj (ok_inj hd')
          rw [hsg] at hs'; obtain rfl := ok_inj hs'
          exact hrstT
        · left
          have hlen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
          rw [hlen]; omega
      have htaken := inputs.twTakenEmptyQueue hcond hRel_after htarg_after htw hnotTwDue hrtoFar hutFar
      exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
        hnotWake hnotFar hnowEq hRel_after hAt hOT hpublic htaken
  | synRecv _ hsr1 hnowEq hsent1 hends hnotWake hnotFar =>
    have hfour_sr1 : HasFourTuple current.state := by rw [hsr1]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_sr1
      hends hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hsr1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hsr1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := fun hw => hnotWake ⟨hw.1, hw.2⟩
    have hnotWakeMax : ¬ (current.timers.wake.val ≤ max (effNow s now).val after.clock.val ∧
        current.timers.wake < seq.FAR) := by rw [hafter_clk, Nat.max_self]; exact hnotWake
    -- Read the datagram's own metadata and CE bit (same as `connected_synRecv_of_routes`).
    let metadata : CallsBelow Msg → Prop
      | .host (.segment source _ item) =>
          item.facts.returnRoute = none ∧
          item.facts.sourceUnspecified = unspecifiedSource source ∧
          item.facts.ce =
            (if dg.packet.val.length < 2 then false
             else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
               ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
             else (((dg.packet.val.getD 1 0#u8).val % 4) == 3))
      | _ => True
    have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
      rw [← below]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
    have ceSpec := TcpLayerTopDataArrivePrep.ce_of_spec net dg
      (TcpLayerTopHandshakeSynRecvConnected.ipVersion dg src dst net haddr hnet)
    have ceEq : input.facts.ce = ce := by rw [ceInput]; exact ok_inj (ceSpec.symm.trans ceRead)
    -- Build `SynRecvFront` on the ticked host `after` at `effNow s now`.
    obtain ⟨eff', after0, after2, back2, sg', ends', F⟩ :=
      TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front (effNow s now) dg src dst net bytes sy ce
        input decoded wireSeg slot current hRel_after hnet hdec hsy hign hfind_after hslot_after hsr1
        hnotWakeMax hrec_raw hseg_hdr inputBytes sourceMatch (broadcast.trans hunicast) broadcast
        sourceValid pairNet
    have htake_arr_after : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        (if ce then Tcp.take_with_ce mem after net bytes sy true (effNow s now)
         else Tcp.take mem after net bytes sy (effNow s now)) = ok (r, s') →
        (tcpTakes mem).arrive after (effNow s now) (.Upward (.Transport proto dg)) = ok (.Done, s') := by
      intro r s' ht
      refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem after s'
        (effNow s now) proto dg haddr hnet hbytes hsy ceRead ?_ hunicast
      rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
    obtain ⟨inc', hgl', hm', -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows_after hslot_after hfour_sr1
    obtain ⟨init', hcs_nm'⟩ := List.getLast?_eq_some_iff.mp hgl'
    have hwf' := (hRows_after.slot_wf slot current hslot_after).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour_sr1
    have huna' : current.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      have hmax_lt := hwf'.2.2.2.2.1
      have : current.send.una.val ≤ current.send.max.val := Nat.le_trans hwf'.2.2.1 hwf'.2.2.2.1
      omega
    obtain ⟨wr, hwr_ok⟩ : ∃ wr, Tcp.row_would_owe_reset mem after2 slot sg' = ok wr := by
      obtain ⟨b, hb, _⟩ :=
        TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
          mem after2 slot { current with now := eff' } sg' F.at2 hsr1 huna'
      exact ⟨b, hb⟩
    have hrw : after2.owed_len = Slice.len ((owedLaw laws).view after2.owed) →
        Tcp.row_would_owe_reset mem after2 slot sg' = ok wr := fun _ => hwr_ok
    by_cases hU : after2.owed_len = Slice.len ((owedLaw laws).view after2.owed) ∧ wr = true
    · -- Full reset ring and row would owe reset -> Untaken (`0 < s.owed_len.val` holds!).
      obtain ⟨hfull2, rfl⟩ := hU
      have hpos_s : 0 < s.owed_len.val := by
        have hlenEq : after2.owed_len = s.owed_len := F.owed_len.trans (hframe.owed_len.trans hs0_owed_len)
        have howedEq : (owedLaw laws).view after2.owed = (owedLaw laws).view s.owed :=
          congrArg (owedLaw laws).view (F.owed.trans (hframe.owed.trans hs0_owed))
        have h1 := congrArg UScalar.val hfull2
        rw [Slice.len_val, hlenEq, howedEq] at h1
        rw [h1]; exact rel.clock_inv.owed_cap_pos
      have huntaken := TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken F hRel_after
        hslot_after hsr1 (inputs.prepareAfter hRel_after) hfull2 hwr_ok hrec_raw hseg_hdr inputBytes
        below htake_arr_after
      have hnoRst' : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        have hflEq : sg'.flags = sg.flags := F.sg_fields.2.2.1.trans hsg_fl.symm
        rw [← hflEq]
        unfold Tcp.row_would_owe_reset at hwr_ok
        rw [F.at2, bind_ok] at hwr_ok
        dsimp only at hwr_ok
        rw [has_flag] at hwr_ok
        cases h0 : ((sg'.flags &&& arrive.RST) != 0#u8)
        · rfl
        · simp [h0] at hwr_ok
      exact arriveObl_of_open_tick_owed_pos hpos_s prepare hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hRel_after
        hAt hOT hpublic
        (fun _ => synRecv_sent_controlOnly rel hslot hsr hsent haddr hnet hbytes hdec
          hsg hfind hnoRst') huntaken
    · -- Taken on `after`: split on `crossing = .Awaited`, else classify `arrive_open_with`!
      by_cases hawaited : current.incarnation.send_cold.crossing = .Awaited
      · have htaken : TakenArriveObl mem laws config key after (l ++ events) h (effNow s now)
            (.Upward (.Transport proto dg)) :=
          inputs.awaitedTaken hRel_after hafter_clk proto dg src dst net bytes decoded sy slot current
            haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hsr1 hawaited
        exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
          hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
          hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken
      · have hn' : current.now.val ≤ eff'.val := by
          rw [F.eff_eq]; exact Nat.le_trans (hRel_after.clock_inv.row_now_le slot current hslot_after)
            (Nat.le_max_right _ _)
        obtain ⟨rs', env'⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows_after hR_after
          hslot_after hsr1 hgl' hm' hsent1 (inputs.hco hRel_after hR_after hRows_after hslot_after hsr1 hgl' hm')
          eff' hn'
        have timedSlot' := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
          (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows_after hslot_after) hn'
        obtain ⟨reply', c'', hopen'⟩ :=
          TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
            { current with now := eff' } decoded sg' bytes ends' ce eff' hsr1 timedSlot' F.text_fit F.text_limit
        obtain ⟨sack, sackLen, ce', hgen_eq, hce', -⟩ :=
          TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            { current with now := eff' } decoded sg' bytes ends' ce eff' hsr1 hawaited
        have hgen' : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { current with now := eff' } sg' bytes sack sackLen ce' =
              ok (reply', c'') := by rw [← hgen_eq]; exact hopen'
        obtain ⟨hseq', hack', hflags', hwin', hurg', _, htext', hstamp'⟩ := F.sg_fields
        have hsegRel' := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg' bytes wireSeg
          (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
          hseq' hack' hflags' hwin' hurg' htext' hstamp' F.text_limit
        have hrecvR' : Received (netSwap (netOf net)) input.bytes
            (.accept (arrOf src dst input wireSeg).arrival.segment) := by
          rw [inputBytes]; exact received_swap _ _ _ hrec_raw
        have hdisc' : (discardsSyn (arrOf src dst input wireSeg).arrival ||
            ((arrOf src dst input wireSeg).arrival.segment.header.flags.syn &&
              (netSwap (netOf net)).localGroup)) = false := by
          rw [F.disc, Bool.false_or]
          have localUnicast := (Bool.or_eq_false_iff.mp hunicast).2
          rw [localUnicast, Bool.and_false]
        have ordinary : ∀ y : Rx, y.arrival = (arrOf src dst input wireSeg).arrival →
            crossingSynAck inc'.proto y = false := by
          intro y _
          cases initial : (ourSyns inc'.proto).any (·.isInitialSyn) with
          | false => exact TcpLayerTopRowReads.crossingSynAck_false_of_no_initialSyn y initial
          | true =>
            rw [TcpProtoSpec.Progress.crossingSynAck_eq_peerSyns,
              inputs.hnc hRel_after hslot_after hsr1 hawaited hm' initial]
            simp
        have htaken : TakenArriveObl mem laws config key after (l ++ events) h (effNow s now)
            (.Upward (.Transport proto dg)) := by
          rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
              (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env' eff'.val input.bytes
              (arrOf src dst input wireSeg).arrival hsegRel' rfl hrecvR' hdisc' hsent1
              (fun y hy _ _ _ cross => absurd cross (by rw [ordinary y hy]; decide)) hgen' with
              ⟨classified, _⟩ | crossing
          · exact synRecv_of_outcome_taken F hRel_after hR_after hRows_after hNB_after hDue_after
              hslot_after hsr1 (inputs.sendMax hRel_after hslot_after hsr1) hcs_nm' hm'
              haddr hnet hbytes hsy ceRead ceEq hunicast
              (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr_after
              wr hrw hU env' hsegRel' ordinary hopen' hce' hgen' classified
              inputs.hprocTaken (inputs.hchallenge hRel_after hslot_after hsr1 hm')
          · exact (hawaited crossing.awaited).elim
        exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
          hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
          hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken

/-- **Main theorem (sent `<SYN,ACK>`):** legacy `SynRecvDueInputs` wrapper around
`arrive_synRecv_due_sent_cs`. -/
theorem arrive_synRecv_due_sent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (inputs : SynRecvDueInputs mem laws config key s l h now) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.iss.val < row.send.max.val ∧
        row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) :=
  arrive_synRecv_due_sent_cs rel prepare
    { tickInputs := fun cs slot row reads rows hslot hsr =>
        (inputs.tickInputs cs slot row reads rows hslot hsr).toCs l rows hslot
      twStay := inputs.twStay
      twChallenge := inputs.twChallenge
      twTakenEmptyQueue := inputs.twTakenEmptyQueue
      prepareAfter := inputs.prepareAfter
      awaitedTaken := inputs.awaitedTaken
      hco := inputs.hco
      hnc := inputs.hnc
      hchallenge := inputs.hchallenge
      hprocTaken := inputs.hprocTaken
      sendMax := inputs.sendMax }

/-- **Wrapper matching `connected_synRecv_of_routes`'s `due` parameter verbatim:**
dispatches unsent rows (`send.max ≤ send.iss`) to `unsent` and sent due rows to
`arrive_synRecv_due_sent`. -/
theorem arrive_synRecv_due {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsent : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (inputs : SynRecvDueInputs mem laws config key s l h now) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr hwake
  by_cases hsent : row.send.iss.val < row.send.max.val
  · exact arrive_synRecv_due_sent rel prepare inputs proto dg src dst net bytes decoded sy slot row
      haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr ⟨hsent, hwake⟩
  · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hsr (Nat.le_of_not_gt hsent)

#print axioms synRecv_controlOnly_of_rto_or_ack
#print axioms synRecv_controlOnly_of_sent_or_ack
#print axioms synRecv_sent_controlOnly
#print axioms synRecv_next_listener
#print axioms find_for_after_same_ends
#print axioms find_for_after_return_listen
#print axioms take_general_obsEq_of_open_tick
#print axioms arriveObl_of_open_tick_taken
#print axioms arriveObl_of_open_tick_owed_pos
#print axioms synRecv_arrival_due_tick_cs
#print axioms synRecv_arrival_due_tick
#print axioms finish_synRecv_due_closed_case
#print axioms finish_synRecv_due_listen_case
#print axioms synRecv_of_outcome_taken
#print axioms arrive_synRecv_due_sent_cs
#print axioms arrive_synRecv_due_sent
#print axioms arrive_synRecv_due

end TcpLayerTopHandshakeSynRecvDue
