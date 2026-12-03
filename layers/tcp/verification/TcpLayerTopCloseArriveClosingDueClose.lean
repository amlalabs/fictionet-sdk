import TcpLayerTopCloseArrivalInputs
import TcpLayerStepClock
import TcpLayerTopCloseArriveDue
import TcpLayerTopCloseArriveTwListener
import TcpLayerTopCloseArriveFinAckRfc
import TcpLayerTopTimersTickCloseIdle
import TcpLayerTopTimersTickCloseR2
import TcpLayerTopTimersTickRtoOk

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue TickDeferredReceipt)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingDueClose

private theorem slot_row_eq {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {s : Tcp M Bf Rn Rw Ow Ls}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

private theorem has_flag (flags flag : U8) :
    arrive.has flags flag = ok ((flags &&& flag) != 0#u8) := by
  unfold arrive.has
  simp [lift]

/-- The waiting-deferred-first-send conditions under which `output.Conn.tick`
enters `output.Conn.retransmit_timeout` with `SND.UNA = SND.MAX`: either the
retransmission timer fires with no ECN hold (`TickDeferredDue`), or an ECN
timer hold releases a retained first handoff whose restored deadline is already
reached (`TickHeldDeferred ∧ DeferredDeadlineDue`). -/
def ClosingDeferredDue {B E : Type} (row : conn.Conn B E) (eff : U64) : Prop :=
  TickDeferredDue row eff ∨ (TickHeldDeferred row eff ∧ DeferredDeadlineDue row eff)

/-- The row-level condition under which `output.Conn.tick` (and hence
`Tcp.tick_row_for_take`) closes a `CLOSING` or `LAST-ACK` row at `eff`. -/
def ClosingTickCloses {B E : Type} (row : conn.Conn B E) (eff : U64) : Prop :=
  (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∧
  (((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row eff) ∨
   (TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff ∧
      (row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
      row.send.una.val < row.send.max.val ∧ R2Hit row eff) ∨
   (ClosingDeferredDue row eff ∧ R2Hit row eff))

/-- A second `find_for` match after the selected `CLOSING` or `LAST-ACK` row
closes is a listener at a different slot: any matching connection at an
untouched slot would violate `RowsInv.unique_tcb`. -/
theorem closing_next_listener {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i j : Usize} {old closed listener : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {source destination : U16}
    (rows : RowsInv mem laws config key s cs l) (frame : TickFrame mem s after i)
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
theorem closing_public_take_general {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
      TcpTopRel mem laws config key start l h ∧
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
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  have readCe : ce_of net dg = ok ce :=
    TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit addresses network
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    .inl (by rcases state with h | h <;> rw [h] <;> trivial)
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now decode find slot fin closing
  let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
  have started : TcpTopRel mem laws config key start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv (s0 := start) (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2⟩ rel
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
    unfold Tcp.take_general; simp only [TcpLayerStepClock.step_clock_ite]
    by_cases later : now > s.clock
    · have notLater : ¬ now > now := Nat.lt_irrefl _
      simp only [effNow, later, ↓reduceIte, notLater, start, bind_ok, uncurry_apply_pair]
    · simp only [effNow, later, ↓reduceIte, lt_irrefl, start, bind_ok, uncurry_apply_pair]
  rw [input]
  exact takes_arrive_of_take_with_ce mem s after now proto dg addresses network datagram syns readCe
    (raw.trans (rerun.trans run)) (unicast _ _ _ _ _ input addresses network)

/-- On any related `LAST-ACK` slot, our FIN has been emitted and is not yet
acknowledged (`lastAck_fin_position`), so `SND.UNA < SND.MAX` holds. -/
theorem lastAck_una_lt_max {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row) (state : row.state = .LastAck) :
    row.send.una.val < row.send.max.val := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have := ((rows.slot_wf i row slot).connected four).edge_lt_limit
  have := ((rows.slot_wf i row slot).connected four).irs_le_next
  have := ((rows.slot_wf i row slot).connected four).irs_min
  have := ((rows.slot_wf i row slot).connected four).keep_alive_from
  have := ((rows.slot_wf i row slot).connected four).last_heard
  have := ((rows.slot_wf i row slot).connected four).max_lt_limit
  have := ((rows.slot_wf i row slot).connected four).max_window_limit
  have := ((rows.slot_wf i row slot).connected four).next_le_edge
  have := ((rows.slot_wf i row slot).connected four).outstanding_since
  have := ((rows.slot_wf i row slot).connected four).receive_shift_le
  have := ((rows.slot_wf i row slot).connected four).rto_max
  have := ((rows.slot_wf i row slot).connected four).rto_min
  have := ((rows.slot_wf i row slot).connected four).send_room
  have := ((rows.slot_wf i row slot).connected four).send_shift_le
  have := ((rows.slot_wf i row slot).connected four).send_window_limit
  have := ((rows.slot_wf i row slot).connected four).una_since
  have := ((rows.slot_wf i row slot).connected four).window_fits_shift
  have := ((rows.slot_wf i row slot).connected four).window_limit
  have := ((rows.slot_wf i row slot).connected four).window_storage
  have hiss_le_una := ((rows.slot_wf i row slot).connected four).iss_le_una
  have huna_le_nxt := ((rows.slot_wf i row slot).connected four).una_le_next
  have hnxt_le_max := ((rows.slot_wf i row slot).connected four).next_le_max
  have hfin_wf := ((rows.slot_wf i row slot).connected four).fin_sent
  obtain ⟨inc, hlast, hm, _⟩ := ((rows.slot_wf i row slot).connected four).matched
  obtain ⟨_, -, -, het0⟩ :=
    (reads.1 (slotRecordId i row) hm.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast)
  have hmax_buf := rows.send_max_le_buf i row slot four
  obtain ⟨at', _, huna_le_at, hmax_eq, _⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_fin_position hm state het0
      hiss_le_una (Nat.le_trans huna_le_nxt hnxt_le_max) hfin_wf hmax_buf
  omega

/-- Every `idle_due` close (`user_timeout_at` reached or `idleUtAtFar`) on a
related slot satisfies either `SND.UNA < SND.MAX` or both user-timeout and
keep-alive configured. -/
theorem idle_close_control_guard {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (idle : (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row eff) :
    row.send.una.val < row.send.max.val ∨
      (row.user_timeout_ms ≠ seq.FAR ∧ row.keep_alive_ms ≠ seq.FAR) := by
  rcases idle with ⟨_, hlt⟩ | hfar
  · obtain ⟨_, _, _, notBefore, _⟩ := rel.witness
    have hne : row.user_timeout_at ≠ seq.FAR := fun he => by
      rw [he] at hlt
      exact Nat.lt_irrefl _ hlt
    obtain ⟨hut_ms, _, hflight_or_ka⟩ := notBefore.user_timeout_valid i row slot hne
    rcases hflight_or_ka with hmax | ⟨hka_ms, _⟩
    · exact .inl hmax
    · exact .inr ⟨hut_ms, hka_ms⟩
  · exact .inl hfar.2.2.2.2.2.1

/-- A non-reset segment targeting a `CLOSING` or `LAST-ACK` row is `controlOnly`
on the pre-arrival log whenever the row's current incarnation has an RTO
position (`earliestRtoPosition ... .isSome = true`, covering both wire-outstanding
data/FIN and a lower-layer-deferred first send) or has both user-timeout and
keep-alive configured. -/
theorem closing_due_controlOnly_of_log {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (guard : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
        (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true ∨
        ((userTimeoutNow (entries inc.log)).isSome = true ∧
         (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true))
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
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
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
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noReset] at nativeRst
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
       ((userTimeoutNow (entries inc.log)).isSome = true ∧
        (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true)) :=
    Or.inr (Or.inr (guard cs reads rows inc last matched))
  rw [belowEq]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [headerEq]; exact rstFalse,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pair ▸ local_, pair ▸ remote,
    by rw [headerEq, ← pair, header]; unfold endsToPair; rw [localPort],
    by rw [headerEq, ← pair, header]; unfold endsToPair; rw [remotePort],
    reason⟩)⟩

/-- A non-reset segment targeting a `CLOSING` or `LAST-ACK` row is `controlOnly`
on the pre-arrival log whenever `SND.UNA < SND.MAX` or both user-timeout and
keep-alive are configured. -/
theorem closing_due_controlOnly {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (guard : row.send.una.val < row.send.max.val ∨
      (row.user_timeout_ms ≠ seq.FAR ∧ row.keep_alive_ms ≠ seq.FAR))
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
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  refine closing_due_controlOnly_of_log rel state (fun _ _ rows0 inc0 _ matched0 => ?_)
    addr network data decode segment find selected noReset
  have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  have := ((rows0.slot_wf i row selected).connected four).max_lt_limit
  have hiss_le_una := ((rows0.slot_wf i row selected).connected four).iss_le_una
  have huna_le_nxt := ((rows0.slot_wf i row selected).connected four).una_le_next
  have hnxt_le_max := ((rows0.slot_wf i row selected).connected four).next_le_max
  have hflight := ((rows0.slot_wf i row selected).connected four).send_room
  rcases guard with hlt | ⟨hut, hka⟩
  · have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched0 four
      hiss_le_una (Nat.le_trans huna_le_nxt hnxt_le_max) (span_of_room hflight)
    change earliestOutstanding inc0.agreed (proj (entries inc0.log)) =
      if row.send.una.val < row.send.max.val then some (UInt32.ofNat row.send.una.val) else none at heo
    rw [ite_eq_left hlt] at heo
    exact .inl (by unfold earliestRtoPosition; rw [heo]; rfl)
  · have hut_some : (userTimeoutNow (entries inc0.log)).isSome = true := by
      rw [matched0.settings_sync.2.2.2.1, ite_eq_right hut]
      rfl
    have hka_true : (keepAliveNow tcpEndpointConfig (entries inc0.log)).1 = true := by
      rw [matched0.settings_sync.2.2.2.2.1]
      exact bne_iff_ne.mpr hka
    exact .inr ⟨hut_some, hka_true⟩

/-- A non-reset segment targeting a `CLOSING` or `LAST-ACK` row whose current
incarnation satisfies `TimerCloseCond ... .r2Timeout` (including a `CLOSING` row
whose deferred first send reached R2) is `controlOnly` on the pre-arrival log,
using the exact `earliestRtoPosition` origin witnessed inside `TimerCloseCond`. -/
theorem closing_due_controlOnly_of_timerCloseCond {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {t : Nat}
    (rel : TcpTopRel mem laws config key s l h)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (r2Cond : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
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
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  refine closing_due_controlOnly_of_log rel state (fun cs reads _ inc last _ => ?_)
    addr network data decode segment find selected noReset
  obtain ⟨_, ⟨y, _, _, origin, _, _, _⟩, _⟩ := r2Cond cs reads inc last
  exact .inl (by rw [origin]; rfl)

/-- `R2RetryMatches` depends on `l` only through `toHostLog l`. -/
theorem r2RetryMatches_of_same_host {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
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
      syn_recv_listen_carried := fun h1 h2 h3 => by
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hm.syn_recv_listen_carried h1 h2 h3
        exact ⟨c1, c2, c3, c4, by rw [← same]; exact c5, c6⟩ }

/-- Second-lookup classification after a closing `tick_row_for_take` on a
selected `CLOSING` or `LAST-ACK` row: either another slot holds a matching
listener, or `find_for` returns `none` and `take_general` continues on the
closed-port path (`restart`, `receiveReset`, or `untaken`). -/
theorem closing_after_closing_tick_lookup {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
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
    unfold Tcp.find_for at find ⊢
    rwa [rowsSame]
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
      have stepAfter : Tcp.step_clock mem after clock = ok (clock, after) := by
        simpa only [effNow, stepped, afterClock, lt_irrefl, ↓reduceIte] using
          step_clock_eq mem after clock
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
theorem finish_closing_after_closing_tick {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow Ls} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool} {rows : Rw}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → Machines.Calls.OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b)
    (startRel : TcpTopRel mem laws config key { s with rows := rows } l h)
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
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now))
    (tick : Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now) = ok (true, after))
    (frame : TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopRel mem laws config key after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes key).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow Ls) now).val)
    (controlOf : ∀ proto dg src dst decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))) :
    ArriveObl mem laws config key s l h now b := by
  let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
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
  have clockBefore : (effNow start now).val = (tcpHostForm config.receive_bytes key).clock l now :=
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
  have atTime' : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by
    rw [← clockBefore]
    exact atTime
  have onTime' : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← clockBefore]
    exact onTime
  rcases lookup with ⟨index, listener, _, slot, listening, found⟩ |
      ⟨unmatched, restart, receiveReset, untaken⟩
  · -- Second lookup found a matching listener at another slot.
    by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
        (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8)
    · exact TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored now (effNow start now)
        proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped
        tick found slot listening ignore clockAfter clockBefore kept atTime onTime publicRun
    · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := by
        by_contra set
        exact ignore (.inl set)
      have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨ (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
        by_contra none
        simp only [not_or, not_not] at none
        exact ignore (.inr ⟨noRst, none.1, none.2⟩)
      have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index =
          ok (some listener) := by
        obtain ⟨_, _, _, read⟩ := slot
        exact read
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
          start net bytes sy ce now (effNow start now) decoded seg i index (stepped start now) after
          listener back ends present echo step decode segment keepSeg stamps findStepped tick found
          mutate listening readEnds ((seg.flags &&& arrive.ACK) != 0#u8) open_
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
          have synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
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
              slot listening noRst noAck synSet usable clockAfter clockBefore kept atTime onTime publicRun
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
              by_contra no
              exact usable (Bool.eq_false_iff.mpr no)
            have opens : open_ = true := by
              simp only [open_, resetBit, synBit, noRst, small, bne_iff_ne.mpr synSet]
              rfl
            exact TcpLayerTopCloseArriveTwListener.finish_listener_zero_mss offerRead now (effNow start now)
              proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped tick
              found slot listening noRst noAck synSet usable (roomOf (by rw [opens, Bool.or_true]))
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
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, resetFlag] at nativeRst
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
theorem closing_tick_for_take_exists {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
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
    have notTw : row.state ≠ .TimeWait := by
      rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
    have twFarFalse : row.incarnation.tw_at_far = false :=
      (notBefore.time_wait_only i row slot notTw).2
    have notFar : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
      rintro ⟨_, hfar⟩
      rw [twFarFalse] at hfar
      cases hfar
    let row0 : conn.Conn Bf Rn := { row with now := if eff > row.now then eff else row.now }
    have run : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row0 := by
      unfold TickRun
      rw [ite_eq_right (fun d => d.elim notWake notFar)]
    have noListen : backToListen row.state row0.state = false := by
      rcases state with h0 | h0 <;> simp [backToListen, row0, h0]
    have spec := tick_row_for_take_spec mem s i eff row row0 back readMut run
    rw [noListen] at spec
    simp only [Bool.false_eq_true, ↓reduceIte] at spec
    exact ⟨stateClosed row0.state, raiseFlags row0 { s with rows := back (some row0) }, spec⟩

/-- Two hosts holding the same `CLOSING` or `LAST-ACK` row at slot `i` agree on
whether `Tcp.tick_row_for_take` closes slot `i` at `eff`. -/
theorem closing_tick_closed_same {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s₁ s₂ after₁ after₂ : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64} {c₁ c₂ : Bool}
    (rel₁ : TcpTopRel mem laws config key s₁ l h)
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
  have noListen : backToListen row.state row1.state = false := by
    rcases state with h0 | h0 <;> simp [backToListen, h0]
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
  rw [noListen] at spec₁ spec₂
  simp only [Bool.false_eq_true, ↓reduceIte] at spec₁ spec₂
  have eq₁ := (Prod.mk.inj (ok_inj (tick₁.symm.trans spec₁))).1
  have eq₂ := (Prod.mk.inj (ok_inj (tick₂.symm.trans spec₂))).1
  exact eq₁.trans eq₂.symm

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
  · rcases waitingShape with ⟨_, afterEq⟩ | ⟨_, _, _, _, _, _, _, _, afterEq⟩ <;>
      rw [afterEq] <;> exact ite_incarnation_state rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterEq, _⟩ := sent
    rw [afterEq]
    exact ite_incarnation_state rfl rfl

/-- Exact bidirectional characterization of when `Tcp.tick_row_for_take` closes
a related `CLOSING` or `LAST-ACK` row (`closed = true ↔ ClosingTickCloses row eff`). -/
theorem closing_tick_closes_iff {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (tick : Tcp.tick_row_for_take mem s i eff = ok (closed, after)) :
    closed = true ↔ ClosingTickCloses row eff := by
  obtain ⟨_, _, rows, notBefore, dueBefore⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore slot
  have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  have notClosed : row.state ≠ .Closed := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have notTw : row.state ≠ .TimeWait := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have notSynRecv : row.state ≠ .SynReceived := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have twFarFalse : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only i row slot notTw).2
  have notFar : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, hfar⟩
    rw [twFarFalse] at hfar
    cases hfar
  have notTwDue : ¬ TcpLayerTopTimersTickReturnRun.TwDue row eff := fun tw => notTw tw.1
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have ⟨_, _, _, slotRead⟩ := slot
  rw [slotRead] at read
  obtain rfl := ok_inj read
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  obtain ⟨row', htick, _, _, hwk⟩ := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff).trans htick
  constructor
  · intro isClosed
    have wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val := by
      by_contra notWake
      let row0 : conn.Conn Bf Rn := { row with now := if eff > row.now then eff else row.now }
      have run0 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row0 := by
        unfold TickRun
        rw [ite_eq_right (fun d => d.elim notWake notFar)]
      have noListen : backToListen row.state row0.state = false := by
        rcases state with h0 | h0 <;> simp [backToListen, row0, h0]
      have spec0 := tick_row_for_take_spec mem s i eff row row0 back readMut run0
      rw [noListen] at spec0
      simp only [Bool.false_eq_true, ↓reduceIte] at spec0
      have closedEq := isClosed.symm.trans (Prod.mk.inj (ok_inj (tick.symm.trans spec0))).1
      exact notClosed ((stateClosed_iff row0.state).mp closedEq.symm)
    have run1 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row' := by
      unfold TickRun
      rw [ite_eq_left (Or.inl wake)]
      exact bumped
    have noListen : backToListen row.state row'.state = false := by
      rcases state with h0 | h0 <;> simp [backToListen, h0]
    have spec1 := tick_row_for_take_spec mem s i eff row row' back readMut run1
    rw [noListen] at spec1
    simp only [Bool.false_eq_true, ↓reduceIte] at spec1
    have row'Closed : row'.state = .Closed :=
      (stateClosed_iff row'.state).mp
        ((Prod.mk.inj (ok_inj (tick.symm.trans spec1))).1.symm.trans isClosed)
    refine ⟨wake, ?_⟩
    by_cases idle : (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
        idleUtAtFar row eff
    · exact .inl idle
    · right
      have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
        ⟨fun x => idle (.inl x), fun x => idle (.inr x)⟩
      obtain ⟨closedIdle, rowI, hidl, _, hcf⟩ := hwk ⟨wake, notTwDue⟩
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
          rcases hreach with ⟨_, hle, hlt, _⟩ | hfar
          · exact noIdle.1 ⟨hle, hlt⟩
          · exact noIdle.2 hfar
      obtain ⟨_, hshape⟩ := hcf' hcf0
      obtain ⟨_, _, _, _, _, _, hIeq⟩ := TcpLayerTopTimersTickCloseR2Row.idle_kept_shape hshape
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
          exact .inr ⟨.inr ⟨⟨⟨notTwDue, wake, noIdle.1, retransmit, notOut, holdRow⟩, hfh⟩, defDead⟩, hr2⟩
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
          exact .inr ⟨.inl ⟨notTwDue, wake, noIdle, retransmit, outstanding, noHold⟩, hr2⟩
  · rintro ⟨wake, reason⟩
    have run1 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row' := by
      unfold TickRun
      rw [ite_eq_left (Or.inl wake)]
      exact bumped
    have noListen : backToListen row.state row'.state = false := by
      rcases state with h0 | h0 <;> simp [backToListen, h0]
    have spec1 := tick_row_for_take_spec mem s i eff row row' back readMut run1
    rw [noListen] at spec1
    simp only [Bool.false_eq_true, ↓reduceIte] at spec1
    have closedEq := (Prod.mk.inj (ok_inj (tick.symm.trans spec1))).1
    rw [closedEq, stateClosed_iff]
    obtain ⟨closedIdle, rowI, hidl, hct, hcf⟩ := hwk ⟨wake, notTwDue⟩
    obtain ⟨closedIdle', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { ({ row with now := if row.now.val < eff.val then eff else row.now } : conn.Conn Bf Rn) with
        owes := true } eff p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI))
    rcases reason with idle | r2Branch
    · have hc1 : closedIdle = true := by
        cases hc : closedIdle
        · exfalso
          obtain ⟨⟨hn1, hn2⟩, _⟩ := hcf' hc
          exact idle.elim hn1 hn2
        · rfl
      rw [hct hc1]
      obtain ⟨_, _, _, hrowI⟩ := hct' hc1
      rw [hrowI]
    · have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
        r2Branch.elim (fun h0 => h0.1) (fun h0 => h0.1.elim (fun d => d.2.2.1)
          (fun d => ⟨d.1.1.2.2.1, fun hfar => d.1.1.2.2.2.2.1 hfar.2.2.2.2.2.1⟩))
      have retransmit : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val :=
        r2Branch.elim (fun h0 => h0.2.1) (fun h0 => h0.1.elim (fun d => d.2.2.2.1) (fun d => d.1.1.2.2.2.1))
      have hr2 : R2Hit row eff :=
        r2Branch.elim (fun h0 => h0.2.2.2) (fun h0 => h0.2)
      have hcf0 : closedIdle = false := by
        cases hc : closedIdle
        · rfl
        · exfalso
          obtain ⟨hreach, _⟩ := hct' hc
          rcases hreach with ⟨_, hle, hlt, _⟩ | hfar
          · exact noIdle.1 ⟨hle, hlt⟩
          · exact noIdle.2 hfar
      obtain ⟨_, hshape⟩ := hcf' hcf0
      obtain ⟨_, _, _, _, _, _, hIeq⟩ := TcpLayerTopTimersTickCloseR2Row.idle_kept_shape hshape
      obtain ⟨row2, hrow2_spec, _, _, _, _, _, _, _, hrow'⟩ := hcf hcf0
      have retransmitI : rowI.incarnation.timers.retransmit.val ≤ eff.val ∧
          rowI.incarnation.timers.retransmit.val < seq.FAR.val := by
        rw [hIeq]; exact retransmit
      rw [ite_eq_left retransmitI] at hrow2_spec
      rcases r2Branch with ⟨_, _, outstanding, _⟩ | ⟨defDue | ⟨⟨ecnRel, hfh⟩, defDead⟩, _⟩
      · have neMax : rowI.send.max ≠ rowI.send.una := by
          rw [hIeq]
          intro eq
          exact (Nat.ne_of_lt outstanding) (congrArg UScalar.val eq).symm
        have notHold : ¬ ((decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true) := by
          simp [neMax]
        rw [ite_eq_right notHold] at hrow2_spec
        obtain ⟨row2', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI eff (by rw [hIeq]; exact p2) (by rw [hIeq]; exact p3) (by rw [hIeq]; exact p4)
          (by rw [hIeq]; exact p5) (by rw [hIeq]; exact p6) (by rw [hIeq]; exact p7)
          (by rw [hIeq]; exact p8) (by rw [hIeq]; exact p9)
        obtain rfl := ok_inj (hrow2_spec.symm.trans hok2)
        dsimp only [R2Hit] at hr2
        obtain ⟨_, _, habort⟩ := hR2 (by rw [hIeq]; exact hr2)
        obtain ⟨_, _, hrow2⟩ := habort (by
          rw [hIeq]
          rintro ⟨hsr, _⟩
          exact notSynRecv hsr)
        rw [hrow', hrow2]
      · have noHold : rowI.incarnation.ecn.timer_hold = false := by
          rw [hIeq]; exact defDue.2.2.2.2.2
        have notHold : ¬ ((decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true) := by
          simp [noHold]
        rw [ite_eq_right notHold] at hrow2_spec
        obtain ⟨row2', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI eff (by rw [hIeq]; exact p2) (by rw [hIeq]; exact p3) (by rw [hIeq]; exact p4)
          (by rw [hIeq]; exact p5) (by rw [hIeq]; exact p6) (by rw [hIeq]; exact p7)
          (by rw [hIeq]; exact p8) (by rw [hIeq]; exact p9)
        obtain rfl := ok_inj (hrow2_spec.symm.trans hok2)
        dsimp only [R2Hit] at hr2
        obtain ⟨_, _, habort⟩ := hR2 (by rw [hIeq]; exact hr2)
        obtain ⟨_, _, hrow2⟩ := habort (by
          rw [hIeq]
          rintro ⟨hsr, _⟩
          exact notSynRecv hsr)
        rw [hrow', hrow2]
      · have notOut := ecnRel.2.2.2.2.1
        have unaEq : row.send.max = row.send.una := UScalar.eq_of_val_eq (by omega)
        have hold : (decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true := by
          rw [hIeq]
          change (decide (row.send.max = row.send.una) && row.ecn.timer_hold) = true
          simp [unaEq, ecnRel.2.2.2.2.2]
        rw [ite_eq_left hold] at hrow2_spec
        have hfhI : rowI.retrans.first_handoff = .Deferred := by rw [hIeq]; exact hfh
        obtain ⟨mask, deadline, hdead, hrel⟩ :=
          TcpLayerTopTimersTickRto.tickEcnRelease_deferred
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            rowI eff hfhI
        rw [hrel] at hrow2_spec
        have hdeadRow : deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val := by
          rw [hIeq] at hdead
          exact hdead
        have dueDead : deadline.val ≤ eff.val ∧ deadline.val < seq.FAR.val := by
          unfold DeferredDeadlineDue at defDead
          omega
        rw [ite_eq_left dueDead] at hrow2_spec
        let ready : conn.Conn Bf Rn := { rowI with
          incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn rowI deadline eff,
          incarnation.timers.retransmit := deadline,
          incarnation.cold_mask := mask }
        obtain ⟨row2', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          ready eff
          (by dsimp only [ready]; rw [hIeq]; exact p2)
          (by dsimp only [ready]; rw [hIeq]; exact p3)
          (by dsimp only [ready]; rw [hIeq]; exact p4)
          (by dsimp only [ready]; rw [hIeq]; exact p5)
          (by dsimp only [ready]; rw [hIeq]; exact p6)
          (by dsimp only [ready]; rw [hIeq]; exact p7)
          (by dsimp only [ready]; rw [hIeq]; exact p8)
          (by dsimp only [ready]; rw [hIeq]; exact p9)
        obtain rfl := ok_inj (hrow2_spec.symm.trans hok2)
        have hr2Ready : R2Hit ready eff := by
          change R2Hit rowI eff
          rw [hIeq]
          exact hr2
        obtain ⟨_, _, habort⟩ := hR2 hr2Ready
        obtain ⟨_, _, hrow2⟩ := habort (by
          dsimp only [ready]
          rw [hIeq]
          rintro ⟨hsr, _⟩
          exact notSynRecv hsr)
        rw [hrow', hrow2]

/-- `ArriveObl` for a `CLOSING` or `LAST-ACK` arrival whose due tick closes the
selected row via `idle_due` (`user_timeout_at` reached or `idleUtAtFar`). -/
theorem arrive_closing_due_idle_close {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key s l h)
    (total : PrepareTotal mem laws config key)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (wake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (idle : (row.user_timeout_at.val ≤ (effNow s now).val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row (effNow s now)) :
    ArriveObl mem laws config key s l h now b := by
  have phase : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rcases state with h0 | h0 <;> rw [h0] <;> trivial)⟩
  refine arrive_close_transport now b rel phase fun unicast => ?_
  obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
    closing_public_take_general now b rel selected.target state unicast
  let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
  have effEq : effNow start now = effNow s now := rfl
  have ⟨_, _, _, _, _, _, _, _, _, dec0, _, _, startFind, startSlot, _⟩ := observed
  obtain ⟨_, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
  let clockEvents : List (CallsEv Msg) := if now > start.clock then [.clockTick now.val] else []
  obtain ⟨step, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRows notBefore dueBefore
  have steppedSlot : SlotSome mem (stepped start now) i row := by
    unfold SlotSome
    rw [show (stepped start now).rows = start.rows from sameRows]
    exact startSlot
  have notTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row (stepped start now).clock := by
    rintro ⟨htw, _⟩
    rcases state with h0 | h0 <;> rw [h0] at htw <;> cases htw
  obtain ⟨closed, after, tickRun⟩ :=
    closing_tick_for_take_exists steppedRel steppedSlot state (effNow start now)
  have closedTrue : closed = true :=
    (closing_tick_closes_iff steppedRel steppedSlot state tickRun).mpr
      ⟨wake, .inl idle⟩
  subst closedTrue
  have tickAtClock : Tcp.tick_row_for_take mem (stepped start now) i (stepped start now).clock =
      ok (true, after) := by
    rwa [sameClock]
  have wakeClock : row.timers.wake.val ≤ (stepped start now).clock.val ∧
      row.timers.wake.val < seq.FAR.val := by
    rw [sameClock, effEq]; exact wake
  have idleClock : (row.user_timeout_at.val ≤ (stepped start now).clock.val ∧
      row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row (stepped start now).clock := by
    rw [sameClock, effEq]; exact idle
  obtain ⟨out, tickEvents, kept, atTick, _, _, _, _, _, _, _, onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
      steppedReads steppedRows steppedNotBefore steppedDue steppedRel rfl steppedSlot
      (Or.inr ⟨wakeClock, notTw, idleClock⟩) tickAtClock
  obtain ⟨_, _, _, _, frame, _, current, currentSlot, closedIff, _⟩ := out
  have currentClosed : current.state = .Closed := closedIff.mp rfl
  rw [sameClock] at atTick onTimeTick
  rw [← clockTime] at atClock onTimeClock
  have guard := idle_close_control_guard startRel startSlot idle
  refine finish_closing_after_closing_tick rel (prepare_owed total now rel) offerRead state unicast startRel observed
    startTarget publicRun step tickRun frame currentSlot currentClosed
    (events := clockEvents ++ tickEvents)
    (by simpa only [List.append_assoc] using kept)
    (fun e member t timeOf =>
      (List.mem_append.mp member).elim (fun b0 => atClock e b0 t timeOf)
        (fun a0 => atTick e a0 t timeOf))
    (fun recoverable => by
      simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable))
    ?_
  intro proto' dg' src' dst' decoded' seg' _ addr' net' data' dec' segOf' _ noRst'
  rw [dec0] at dec'
  injection (Result.ok_injective dec') with sameDec
  subst sameDec
  exact closing_due_controlOnly (h := h) (proto := proto') startRel state guard
    addr' net' data' dec0 segOf' startFind startSlot noRst'

/-- `ArriveObl` for a `CLOSING` or `LAST-ACK` arrival whose due tick closes the
selected row via an outstanding R2 abort (`SND.UNA < SND.MAX ∧ R2Hit`). -/
theorem arrive_closing_due_r2_close {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key s l h)
    (total : PrepareTotal mem laws config key)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (wake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row (effNow s now))
    (retransmit : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (reached : R2Hit row (effNow s now))
    (retry : TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row (effNow s now)) :
    ArriveObl mem laws config key s l h now b := by
  have phase : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rcases state with h0 | h0 <;> rw [h0] <;> trivial)⟩
  refine arrive_close_transport now b rel phase fun unicast => ?_
  obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
    closing_public_take_general now b rel selected.target state unicast
  let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
  have effEq : effNow start now = effNow s now := rfl
  have ⟨_, _, _, _, _, _, _, _, _, dec0, _, _, startFind, startSlot, _⟩ := observed
  obtain ⟨_, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
  let clockEvents : List (CallsEv Msg) := if now > start.clock then [.clockTick now.val] else []
  obtain ⟨step, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRows notBefore dueBefore
  have steppedSlot : SlotSome mem (stepped start now) i row := by
    unfold SlotSome
    rw [show (stepped start now).rows = start.rows from sameRows]
    exact startSlot
  obtain ⟨closed, after, tickRun⟩ :=
    closing_tick_for_take_exists steppedRel steppedSlot state (effNow start now)
  have closedTrue : closed = true :=
    (closing_tick_closes_iff steppedRel steppedSlot state tickRun).mpr
      ⟨wake, .inr (.inl ⟨noIdle, retransmit, outstanding, reached⟩)⟩
  subst closedTrue
  have tickAtClock : Tcp.tick_row_for_take mem (stepped start now) i (stepped start now).clock =
      ok (true, after) := by
    rwa [sameClock]
  have sameHost : toHostLog (l ++ clockEvents) = toHostLog l := by
    dsimp only [clockEvents]
    split <;> simp [toHostLog_append, toHostLog]
  have retryClocked : TcpLayerTopTimersTickCloseR2.R2RetryMatches laws (l ++ clockEvents) i row
      (stepped start now).clock := by
    rw [sameClock, effEq]
    exact r2RetryMatches_of_same_host sameHost retry
  have notSynRecv : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive)) := by
    rintro ⟨hsr, _⟩
    rcases state with h0 | h0 <;> rw [h0] at hsr <;> cases hsr
  have wakeClock : row.timers.wake.val ≤ (stepped start now).clock.val ∧
      row.timers.wake.val < seq.FAR.val := by
    rw [sameClock, effEq]; exact wake
  have noIdleClock : ¬ (row.user_timeout_at.val ≤ (stepped start now).clock.val ∧
      row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row (stepped start now).clock := by
    rw [sameClock, effEq]; exact noIdle
  have retransmitClock : row.timers.retransmit.val ≤ (stepped start now).clock.val ∧
      row.timers.retransmit.val < seq.FAR.val := by
    rw [sameClock, effEq]; exact retransmit
  have reachedClock : R2Hit row (stepped start now).clock := by
    rw [sameClock, effEq]; exact reached
  obtain ⟨out, tickEvents, kept, atTick, _, _, _, _, _, _, _, onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing
      steppedReads steppedRows steppedNotBefore steppedDue steppedRel rfl steppedSlot
      wakeClock noIdleClock retransmitClock outstanding reachedClock
      retryClocked notSynRecv tickAtClock
  obtain ⟨_, _, _, _, frame, _, current, currentSlot, closedIff, _⟩ := out
  have currentClosed : current.state = .Closed := closedIff.mp rfl
  rw [sameClock] at atTick onTimeTick
  rw [← clockTime] at atClock onTimeClock
  refine finish_closing_after_closing_tick rel (prepare_owed total now rel) offerRead state unicast startRel observed
    startTarget publicRun step tickRun frame currentSlot currentClosed
    (events := clockEvents ++ tickEvents)
    (by simpa only [List.append_assoc] using kept)
    (fun e member t timeOf =>
      (List.mem_append.mp member).elim (fun b0 => atClock e b0 t timeOf)
        (fun a0 => atTick e a0 t timeOf))
    (fun recoverable => by
      simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable))
    ?_
  intro proto' dg' src' dst' decoded' seg' _ addr' net' data' dec' segOf' _ noRst'
  rw [dec0] at dec'
  injection (Result.ok_injective dec') with sameDec
  subst sameDec
  exact closing_due_controlOnly (h := h) (proto := proto') startRel state (.inl outstanding)
    addr' net' data' dec0 segOf' startFind startSlot noRst'

/-- `ArriveObl` for **any** `LAST-ACK` arrival whose due tick closes the
selected row (`ClosingTickCloses row (effNow s now)`): since `lastAck_una_lt_max`
rules out `TickDeferredDue`, no `TickDeferredReceipt` or extra `controlOnly`
premise is needed. -/
theorem arrive_lastAck_due_closed {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key s l h)
    (total : PrepareTotal mem laws config key)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (closes : ClosingTickCloses row (effNow s now))
    (retry : R2Hit row (effNow s now) →
      TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row (effNow s now)) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨wake, idle | ⟨noIdle, retransmit, outstanding, reached⟩ | ⟨defDue, _⟩⟩ := closes
  · exact arrive_closing_due_idle_close rel total offerRead selected (.inr state) wake idle
  · exact arrive_closing_due_r2_close rel total offerRead selected (.inr state)
      wake noIdle retransmit outstanding reached (retry reached)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := selected.target
    have notOut : ¬ row.send.una.val < row.send.max.val :=
      defDue.elim (fun d => d.2.2.2.2.1) (fun d => d.1.1.2.2.2.2.1)
    exact False.elim (notOut (lastAck_una_lt_max rel slot state))

/-- Unified `ArriveObl` for **any** `CLOSING` or `LAST-ACK` arrival whose due
tick closes the selected row (`ClosingTickCloses row (effNow s now)`):
- `idle_due` close and outstanding `R2Hit` close (`SND.UNA < SND.MAX`) are
  discharged unconditionally (using `retry` on R2);
- the waiting-deferred-first-send R2 close (`ClosingDeferredDue ∧ R2Hit`,
  possible only on `CLOSING` with `Fin::Queued` and `SND.UNA = SND.MAX`) uses
  `TickDeferredReceipt` (`unheld` or `heldExpiry`) for the tick's `TcpTopRel`
  step and `deferredControl` only when the reset ring is full and the incoming
  segment is non-`<RST>`. -/
theorem arrive_closing_due_closed {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key s l h)
    (total : PrepareTotal mem laws config key)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (closes : ClosingTickCloses row (effNow s now))
    (retry : R2Hit row (effNow s now) →
      TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row (effNow s now))
    (deferred : TickDeferredReceipt laws config key)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      R2Hit row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        (tcpHostForm config.receive_bytes key).controlOnly l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨wake, idle | ⟨noIdle, retransmit, outstanding, reached⟩ | ⟨defDue, reached⟩⟩ := closes
  · exact arrive_closing_due_idle_close rel total offerRead selected state wake idle
  · exact arrive_closing_due_r2_close rel total offerRead selected state
      wake noIdle retransmit outstanding reached (retry reached)
  · have phase : IsPhase3Arrival mem s b :=
      ⟨i, row, hasFin, selected.target, .inl (by rcases state with h0 | h0 <;> rw [h0] <;> trivial)⟩
    refine arrive_close_transport now b rel phase fun unicast => ?_
    obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
      closing_public_take_general now b rel selected.target state unicast
    let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
    have effEq : effNow start now = effNow s now := rfl
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, startSlot, _⟩ := observed
    obtain ⟨cs, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
    let clockEvents : List (CallsEv Msg) := if now > start.clock then [.clockTick now.val] else []
    obtain ⟨step, sameRows, sameClock, clockTime, steppedRel, steppedReads,
      steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRows notBefore dueBefore
    have steppedSlot : SlotSome mem (stepped start now) i row := by
      unfold SlotSome
      rw [show (stepped start now).rows = start.rows from sameRows]
      exact startSlot
    obtain ⟨closed, after, tickRun⟩ :=
      closing_tick_for_take_exists steppedRel steppedSlot state (effNow start now)
    have closedTrue : closed = true :=
      (closing_tick_closes_iff steppedRel steppedSlot state tickRun).mpr
        ⟨wake, .inr (.inr ⟨defDue, reached⟩)⟩
    subst closedTrue
    have tickAtClock : Tcp.tick_row_for_take mem (stepped start now) i (stepped start now).clock =
        ok (true, after) := by
      rwa [sameClock]
    have defReceipt :
        TickRowOut mem laws config key (stepped start now) (l ++ clockEvents) h i row
          (stepped start now).clock true after ∧
        TcpLayerTopTimersTickRtoOk.TickRowRecords laws config key after cs (l ++ clockEvents) h
          (slotRecordId i row) (stepped start now).clock := by
      rcases defDue with unheldDue | heldDue
      · have unheldClock : TickDeferredDue row (stepped start now).clock := by
          rw [sameClock, effEq]; exact unheldDue
        exact deferred.unheld (stepped start now) after cs (l ++ clockEvents) h i row true
          steppedRel steppedReads steppedRows steppedNotBefore steppedDue steppedSlot
          unheldClock tickAtClock
      · have heldClock : TickHeldDeferred row (stepped start now).clock ∧
            DeferredDeadlineDue row (stepped start now).clock := by
          rw [sameClock, effEq]; exact heldDue
        exact deferred.heldExpiry (stepped start now) after cs (l ++ clockEvents) h i row true
          steppedRel steppedReads steppedRows steppedNotBefore steppedDue steppedSlot
          heldClock tickAtClock
    obtain ⟨out, tickEvents, kept, atTick, _, _, _, _, _, _, _, onTimeTick⟩ := defReceipt
    obtain ⟨_, _, _, _, frame, _, current, currentSlot, closedIff, _⟩ := out
    have currentClosed : current.state = .Closed := closedIff.mp rfl
    rw [sameClock] at atTick onTimeTick
    rw [← clockTime] at atClock onTimeClock
    refine finish_closing_after_closing_tick rel (prepare_owed total now rel) offerRead state unicast startRel observed
      startTarget publicRun step tickRun frame currentSlot currentClosed
      (events := clockEvents ++ tickEvents)
      (by simpa only [List.append_assoc] using kept)
      (fun e member t timeOf =>
        (List.mem_append.mp member).elim (fun b0 => atClock e b0 t timeOf)
          (fun a0 => atTick e a0 t timeOf))
      (fun recoverable => by
        simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable))
      ?_
    intro proto' dg' _ _ decoded' seg' input' _ _ data' dec' segOf' full noRst'
    exact deferredControl defDue reached full proto' dg' net bytes decoded' seg'
      input' data' dec' segOf' noRst'

#print axioms closing_next_listener
#print axioms closing_public_take_general
#print axioms lastAck_una_lt_max
#print axioms idle_close_control_guard
#print axioms closing_due_controlOnly_of_log
#print axioms closing_due_controlOnly
#print axioms closing_due_controlOnly_of_timerCloseCond
#print axioms r2RetryMatches_of_same_host
#print axioms closing_after_closing_tick_lookup
#print axioms finish_closing_after_closing_tick
#print axioms closing_tick_for_take_exists
#print axioms closing_tick_closed_same
#print axioms closing_tick_closes_iff
#print axioms arrive_closing_due_idle_close
#print axioms arrive_closing_due_r2_close
#print axioms arrive_lastAck_due_closed
#print axioms arrive_closing_due_closed

end TcpLayerTopCloseArriveClosingDueClose
