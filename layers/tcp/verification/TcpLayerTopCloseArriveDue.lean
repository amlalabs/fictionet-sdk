import TcpLayerTopTimersTickCloseIdle
import TcpLayerTopTimersTickRelCalm
import TcpLayerTopTimersReset
import TcpLayerTopCloseSpec
import TcpLayerTopCloseArriveUntaken
import TcpLayerTopCloseArriveCommon
import TcpLayerTopDataTake
import TcpLayerTopHandshakeSynRecvTake
import TcpLayerTopHandshakeSynRecvFront
import TcpLayerTopHandshakeTakeRow
import TcpLayerTopHandshakeArriveDispatch

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersTickEarly
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickRelCalm
open TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopHandshakeSpecs

set_option autoImplicit false

namespace TcpLayerTopCloseArriveDue

/-- A receive reaching a selected TIME-WAIT deadline closes the actual slot and
keeps the clock and tick events for the next lookup. -/
theorem time_wait_arrival_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true) :
    let clock := effNow s now
    let steppedHost := stepped s now
    ∃ after current events,
      Tcp.step_clock mem s now = ok (clock, steppedHost) ∧
      Tcp.tick_row_for_take mem steppedHost i clock = ok (true, after) ∧
      TickFrame mem steppedHost after i ∧
      SlotSome mem after i current ∧ current.state = .Closed ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      (tcpHostForm config.receive_bytes key).At clock.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val := by
  dsimp only
  let clock := effNow s now
  let steppedHost := stepped s now
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨state, deadline⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row clock).mp deadline
  have reached : row.state = .TimeWait ∧
      ((row.timers.time_wait.val ≤ clock.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (clock = seq.FAR ∧ row.reopen.tw_at_far = true)) :=
    ⟨state, deadline.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
  have due : TickDue row clock := Or.inr reached
  obtain ⟨cs, reads, rows, notBefore, dueBefore⟩ := rel.witness
  obtain ⟨clockRun, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore dueBefore
  have steppedSlot : SlotSome mem steppedHost i row := by
    unfold SlotSome
    rw [show steppedHost.rows = s.rows from sameRows]
    exact slot
  have inv := slotInv_of_invs steppedRel.clock_inv steppedRel.host_queue
    steppedRows steppedNotBefore steppedDue steppedSlot
  obtain ⟨finished, _, closed, after, tickNative, _, tickRun, flags⟩ :=
    tick_row_for_take_due_exists steppedHost clock inv steppedSlot due
  have dueNative := TcpLayerTopCloseSpec.time_wait_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := if row.now.val < clock.val then clock else row.now } clock
  have dueEq : TcpLayerTopCloseSpec.isTimeWaitDue
      { row with now := if row.now.val < clock.val then clock else row.now } clock =
      TcpLayerTopCloseSpec.isTimeWaitDue row clock := rfl
  rw [dueEq, (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row clock).mpr ⟨state, deadline⟩] at dueNative
  have exactClose := TcpLayerTopCloseSpec.tick_time_wait_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row clock dueNative
  rw [tickNative] at exactClose
  have finishedClosed : finished.state = .Closed :=
    congrArg conn.Conn.state (Result.ok_injective exactClose)
  have closedEq : closed = true := by
    have noListen : backToListen row.state finished.state = false := by
      rw [state, finishedClosed]
      rfl
    rw [(flags noListen).1, finishedClosed]
    rfl
  subst closed
  obtain ⟨out, tickEvents, kept, atTick, _, _, _, _, _, _, _, onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
      steppedReads steppedRows steppedNotBefore steppedDue steppedRel sameClock
      steppedSlot (Or.inl reached) tickRun
  obtain ⟨_, _, _, _, frame, _, current, currentSlot, currentClosed, _⟩ := out
  rw [← clockTime] at atClock onTimeClock
  refine ⟨after, current, clockEvents ++ tickEvents, clockRun, tickRun, frame,
    currentSlot, currentClosed.mp rfl, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using kept
  · intro e member t timeOf
    rcases List.mem_append.mp member with before | after
    · exact atClock e before t timeOf
    · exact atTick e after t timeOf
  · intro recoverable
    simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)

/-- The listener selected after a TIME-WAIT tick uses the normal listener
writeback and the queue state produced by that tick. -/
theorem take_general_after_tick_listener_spec {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now clock : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (initial next : Usize) (listener : conn.Conn Bf Rn)
    (write : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends)
    (reset present : Bool) (echo : U32)
    (step : Tcp.step_clock mem s now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (marks : TcpLayerTopHandshakeSynRecvTake.StampMarks seg present echo)
    (first : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, ticked))
    (second : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some next))
    (writable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows next =
      ok (some listener, write))
    (listening : listener.state = .Listen)
    (peer : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (wouldReset : ticked.owed_len = Slice.len ((owedLaw laws).view ticked.owed) →
      Tcp.row_would_owe_reset mem ticked next seg = ok reset) :
    TcpLayerTopHandshakeTakeRow.TakeOut mem laws s net bytes syns ce now clock decoded seg
      next ticked listener write ends reset present echo := by
  obtain ⟨blocked, takes⟩ := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_row_spec
    mem laws s net bytes syns ce now clock decoded seg initial next clocked ticked true listener
    write ends reset present echo step decode segment keep marks first tick second writable peer
    wouldReset
  refine ⟨blocked, fun free reply row tos hop run resetMarks => ?_⟩
  have noSettlement : ¬ (listener.state = .SynReceived ∧ row.state = .Listen) := by
    rw [listening]
    rintro ⟨impossible, _⟩
    cases impossible
  exact takes free reply row tos hop _ run resetMarks
    ⟨fun h => (noSettlement h).elim, fun _ => rfl⟩

/-- The second lookup and the actual receive continuing from its selected route. -/
private def TimeWaitRedispatch {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (s after : Tcp M Bf Rn Rw Ow) (now clock : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (requireFull : Bool) : Prop :=
  (∃ next nextRow, SlotSome mem after next nextRow ∧
    MatchesPeerListen nextRow net decoded.fields.destination_port ∧
    Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some next) ∧
    ∀ ce, ∃ write ends reset present echo,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut after.rows next =
        ok (some nextRow, write) ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      Tcp.row_would_owe_reset mem after next seg = ok reset ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks seg present echo ∧
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws s net bytes sy ce now clock decoded seg
        next after nextRow write ends reset present echo) ∨
   (Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok none ∧
    (requireFull = true → after.owed_len = Slice.len ((owedLaw laws).view after.owed)) ∧
    ∀ ce,
      Tcp.take_general mem s net bytes sy ce now =
        Tcp.take_general mem after net bytes sy ce clock ∧
      (after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
        Tcp.take_general mem s net bytes sy ce now = ok (.Untaken, after)) ∧
      (after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) →
        ∃ next ends reply present echo,
          ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
          arrive.reset_for seg = ok reply ∧
          TcpLayerTopHandshakeSynRecvTake.StampMarks seg present echo ∧
          Tcp.owe_with_ts mem after ends reply 0#u8 none present 0#u32 echo = ok next ∧
          Tcp.take_general mem s net bytes sy ce now = ok (.Closed, next)))

/-- The native clock and tick suffix, followed by the next lookup of the
same received segment. -/
def TimeWaitArrivalAfterTick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (i : Usize) (requireFull : Bool := false) : Prop :=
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
      ∃ after current events,
        Tcp.step_clock mem s now = ok (clock, steppedHost) ∧
        Tcp.tick_row_for_take mem steppedHost i clock = ok (true, after) ∧
        TickFrame mem steppedHost after i ∧
        SlotSome mem after i current ∧ current.state = .Closed ∧
        TcpTopRel mem laws config key after (l ++ events) h ∧
        (tcpHostForm config.receive_bytes key).At clock.val events ∧
        OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val ∧
        TimeWaitRedispatch laws s after now clock net bytes sy decoded seg requireFull

/-- The second lookup finds a listener or continues on the ticked host
with no matching row. The original connection is the only matching
four-tuple and the tick closed it. -/
theorem time_wait_arrival_after_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true) :
    TimeWaitArrivalAfterTick (mem := mem) (laws := laws) (config := config) (key := key)
      (s := s) (l := l) (h := h) now b i := by
  unfold TimeWaitArrivalAfterTick
  dsimp only
  let clock := effNow s now
  let steppedHost := stepped s now
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, _⟩ := target
  obtain ⟨_, maxBytes, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨seg, segment, _, _, flags, _, _, _, text, _⟩ := seg_of_spec decoded bytes offset
  have keepSegment : syn_ignored seg.flags sy net = ok false := by rw [flags]; exact keep
  have rowsSame : steppedHost.rows = s.rows := by
    unfold steppedHost stepped
    split <;> rfl
  have findBefore : Tcp.find_for mem steppedHost net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) := by
    unfold Tcp.find_for at find ⊢
    rwa [rowsSame]
  obtain ⟨after, current, events, step, tick, frame, currentSlot, closed, kept, atEvents, onTime⟩ :=
    time_wait_arrival_tick now rel slot deadline
  refine ⟨proto, dg, src, dst, net, bytes, decoded, seg, sy, input, addresses, network,
    datagram, decode, segment, syns, keepSegment, findBefore, after, current, events,
    step, tick, frame, currentSlot, closed, kept, atEvents, onTime, ?_⟩
  obtain ⟨state, _⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row clock).mp deadline
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨countBefore, countedBefore, _, rowBefore⟩ := slot
  obtain ⟨resultBefore, lookupBefore, matchedBefore, _⟩ :=
    find_for_spec laws.rows s countBefore countedBefore net
      decoded.fields.source_port decoded.fields.destination_port
  rw [find] at lookupBefore
  obtain rfl := Result.ok_injective lookupBefore
  obtain ⟨rowFound, foundBefore, matchBefore⟩ := matchedBefore i rfl
  have sameRow : rowFound = row := by
    obtain ⟨_, _, _, found⟩ := foundBefore
    rw [rowBefore] at found
    exact (Option.some.inj (Result.ok_injective found)).symm
  subst rowFound
  have connection : MatchesPeerConn row net decoded.fields.source_port
      decoded.fields.destination_port := by
    rcases matchBefore with conn | ⟨listener, _⟩
    · exact conn
    · have listening := listener.1
      rw [state] at listening
      cases listening
  obtain ⟨countAfter, countedAfter, _, rowAfter⟩ := currentSlot
  obtain ⟨resultAfter, lookupAfter, matchedAfter, _⟩ :=
    find_for_spec laws.rows after countAfter countedAfter net
      decoded.fields.source_port decoded.fields.destination_port
  cases resultAfter with
  | some next =>
    obtain ⟨nextRow, nextSlot, conn | ⟨listener, _⟩⟩ := matchedAfter next rfl
    · exfalso
      have distinct : next ≠ i := by
        intro same
        subst next
        obtain ⟨_, _, _, found⟩ := nextSlot
        rw [rowAfter] at found
        have sameRow := Option.some.inj (Result.ok_injective found)
        have four := conn.1
        rw [← sameRow, closed] at four
        cases four
      have before : SlotSome mem s next nextRow := by
        have unchanged := (frame.slotSome_iff_of_ne distinct).mp nextSlot
        unfold SlotSome at unchanged
        rwa [rowsSame] at unchanged
      obtain ⟨ends, endsRun, _, _, _⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
        decoded.fields.source_port decoded.fields.destination_port
      have firstEnds := TcpLayerTopHandshakeSynRecvFront.ends_of_matchesPeerConn connection endsRun
      have nextEnds := TcpLayerTopHandshakeSynRecvFront.ends_of_matchesPeerConn conn endsRun
      exact rows.unique_tcb next i nextRow row distinct before foundBefore conn.1 connection.1
        (nextEnds.trans firstEnds.symm)
    · refine Or.inl ⟨next, nextRow, nextSlot, listener, lookupAfter, ?_⟩
      intro ce
      have listening := listener.1
      obtain ⟨_, _, _, nextRead⟩ := nextSlot
      obtain ⟨_, write, read, writable⟩ := laws.rows.1 after.rows next
      rw [nextRead] at read
      obtain rfl := Result.ok_injective read
      obtain ⟨ends, endsRun, _, _, _⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
        decoded.fields.source_port decoded.fields.destination_port
      obtain ⟨present, echo, stamps⟩ :=
        TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
      let decodedFlags := Flags.ofNat seg.flags.val
      let reset := !decodedFlags.rst && decodedFlags.ack
      have wouldReset : Tcp.row_would_owe_reset mem after next seg = ok reset := by
        unfold Tcp.row_would_owe_reset reset decodedFlags
        cases rst : (Flags.ofNat seg.flags.val).rst <;>
          simp only [nextRead, bind_ok, TcpLayerArrive.has_rst, rst, Bool.false_eq_true,
            ↓reduceIte, listening, TcpLayerArrive.has_ack, Bool.not_true, Bool.not_false,
            Bool.false_and, Bool.true_and]
      exact ⟨write, ends, reset, present, echo, writable, endsRun, wouldReset, stamps,
        take_general_after_tick_listener_spec laws s steppedHost after net bytes sy ce now clock
          decoded seg i next nextRow write ends reset present echo step decode segment keepSegment
          stamps findBefore tick lookupAfter writable listening endsRun (fun _ => wouldReset)⟩
  | none =>
    refine Or.inr ⟨lookupAfter, (by intro impossible; cases impossible), ?_⟩
    have afterClock : after.clock = clock := frame.clock.trans (stepped_clock s now)
    have stepAfter : Tcp.step_clock mem after clock = ok (clock, after) := by
      simpa only [effNow, stepped, afterClock, lt_irrefl, ↓reduceIte] using
        step_clock_eq mem after clock
    intro ce
    have reuse := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem
      s steppedHost after net bytes sy ce now clock decoded seg i step stepAfter
      decode segment keepSegment findBefore tick lookupAfter
    obtain ⟨present, echo, marks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
    obtain ⟨blocked, takes⟩ :=
      TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
        mem laws s steppedHost after net bytes sy ce now clock decoded seg i present echo
        step decode segment keepSegment marks findBefore tick lookupAfter
    refine ⟨reuse, blocked, fun room => ?_⟩
    obtain ⟨ends, endsRun, _, _, _⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
      decoded.fields.source_port decoded.fields.destination_port
    obtain ⟨reply, resetRun, _⟩ :=
      TcpLayerTopDataTake.arrive_reset_for_spec seg (by rw [text]; omega)
    obtain ⟨next, owe, _, _, _, _, _⟩ := TcpLayerTopDataTake.tcp_owe_with_ts_spec
      mem laws after ends reply 0#u8 none present 0#u32 echo
      kept.clock_inv.owed_cap_pos kept.clock_inv.owed_cap_ok kept.clock_inv.owed_len_le
      kept.clock_inv.owed_start_lt
    exact ⟨next, ends, reply, present, echo, endsRun, resetRun, marks, owe,
      takes room ends reply next endsRun resetRun owe⟩

/-- The native public arrival reaches the tick continuation through the
actual CE or folded-header route. The snapshot used for the tick retains
the original history and the row table returned by that route. -/
def TimeWaitTransportAfterTick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (i : Usize) (requireFull : Bool := false) : Prop :=
  ∃ proto dg src dst net bytes sy start,
    b = .Upward (.Transport proto dg) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
    network_of src dst = ok (some net) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
    syns_of dg = ok sy ∧ start.clock = s.clock ∧
    TimeWaitArrivalAfterTick (mem := mem) (laws := laws) (config := config) (key := key)
      (s := start) (l := l) (h := h) now b i requireFull ∧
    ∀ result after,
      Tcp.take_general mem start net bytes sy (TcpLayerTopCloseArriveCommon.dgCeBit dg) now =
        ok (result, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after)

theorem time_wait_transport_after_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true) :
    TimeWaitTransportAfterTick (mem := mem) (laws := laws) (config := config) (key := key)
      (s := s) (l := l) (h := h) now b i := by
  obtain ⟨state, _⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row (effNow s now)).mp deadline
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  have ceRead : ce_of net dg = ok ce :=
    TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit addresses network
  have phase : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [state]; trivial)
  obtain ⟨rows, same, takes⟩ :=
    take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now decode find slot fin phase
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  let clock := effNow s now
  let clocked : Tcp M Bf Rn Rw Ow := { start with clock := clock }
  change Tcp.take_with_ce mem s net bytes sy ce now =
    Tcp.take_general mem clocked net bytes sy ce clock at takes
  have equiv : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem start s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2⟩
  have startRel := TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv equiv rel
  have startFind := find_for_congr_ok mem (s1 := start) same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, bounds, read⟩ := slot
    exact ⟨count, same.1.trans counted, bounds, (same.2 i).trans read⟩
  have startTarget : TargetsRow mem start b i row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram, decode,
      syns, keep, startFind, startSlot, fin⟩
  have clockStart : Tcp.step_clock mem start now = ok (clock, clocked) := by
    unfold Tcp.step_clock clocked clock effNow
    split <;> rfl
  have clockClocked : Tcp.step_clock mem clocked clock = ok (clock, clocked) := by
    unfold Tcp.step_clock
    simp [clocked]
  have general : Tcp.take_general mem start net bytes sy ce now =
      Tcp.take_general mem clocked net bytes sy ce clock := by
    unfold Tcp.take_general
    simp only [clockStart, clockClocked]
  refine ⟨proto, dg, src, dst, net, bytes, sy, start, input, addresses, network, datagram, syns,
    rfl, time_wait_arrival_after_tick now b startRel startTarget deadline, ?_⟩
  intro result after run
  rw [input]
  exact takes_arrive_of_take_with_ce mem s after now proto dg addresses network datagram syns ceRead
    (takes.trans (general.symm.trans run))

/-- Prefix the tick's events to a checked receive on the ticked host.
The offer branch uses eligibility in the history before the tick. -/
theorem arrive_done_with_tick_history {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s ticked after : Tcp M Bf Rn Rw Ow} {l tickEvents : List (CallsEv Msg)} {h : List LayerEv}
    {now clock : U64} {b : Bl}
    (before : TcpTopRel mem laws config key s l h)
    (tickedRel : TcpTopRel mem laws config key ticked (l ++ tickEvents) h)
    (effective : clock = effNow s now) (tickedClock : ticked.clock = clock)
    (atTick : (tcpHostForm config.receive_bytes key).At clock.val tickEvents)
    (onTimeTick : OnTime (tcpHostForm config.receive_bytes key) l tickEvents clock.val clock.val)
    (taken : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (replayed : (tcpTakes mem).arrive ticked clock b = ok (.Done, after))
    (obligation : ArriveObl mem laws config key ticked (l ++ tickEvents) h clock b)
    (offer : OwesPrepare (tcpTakes mem) ticked clock →
      OwesPrepare (tcpTakes mem) s now ∧
      (tcpHostForm config.receive_bytes key).controlOnly l (tcpReading.below (downs h) (.record b))) :
    ArriveObl mem laws config key s l h now b := by
  let spec := tcpHostForm config.receive_bytes key
  have beforeClock : spec.clock l now = clock.val := by
    rw [effective]
    exact (TcpLayerTopTimersReset.effNow_eq_clock now before.clock_inv).symm
  have afterClock : spec.clock (l ++ tickEvents) clock = clock.val := by
    unfold Machines.Rfc.clock
    rw [← tickedRel.clock_inv.clock_eq, tickedClock, Nat.max_self]
  obtain ⟨act, result, run, hands, suffix⟩ := obligation
  rw [replayed] at run
  obtain ⟨actEq, resultEq⟩ := Prod.mk.inj (Result.ok_injective run)
  subst act result
  have join {events : List (CallsEv Msg)} (tailAt : spec.At (spec.clock (l ++ tickEvents) clock) events)
      (tailTime : OnTime spec (l ++ tickEvents) events (spec.clock (l ++ tickEvents) clock)
        (spec.clock (l ++ tickEvents) clock)) :
      spec.At (spec.clock l now) (tickEvents ++ events) ∧
      OnTime spec l (tickEvents ++ events) (spec.clock l now) (spec.clock l now) := by
    rw [beforeClock, afterClock] at *
    refine ⟨?_, fun recoverable => ?_⟩
    · intro e member t time
      rcases List.mem_append.mp member with inPrefix | inSuffix
      · exact atTick e inPrefix t time
      · exact tailAt e inSuffix t time
    · simpa only [List.append_assoc] using tailTime (onTimeTick recoverable)
  refine ⟨.Done, after, taken, hands, ?_⟩
  rcases suffix with ⟨events, rel, atEvents, onTime, _, _⟩ | ⟨_, owes, _, events, rel, atEvents, onTime⟩
  · obtain ⟨atAll, onTimeAll⟩ := join atEvents onTime
    exact Or.inl ⟨tickEvents ++ events, by simpa only [List.append_assoc] using rel,
      atAll, onTimeAll, (by intro impossible; cases impossible),
      (by intro _ impossible; cases impossible)⟩
  · obtain ⟨stillOwes, control⟩ := offer owes
    obtain ⟨atAll, onTimeAll⟩ := join atEvents onTime
    exact Or.inr ⟨rfl, stillOwes, control, tickEvents ++ events,
      by simpa only [List.append_assoc] using rel, atAll, onTimeAll⟩

/-- Reuse the ordinary closed-port receive once the native tick has removed
the selected TIME-WAIT row. The tick's events precede the closed-port events. -/
theorem arrive_closed_after_tick_room {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s ticked final : Tcp M Bf Rn Rw Ow} {l tickEvents : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (rel : TcpTopRel mem laws config key s l h)
    (tickedRel : TcpTopRel mem laws config key ticked (l ++ tickEvents) h)
    (clock : ticked.clock = effNow s now)
    (atTick : (tcpHostForm config.receive_bytes key).At ticked.clock.val tickEvents)
    (onTimeTick : OnTime (tcpHostForm config.receive_bytes key) l tickEvents
      ticked.clock.val ticked.clock.val)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (keep : syn_ignored decoded.fields.flags sy net = ok false)
    (unmatched : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (room : ticked.owed_len.val < ((owedLaw laws).view ticked.owed).length)
    (replay : Tcp.take_general mem ticked net bytes sy
      (TcpLayerTopCloseArriveCommon.dgCeBit dg) ticked.clock = ok (.Closed, final))
    (original : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let spec := tcpHostForm config.receive_bytes key
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  have ceRead : ce_of net dg = ok ce :=
    TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit addresses network
  have replayNative := TcpLayerTopHandshakeArriveDispatch.take_with_ce_unmatched_at_clock
    net bytes sy ce tickedRel decode unmatched
  have actual := takes_arrive_of_take_with_ce mem ticked final ticked.clock proto dg
    addresses network data syns ceRead (replayNative.trans replay)
  obtain ⟨sA, dA, net', bytes', sy', ce', input, addresses', network', data', syns', ceRead',
    inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, finish⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  obtain ⟨sourceEq, destinationEq⟩ := Prod.mk.inj (Result.ok_injective (addresses'.symm.trans addresses))
  subst sA dA
  have netEq := Option.some.inj (Result.ok_injective (network'.symm.trans network))
  have bytesEq := Result.ok_injective (data'.symm.trans data)
  have syEq := Result.ok_injective (syns'.symm.trans syns)
  subst net' bytes' sy'
  obtain ⟨seg, wire, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have received : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact wire
  obtain ⟨after, events, replayed, related, atTail, onTimeTail⟩ :=
    TcpLayerTopHandshakeArriveDispatch.arrive_transport_closed_taken ticked.clock proto dg
      src dst net bytes sy ce' input decoded seg tickedRel network decode syns keep
      unmatched room received header inputBytes inputLocal broadcast sourceValid pairNet below
      (fun r after => finish ticked after ticked.clock r)
  rw [actual] at replayed
  have finalEq : after = final := (Prod.mk.inj (Result.ok_injective replayed)).2.symm
  rw [finalEq] at related
  have beforeClock : spec.clock l now = ticked.clock.val := by
    rw [clock]
    exact (TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv).symm
  have afterClock : spec.clock (l ++ tickEvents) ticked.clock = ticked.clock.val := by
    unfold Machines.Rfc.clock
    rw [← tickedRel.clock_inv.clock_eq, Nat.max_self]
  rw [afterClock] at atTail onTimeTail
  refine ⟨.Done, final, original, trivial, Or.inl ⟨tickEvents ++ events, ?_, ?_, ?_,
    (by intro impossible; cases impossible), (by intro _ impossible; cases impossible)⟩⟩
  · simpa only [List.append_assoc, Machines.Calls.answer] using related
  · rw [beforeClock]
    intro e member t time
    rcases List.mem_append.mp member with emitted | received
    · exact atTick e emitted t time
    · exact atTail e received t time
  · rw [beforeClock]
    intro recoverable
    simpa only [List.append_assoc] using onTimeTail (onTimeTick recoverable)

/-- A closed-port continuation with queue space is handled here. Only a
selected listener or an unmatched arrival with a full ring remains. -/
theorem time_wait_transport_arrive_closed_with_room {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {now : U64} {b : Bl}
    (rel : TcpTopRel mem laws config key s l h)
    (evidence : TimeWaitTransportAfterTick (mem := mem) (laws := laws) (config := config)
      (key := key) (s := s) (l := l) (h := h) now b i) :
    ArriveObl mem laws config key s l h now b ∨
    TimeWaitTransportAfterTick (mem := mem) (laws := laws) (config := config)
      (key := key) (s := s) (l := l) (h := h) now b i true := by
  obtain ⟨proto, dg, src, dst, net, bytes, sy, start, input, addresses, network, data, syns,
    clockSame, ticked, finish⟩ := evidence
  obtain ⟨proto', dg', src', dst', net', bytes', decoded, seg, sy', input', addresses', network',
    data', decode, segment, syns', keep, first, after, current, tickEvents, step, tick, frame,
    closedSlot, closed, kept, atTick, onTimeTick, next⟩ := ticked
  have remaining
      (branch : TimeWaitRedispatch laws start after now (effNow start now)
        net' bytes' sy' decoded seg true) :
      TimeWaitTransportAfterTick (mem := mem) (laws := laws) (config := config)
        (key := key) (s := s) (l := l) (h := h) now b i true :=
    ⟨proto, dg, src, dst, net, bytes, sy, start, input, addresses, network, data, syns, clockSame,
      ⟨proto', dg', src', dst', net', bytes', decoded, seg, sy', input', addresses', network',
        data', decode, segment, syns', keep, first, after, current, tickEvents, step, tick, frame,
        closedSlot, closed, kept, atTick, onTimeTick, branch⟩, finish⟩
  rcases next with listener | ⟨unmatched, _, native⟩
  · exact Or.inr (remaining (Or.inl listener))
  by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
  · exact Or.inr (remaining (Or.inr ⟨unmatched, fun _ => full, native⟩))
  have sameInput : (proto', dg') = (proto, dg) := by
    have same := input'.symm.trans input
    cases same
    rfl
  obtain ⟨protoEq, dgEq⟩ := Prod.mk.inj sameInput
  subst proto' dg'
  obtain ⟨sourceEq, destinationEq⟩ := Prod.mk.inj (Result.ok_injective (addresses'.symm.trans addresses))
  subst src' dst'
  have netEq := Option.some.inj (Result.ok_injective (network'.symm.trans network))
  have bytesEq := Result.ok_injective (data'.symm.trans data)
  have synsEq := Result.ok_injective (syns'.symm.trans syns)
  subst net' bytes' sy'
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  obtain ⟨reuse, _, roomRun⟩ := native ce
  obtain ⟨out, _, _, _, _, _, _, _, _, run⟩ := roomRun full
  have tickClock : after.clock = effNow start now := frame.clock.trans (stepped_clock start now)
  have clock : after.clock = effNow s now := by rw [tickClock, effNow, clockSame]; rfl
  have space := kept.clock_inv.owed_len_le
  have room : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
    by_contra noRoom
    apply full
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    omega
  obtain ⟨seg', segment', _, _, flags, _⟩ := seg_of_spec decoded bytes
    (decode_received_ok_hdr_facts decode).2.2.2.1
  rw [segment] at segment'
  have segEq := Result.ok_injective segment'
  subst seg'
  have keepDecoded : syn_ignored decoded.fields.flags sy net = ok false := by rw [← flags]; exact keep
  have played : Tcp.take_general mem after net bytes sy ce after.clock = ok (.Closed, out) := by
    rw [tickClock]
    exact reuse.symm.trans run
  rw [← tickClock] at atTick onTimeTick
  rw [input]
  exact Or.inl (arrive_closed_after_tick_room rel kept clock atTick onTimeTick addresses network data
    syns decode keepDecoded unmatched room played (input ▸ finish .Closed out run))

/-- A non-reset segment selecting the live TIME-WAIT record is eligible
for the timer-close control offer in the original history. -/
theorem control_only_of_time_wait_non_reset {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (rel : TcpTopRel mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg =
      ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (find : Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (slot : SlotSome mem s i row) (state : row.state = .TimeWait)
    (noReset : (Flags.ofNat decoded.fields.flags.val).rst = false) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have slotWitness := slot
  obtain ⟨count, counted, _, readRow⟩ := slot
  obtain ⟨result, lookup, found, _⟩ := find_for_spec laws.rows s count counted net
    decoded.fields.source_port decoded.fields.destination_port
  rw [find] at lookup
  obtain rfl := Result.ok_injective lookup
  obtain ⟨selected, ⟨_, _, _, rowRead⟩, connection | ⟨listener, _⟩⟩ := found i rfl
  · rw [readRow] at rowRead
    have same := Option.some.inj (Result.ok_injective rowRead)
    subst selected
    obtain ⟨inc, latest, matched, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slotWitness connection.1
    have active := TcpLayerTopHandshakeArriveDispatch.current_of_active_row reads latest matched
    have ends := ((TcpLayerTopHandshakeArriveDispatch.matchesPeerConn_iff_endsToPair
      row src dst net _ _ network).mp connection).2
    have pair := (matched.pair_eq connection.1).symm.trans ends
    have timeWait := (matched.state_sync connection.1).1
    rw [state] at timeWait
    obtain ⟨input, below, raw, _⟩ := below_transport_eq h proto dg addresses network data
    obtain ⟨seg, wire, header, _⟩ :=
      TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
    have received : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) := by
      cases net <;> exact wire
    have parsed : parseHeader input.bytes = seg.header := by
      rw [raw]
      exact received.2.2.2.2.2.1.symm
    have srcEq : toAddr src = tcpToAddr src := by cases src <;> rfl
    have dstEq : toAddr dst = tcpToAddr dst := by cases dst <;> rfl
    rw [below, srcEq, dstEq]
    refine ⟨cs, reads, Or.inr (Or.inr ⟨?_, slotRecordId i row, matched.in_names, inc, inc.log,
      active, matched.not_ended, ?_, ?_, ?_, ?_, Or.inr (Or.inl timeWait)⟩)⟩
    · rw [parsed, header]
      exact noReset
    · rw [pair]
    · rw [pair]
    · rw [parsed, header, pair]
    · rw [parsed, header, pair]
  · rw [readRow] at rowRead
    have same := Option.some.inj (Result.ok_injective rowRead)
    subst selected
    have impossible := listener.1
    rw [state] at impossible
    cases impossible

/-- Record a blocked arrival after its actual timer events, using the
queue and control-offer eligibility from the original host. -/
theorem offer_after_time_wait_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l tickEvents : List (CallsEv Msg)} {h : List LayerEv}
    {now clock : U64} {b : Bl}
    (before : TcpTopRel mem laws config key s l h)
    (ticked : TcpTopRel mem laws config key after (l ++ tickEvents) h)
    (effective : clock = effNow s now)
    (atTick : (tcpHostForm config.receive_bytes key).At clock.val tickEvents)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l tickEvents clock.val clock.val)
    (run : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (owes : OwesPrepare (tcpTakes mem) s now)
    (control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record b))) :
    ArriveObl mem laws config key s l h now b := by
  let spec := tcpHostForm config.receive_bytes key
  have clockAt : spec.clock l now = clock.val := by
    rw [effective]
    exact (TcpLayerTopTimersReset.effNow_eq_clock now before.clock_inv).symm
  have kept : Kept spec tcpReading (l ++ tickEvents) (h ++ [.offered b]) := by
    refine ⟨ticked.kept.allowed, ?_, ?_, ?_, ?_⟩
    · rw [ticked.kept.below, tookBelow_append]
      simp [tookBelow]
    · rw [ticked.kept.above, tookAbove_append]
      simp [tookAbove]
    · have same : ups (h ++ [.offered b]) = ups h := by
        unfold ups
        rw [List.filterMap_append]
        exact List.append_nil _
      rw [same]
      exact ticked.kept.up
    · have same : downs (h ++ [.offered b]) = downs h := by
        unfold downs
        rw [List.filterMap_append]
        exact List.append_nil _
      rw [same]
      exact ticked.kept.down
  have related : TcpTopRel mem laws config key after (l ++ tickEvents) (h ++ [.offered b]) :=
    ⟨kept, ticked.clock_inv, ticked.host_queue, ticked.witness, ticked.no_wire_close⟩
  exact ⟨.Done, after, run, trivial, Or.inr ⟨rfl, owes, control, tickEvents, related,
    clockAt ▸ atTick, clockAt ▸ onTime⟩⟩

#print axioms take_general_after_tick_listener_spec
#print axioms time_wait_arrival_tick
#print axioms time_wait_arrival_after_tick
#print axioms time_wait_transport_after_tick
#print axioms arrive_done_with_tick_history
#print axioms arrive_closed_after_tick_room
#print axioms time_wait_transport_arrive_closed_with_room
#print axioms control_only_of_time_wait_non_reset
#print axioms offer_after_time_wait_tick

end TcpLayerTopCloseArriveDue
