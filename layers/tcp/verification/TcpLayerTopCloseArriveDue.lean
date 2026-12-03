import TcpLayerTopTimersTickCloseTw
import TcpLayerStepClock
import TcpLayerTopTimersTickRelOut
import TcpLayerTopTimersReset
import TcpLayerTopCloseSpec
import TcpLayerTopCloseArriveUntaken
import TcpLayerTopCloseArriveCommon
import TcpLayerTopCloseArriveTimeWait
import TcpLayerTopHandshakeRowSpecs
import TcpLayerTopHandshakeArriveDispatch
import TcpLayerTopHandshakeSynRecvTake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut

set_option autoImplicit false

namespace TcpLayerTopCloseArriveDue

/-- The actual selected slot is closed at either the finite deadline or the
exact maximum clock boundary. -/
theorem time_wait_take_tick {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow Ls} {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (slot : SlotSome mem s i row)
    (wake : row.timers.wake.val = min row.timers.retransmit.val (min row.timers.ack.val
      (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val))))
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row now = true) :
    ∃ after current back,
      Tcp.tick_row_for_take mem s i now = ok (true, after) ∧
      TickFrame mem s after i ∧ SlotSome mem after i current ∧ current.state = .Closed ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back) ∧
      after = raiseFlags current { s with rows := back (some current) } ∧
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now > row.now then now else row.now } now = ok current := by
  have reached := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row now).mp deadline
  let newer := if row.now.val < now.val then now else row.now
  let reports := { row.reports with close := conn.CloseReport.Normal, pending := true }
  let current := TcpLayerTopCloseSpec.closedRow { row with now := newer, reports := reports }
  have dueNative : conn.Conn.time_wait_due mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := newer } now = ok true := by
    rw [TcpLayerTopCloseSpec.time_wait_due_spec]
    change ok (TcpLayerTopCloseSpec.isTimeWaitDue row now) = ok true
    rw [deadline]
  have closeRun := TcpLayerTopCloseSpec.tick_time_wait_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now dueNative
  have trigger : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rcases reached.2 with finite | atFar
    · have wakeLe : row.timers.wake.val ≤ row.timers.time_wait.val := by
        rw [wake]
        exact (Nat.min_le_right ..).trans ((Nat.min_le_right ..).trans (Nat.min_le_left ..))
      exact .inl ⟨wakeLe.trans finite.2, lt_of_le_of_lt wakeLe finite.1⟩
    · exact .inr atFar
  have actual := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now).trans closeRun
  have run : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now current := by
    simp only [TickRun, trigger, ↓reduceIte]
    exact actual
  obtain ⟨count, counted, inside, observed⟩ := slot
  obtain ⟨old, back, read, mutate⟩ := laws.rows.1 s.rows i
  rw [observed] at read
  obtain rfl := Result.ok_injective read
  let after : Tcp M Bf Rn Rw Ow Ls := raiseFlags current { s with rows := back (some current) }
  have noListen : backToListen row.state current.state = false := by
    rw [reached.1]
    rfl
  have taken : Tcp.tick_row_for_take mem s i now = ok (true, after) := by
    rw [tick_row_for_take_spec mem s i now row current back mutate run]
    simp only [noListen, Bool.false_eq_true, ↓reduceIte]
    rfl
  obtain ⟨sameCount, rows⟩ := laws.rows.2.1 s.rows i row back mutate current
  refine ⟨after, current, back, taken, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sameCount, ?_⟩,
    ⟨count, sameCount.trans counted, inside, ?_⟩, rfl, mutate, rfl, actual⟩
  · intro j different
    exact (rows j).trans (ite_eq_right different)
  · exact (rows i).trans (ite_eq_left rfl)

private theorem slot_row_eq {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {s : Tcp M Bf Rn Rw Ow Ls}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

/-- A second match after the selected TIME-WAIT row expires is a listener.
Any matching connection at an untouched slot would duplicate the old tuple. -/
theorem time_wait_next_listener {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i j : Usize} {old closed listener : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {source destination : U16}
    (rows : RowsInv mem laws config key s cs l) (frame : TickFrame mem s after i)
    (oldSlot : SlotSome mem s i old) (oldState : old.state = .TimeWait)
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
      rw [oldState] at state
      cases state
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

/-- A TIME-WAIT row bypasses prediction. The ordinary take may borrow the row
before entering the general path, so the proof follows the returned storage. -/
theorem time_wait_public_take_general {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin) (state : row.state = .TimeWait)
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
    .inl (by rw [state]; trivial)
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

/-- A receive reaching a selected TIME-WAIT deadline closes the actual slot and
keeps the clock and tick events for the next lookup. -/
theorem time_wait_arrival_tick {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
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
        (clock = seq.FAR ∧ row.incarnation.tw_at_far = true)) :=
    ⟨state, deadline.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
  obtain ⟨cs, reads, rows, notBefore, dueBefore⟩ := rel.witness
  obtain ⟨clockRun, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore dueBefore
  have steppedSlot : SlotSome mem steppedHost i row := by
    unfold SlotSome
    rw [show steppedHost.rows = s.rows from sameRows]
    exact slot
  obtain ⟨after, current, _, tickRun, frame, currentSlot, currentClosed, mutate, written, actual⟩ :=
    time_wait_take_tick laws clock steppedSlot
      (steppedNotBefore.timers_wake_eq i row steppedSlot)
      ((TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row clock).mpr ⟨state, deadline⟩)
  obtain ⟨tickEvents, kept, atTick, _, _, _, _, _, _, _, _, _, _, _, onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing
      steppedRel steppedReads steppedRows steppedNotBefore steppedDue sameClock
      steppedSlot mutate actual reached
  rw [← written] at kept
  rw [← clockTime] at atClock onTimeClock
  refine ⟨after, current, clockEvents ++ tickEvents, clockRun, tickRun, frame,
    currentSlot, currentClosed, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using kept
  · intro e member t timeOf
    rcases List.mem_append.mp member with before | after
    · exact atClock e before t timeOf
    · exact atTick e after t timeOf
  · intro recoverable
    simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)

/-- Reuse the actual decoded segment for the second lookup. When it finds
no matching row, the native receive continues on the ticked host. A reset
does not need queue room after the selected slot has expired. -/
theorem time_wait_arrival_after_tick {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true) :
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
        ((∃ next nextRow, next ≠ i ∧ SlotSome mem after next nextRow ∧
          nextRow.state = .Listen ∧ Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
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
  obtain ⟨after, current, events, step, tick, frame, currentSlot, closed, kept, atEvents, onTime⟩ :=
    time_wait_arrival_tick now rel slot deadline
  refine ⟨proto, dg, src, dst, net, bytes, decoded, seg, sy, input, addresses, network,
    datagram, decode, segment, syns, keepSegment, findBefore, after, current, events,
    step, tick, frame, currentSlot, closed, kept, atEvents, onTime, ?_⟩
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after i current true net
    decoded.fields.source_port decoded.fields.destination_port currentSlot with next | ⟨_, noMatch⟩
  · obtain ⟨j, listener, listenerSlot, found⟩ := next
    have steppedSlot : SlotSome mem steppedHost i row := by
      unfold SlotSome
      rwa [rowsSame]
    obtain ⟨cs, reads, rows, notBefore, dueBefore⟩ := rel.witness
    obtain ⟨_, _, _, _, _, _, steppedRows, _, _, _, _⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore dueBefore
    obtain ⟨different, listening⟩ := time_wait_next_listener steppedRows frame steppedSlot
      ((TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row clock).mp deadline).1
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

private theorem time_wait_due_control {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h) (state : row.state = .TimeWait)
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
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := ((rows.slot_wf i row selected).connected four).matched
  have active : ActiveRowInc mem laws s cs l i row inc :=
    ⟨selected, by rw [state]; exact conn.State.noConfusion, last, matched⟩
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
  exact TcpLayerTopCloseArriveTimeWait.timeWait_controlOnly (h := h) (proto := proto)
    reads active split state addr network data (TcpLayerTopCloseArriveCommon.received_netSwap wire)
    (pair ▸ local_) (pair ▸ remote)
    (by rw [← pair, header]; unfold endsToPair; rw [localPort])
    (by rw [← pair, header]; unfold endsToPair; rw [remotePort])
    (by rw [header, ← flags]; exact (Result.ok_injective nativeRst).symm)

/-- The timeout is recorded even when a full reset ring leaves the arrival
offered. An offered record does not add a host input. -/
theorem finish_time_wait_due_untaken {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow Ls} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record b)))
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (kept : TcpTopRel mem laws config key after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now)) :
    ArriveObl mem laws config key s l h now b := by
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  have offered : TcpTopRel mem laws config key after (l ++ events) (h ++ [.offered b]) := by
    refine { kept with kept := { kept.kept with below := ?_, above := ?_, up := ?_, down := ?_ } }
    · simpa [tookBelow_append, tookBelow] using kept.kept.below
    · simpa [tookAbove_append, tookAbove] using kept.kept.above
    · simpa only [ups_append, show ups ([.offered b] : List LayerEv) = [] from rfl,
        List.append_nil] using kept.kept.up
    · simpa only [downs_append, show downs ([.offered b] : List LayerEv) = [] from rfl,
        List.append_nil] using kept.kept.down
  exact ⟨.Done, after, arrived, trivial,
    Or.inr ⟨rfl, prepare positive, control, events, offered, atTime, onTime⟩⟩

/-- A full reset ring leaves a non-reset input offered after the selected
TIME-WAIT row expires, unless the second lookup selects a listener. -/
theorem arrive_time_wait_due_full_queue {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (noReset : ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    ArriveObl mem laws config key s l h now b ∨
      ∃ rows after events index listener net sourcePort destinationPort,
        let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
        Tcp.tick_row_for_take mem (stepped start now) i (effNow start now) = ok (true, after) ∧
        TcpTopRel mem laws config key after (l ++ events) h ∧
        index ≠ i ∧ SlotSome mem after index listener ∧ listener.state = .Listen ∧
        Tcp.find_for mem after net sourcePort destinationPort = ok (some index) := by
  have state := ((TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row (effNow s now)).mp deadline).1
  obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
    time_wait_public_take_general now b rel target state unicast
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    _, find, selected, _⟩ := observed
  let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
  have deadlineStart : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow start now) = true := deadline
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', _, _, after, _, events,
    _, tick, frame, _, _, kept, atTime, onTime, lookup⟩ :=
      time_wait_arrival_after_tick now b startRel startTarget deadlineStart
  have consistent := (input.symm.trans transport)
  injection consistent with upwardEq
  injection upwardEq with protoEq datagramEq
  subst p
  subst d
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  rw [decode] at decode'
  injection (Result.ok_injective decode') with decodeEq
  subst decoded'
  rw [syns] at syns'
  obtain rfl := Result.ok_injective syns'
  rcases lookup with ⟨index, listener, different, slot, listening, found⟩ | ⟨_, _, _, untaken⟩
  · exact .inr ⟨rows, after, events, index, listener, net, decoded.fields.source_port,
      decoded.fields.destination_port, tick, kept, different, slot, listening, found⟩
  · have fullAfter : after.owed_len = Slice.len ((owedLaw laws).view after.owed) := by
      rw [frame.owed_len, frame.owed]
      unfold stepped
      split <;> exact full
    have notRst := noReset proto dg net bytes decoded seg input data decode segment
    have control := time_wait_due_control (h := h) (proto := proto) startRel state
      addresses network data decode segment find selected notRst
    have arrived := publicRun .Untaken after (untaken ce fullAfter notRst)
    rw [← input] at control
    have clockEq := TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
    change (tcpHostForm config.receive_bytes key).At (effNow s now).val events at atTime
    change OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow s now).val (effNow s now).val at onTime
    rw [clockEq] at atTime onTime
    exact .inl (finish_time_wait_due_untaken now b rel full prepare control arrived kept atTime onTime)

/-- With room in the reset ring, the real closed-port continuation follows
the timer close. Both bursts belong to the same effective arrival time. -/
theorem finish_time_wait_due_closed {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow Ls} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (syns : syns_of dg = ok sy) (mark : ce_of net dg = ok ce)
    (keepsSyn : syn_ignored decoded.fields.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (unmatched : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (resume : ∀ r next, Tcp.take_general mem after net bytes sy ce clock = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨src', dst', net', bytes', sy', ce', input, addresses', network', data', syns', mark',
    inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, finish⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  rw [syns] at syns'
  obtain rfl := Result.ok_injective syns'
  rw [mark] at mark'
  obtain rfl := Result.ok_injective mark'
  have localAddress : input.facts.broadcastDestination = false :=
    broadcast.trans unicast
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have suffixClock : (tcpHostForm config.receive_bytes key).clock (l ++ events) clock = clock.val := by
    unfold Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  obtain ⟨next, suffix, _, raw, related, atTime, onTime⟩ :=
    TcpLayerTopHandshakeArriveDispatch.arrive_transport_closed clock proto dg src dst net bytes sy ce
      input decoded segment prior network decode syns keepsSyn unmatched room wire header
      inputBytes inputLocal localAddress broadcast sourceValid pairNet below
      (fun r next => finish after next clock r localAddress)
  have took : Tcp.take_with_ce mem after net bytes sy ce clock = ok (.Closed, next) := by
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using raw
  rw [take_with_ce_no_match_eq mem after net bytes sy ce clock decode unmatched] at took
  have arrived := resume .Closed next took
  rw [suffixClock] at atTime onTime
  refine ⟨.Done, next, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [answer, ← List.append_assoc] using related
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with before | later
    · exact priorAt event before time recorded
    · exact atTime event later time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
  · intro impossible
    cases impossible
  · intro x impossible
    cases impossible

/-- A due TIME-WAIT arrival with reset ring room continues in the CLOSED
port path or selects the actual listener found after the timeout. -/
theorem arrive_time_wait_due_room {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    ArriveObl mem laws config key s l h now b ∨
      ∃ rows after events index listener net sourcePort destinationPort,
        let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
        Tcp.tick_row_for_take mem (stepped start now) i (effNow start now) = ok (true, after) ∧
        TcpTopRel mem laws config key after (l ++ events) h ∧
        index ≠ i ∧ SlotSome mem after index listener ∧ listener.state = .Listen ∧
        Tcp.find_for mem after net sourcePort destinationPort = ok (some index) := by
  have state := ((TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row (effNow s now)).mp deadline).1
  obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
    time_wait_public_take_general now b rel target state unicast
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    keep, _, _, ceRead⟩ := observed
  let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
  have deadlineStart : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow start now) = true := deadline
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', _, _, after, _, events,
    _, tick, frame, _, _, kept, atTime, onTime, lookup⟩ :=
      time_wait_arrival_after_tick now b startRel startTarget deadlineStart
  have consistent := (input.symm.trans transport)
  injection consistent with upwardEq
  injection upwardEq with protoEq datagramEq
  subst p
  subst d
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  rw [decode] at decode'
  injection (Result.ok_injective decode') with decodeEq
  subst decoded'
  rw [syns] at syns'
  obtain rfl := Result.ok_injective syns'
  rcases lookup with ⟨index, listener, different, slot, listening, found⟩ | ⟨unmatched, restart, _, _⟩
  · exact .inr ⟨rows, after, events, index, listener, net, decoded.fields.source_port,
      decoded.fields.destination_port, tick, kept, different, slot, listening, found⟩
  · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
      rw [frame.owed_len, frame.owed]
      unfold stepped
      split <;> exact room
    have cap : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
      intro full
      rw [full, Slice.len_val] at roomAfter
      exact (Nat.lt_irrefl _ roomAfter)
    have clockAfter : after.clock = effNow start now := frame.clock.trans (stepped_clock start now)
    have clockBefore : (effNow start now).val = (tcpHostForm config.receive_bytes key).clock l now :=
      TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv
    have take (r next) (run : Tcp.take_general mem after net bytes sy ce (effNow start now) =
        ok (r, next)) :
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
      rw [← input]
      apply publicRun r next
      rw [restart ce (.inr cap)]
      exact run
    rw [input]
    exact .inl (finish_time_wait_due_closed now (effNow start now) proto dg addresses network data
      decode syns ceRead keep (unicast _ _ _ _ _ input addresses network) unmatched roomAfter
      clockAfter clockBefore kept atTime onTime take)

/-- A reset delivered after the TIME-WAIT timeout is consumed even if
the reset ring is full, unless a listener takes the redispatched segment. -/
theorem arrive_time_wait_due_rst {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b)
    (isReset : ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = true) :
    ArriveObl mem laws config key s l h now b ∨
      ∃ rows after events index listener net sourcePort destinationPort,
        let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
        Tcp.tick_row_for_take mem (stepped start now) i (effNow start now) = ok (true, after) ∧
        TcpTopRel mem laws config key after (l ++ events) h ∧
        index ≠ i ∧ SlotSome mem after index listener ∧ listener.state = .Listen ∧
        Tcp.find_for mem after net sourcePort destinationPort = ok (some index) := by
  have state := ((TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row (effNow s now)).mp deadline).1
  obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
    time_wait_public_take_general now b rel target state unicast
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    _, _, _, _⟩ := observed
  let start : Tcp M Bf Rn Rw Ow Ls := { s with rows := rows }
  have deadlineStart : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow start now) = true := deadline
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', _, _, after, _, events,
    _, tick, frame, _, _, kept, atTime, onTime, lookup⟩ :=
      time_wait_arrival_after_tick now b startRel startTarget deadlineStart
  have consistent := (input.symm.trans transport)
  injection consistent with upwardEq
  injection upwardEq with protoEq datagramEq
  subst p
  subst d
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  rw [decode] at decode'
  injection (Result.ok_injective decode') with decodeEq
  subst decoded'
  rw [syns] at syns'
  obtain rfl := Result.ok_injective syns'
  rcases lookup with ⟨index, listener, different, slot, listening, found⟩ | ⟨unmatched, _, receiveReset, _⟩
  · exact .inr ⟨rows, after, events, index, listener, net, decoded.fields.source_port,
      decoded.fields.destination_port, tick, kept, different, slot, listening, found⟩
  · have rst := isReset proto dg net bytes decoded seg input data decode segment
    obtain ⟨owed, view, raw⟩ := receiveReset ce rst
    have arrived := publicRun .Closed { after with owed := owed } raw
    obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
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
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, rst] at nativeRst
    have wireRst : wireSegment.header.flags.rst = true := by
      rw [header, ← flags]
      exact (Result.ok_injective nativeRst).symm
    have clockAfter : after.clock = effNow start now := frame.clock.trans (stepped_clock start now)
    obtain ⟨suffix, related, later, timed, -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.observe_closed_port_reset (effNow start now) proto dg
        kept clockAfter view network unmatched wire (by rw [header]) (by rw [header])
        wireRst inputBytes inputLocal (broadcast.trans (unicast _ _ _ _ _ input addresses network))
        pairNet below
    have clockBefore : (effNow start now).val = (tcpHostForm config.receive_bytes key).clock l now :=
      TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv
    rw [input] at arrived ⊢
    refine .inl ⟨.Done, _, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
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
    · intro x impossible
      cases impossible

/-- Expose the actual listener writeback after TIME-WAIT expiry to its caller. -/
theorem finish_time_wait_due_listener_ignored_cases
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow Ls} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {P : Prop} {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8))
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (onIgnored : ∀ (back : Option (conn.Conn Bf Rn) → Rw) (arriving : HostForm.Arriving),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut after.rows index = ok (some row, back) →
      arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
        ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      arriving.s.ip.localAddress = arriving.destination →
      arriving.Accepted →
      (discardsBroadcast arriving.arrival || discardsSyn arriving.arrival) = false →
      (∀ offer, TcpProtoSpec.ListenOk offer arriving.arrival .ignore) →
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment arriving.source arriving.destination arriving.s) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
        ok (.Done, { after with
          rows := back (some { row with now := clock })
          reports_owed := row.reports.pending || after.reports_owed }) →
      P) : P := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨observed, read, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flags]
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have accepted : arriving.Accepted := by
    refine ⟨netSwap (TcpSegmentRfc.netOf net), pairNet _ _, ?_⟩
    change Received (netSwap (TcpSegmentRfc.netOf net)) input.bytes (.accept wireSegment)
    rw [inputBytes]
    exact TcpLayerTopCloseArriveCommon.received_netSwap wire
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  obtain ⟨mode, readMode, guard⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [syns] at readMode
  obtain rfl := Result.ok_injective readMode
  rw [admitted] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival
    dsimp only [arriving]
    rw [broadcast, sourceValid, ← TcpLayerTopHandshakeArriveBase.netOf_source_of_network network]
    unfold discardsSyn
    cases net <;> exact (Result.ok_injective guard).symm
  have eligible : (discardsBroadcast arriving.arrival || discardsSyn arriving.arrival) = false :=
    Bool.or_eq_false_iff.mpr ⟨broadcast.trans unicast, noSynDiscard⟩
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
  have ignores (offer : Bool) : TcpProtoSpec.ListenOk offer arriving.arrival .ignore := by
    rcases ignore with reset | ⟨notReset, notAck, notSyn⟩
    · refine .inr (.inr (.inl ?_))
      change wireSegment.header.flags.rst = true
      rw [wireFlags, resetBit]
      exact bne_iff_ne.mpr reset
    · refine .inr (.inr (.inr ?_))
      change wireSegment.header.flags.rst = false ∧ wireSegment.header.flags.ack = false ∧
        wireSegment.header.flags.syn = false
      rw [wireFlags, resetBit, ackBit, synBit, notReset, notAck, notSyn]
      exact ⟨rfl, rfl, rfl⟩
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]
    exact prior.clock_inv.row_now_le index row slot
  obtain ⟨_, _, rows, _, _⟩ := prior.witness
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows.slot_wf index row slot).listener listens).1
  obtain ⟨ends, readEnds, _, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨back, mutate, raw⟩ := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_ignore
    mem laws starting clocked after net bytes sy ce now clock decoded seg initial index row ends
    advance decode segment admitted find tick next readEnds slot listens wakeFar localTime ignore
  exact onIgnored back arriving mutate pair inputLocal accepted eligible ignores below (publicRun _ _ raw)

/-- A listener selected after expiry consumes an ignored segment using
its actual writeback, with the timeout and listener observation at one time. -/
theorem finish_time_wait_due_listener_ignored
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow Ls} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8))
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  refine finish_time_wait_due_listener_ignored_cases now clock proto dg addresses network data syns
    decode segment admitted unicast advance find tick next slot listens ignore clockAfter prior publicRun ?_
  intro back arriving mutate pair inputLocal accepted eligible ignores below arrived
  obtain ⟨suffix, related, atTime, onTime, -⟩ :=
    TcpLayerTopHandshakeArriveDispatch.observe_listener_ignored_segment clock proto dg prior
      clockAfter slot listens mutate network next pair inputLocal accepted eligible ignores below
  refine ⟨.Done, _, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [answer, ← List.append_assoc] using related
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact priorAt event earlier time recorded
    · exact atTime event later time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
  · intro impossible
    cases impossible
  · intro x impossible
    cases impossible

#print axioms time_wait_arrival_tick
#print axioms time_wait_arrival_after_tick
#print axioms finish_time_wait_due_untaken
#print axioms arrive_time_wait_due_full_queue
#print axioms finish_time_wait_due_closed
#print axioms arrive_time_wait_due_room
#print axioms arrive_time_wait_due_rst
#print axioms finish_time_wait_due_listener_ignored

end TcpLayerTopCloseArriveDue
