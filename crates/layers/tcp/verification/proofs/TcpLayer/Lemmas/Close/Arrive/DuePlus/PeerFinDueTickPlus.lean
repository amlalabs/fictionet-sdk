import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Due
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.TimerMade

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow stepped)
open TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopRowsInvPlus
open TcpLayerTopAssembly (IsOpenDataState)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section UnifiedDueTick

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A due tick (`tick_row_due_records_plus`) of a row in `IsCloseOrOpenState`: it keeps the
state or closes the row, and keeps `TcpTopInvPlus`. -/
theorem close_open_due_tick_plus {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s0 cs l)
    (hDue : DueInv deviceMtu mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hco : IsCloseOrOpenState row.state)
    (wake : TcpEffect.tickWakeDue row eff = true)
    (hdeferred : ¬ row.send.una.val < row.send.max.val →
      TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickRowOut mem laws config key cookieKey deviceMtu s0 l h slot row eff closed after ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ events) ∧
      DueInv deviceMtu mem laws after cs' (l ++ events) ∧
      (∀ n, n ≠ slotRecordId slot row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val := by
  subst hclk
  have due : TcpLayerTopTimersTickEarly.TickDue row s0.clock := .inl
    ((TcpEffect.tickWakeDue_iff.mp wake).resolve_right fun far =>
      Nat.lt_irrefl _ (far.1 ▸ hRel.clock_inv.clock_lt_far))
  obtain ⟨_, _, closed, after, -, -, tick, -, -⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock
      (slotInv_of_invs hRel.clock_inv hRel.host_queue hRowsPlus.1 hNB hDue hslot) hslot due
  obtain ⟨out, events, _, kept, atNow, made, cs', reads', rows', notBefore', due', off, onTime⟩ :=
    TcpLayerTopRowsInvPlusPrepare.tick_row_due_records_plus hRel hR hRowsPlus hNB hDue hslot tick due
      (hRowsPlus.2.records slot row hslot).orphan_deadline hdeferred
  obtain ⟨_, _, _, _, frame, _, current, present, isClosed, stateOf⟩ := id out
  exact ⟨closed, after, current, events, cs', tick, out, frame, present, isClosed,
    stateOf.imp_right (·.resolve_right fun back => hco.ne_synReceived back.1),
    ⟨kept.kept, kept.clock_inv, kept.host_queue, ⟨cs', reads', rows', notBefore', due'⟩, kept.only_logged, kept.opened⟩,
    reads', rows', notBefore', due', off, own_of_timerMade made, atNow, onTime⟩

/-- **Arrival-level due-tick producer over `TcpTopInvPlus`:**
steps the host clock (`Tcp.step_clock`) and runs `close_open_due_tick_plus`, with `RowsInvPlus` and `TcpTopInvPlus`
across every branch for any `IsCloseOrOpenState` row. -/
theorem close_open_arrival_due_tick_plus {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i row)
    (hco : IsCloseOrOpenState row.state)
    (wake : TcpEffect.tickWakeDue row (effNow s now) = true)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (clockEvents ++ events) eff.val eff.val := by
  dsimp only
  let clocked := stepped s now
  obtain ⟨step, rowsSame, clockSame, time, clockedRel, clockedReads, clockedRows,
    clockedNotBefore, clockedDue, atClock, timelyClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rowsPlus.1 notBefore dueBefore
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = s.rows from rowsSame]
    exact present
  have clockedRec : RecordsInv deviceMtu laws clocked cs := by
    intro j r' hslot'
    exact rowsPlus.2 j r' (by unfold SlotSome at hslot' ⊢; rwa [← rowsSame])
  have clockedRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu clocked cs
      (l ++ if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []) :=
    ⟨clockedRows, clockedRec⟩
  obtain ⟨closed, after, current, events, cs', htick, _, hframe, currentSlot, isClosed, stateOf,
    hplus, keptReads, keptRowsPlus, keptNotBefore, keptDue, other, own, atTick, timelyTick⟩ :=
    close_open_due_tick_plus clockedRel clockedReads clockedRowsPlus clockedNotBefore clockedDue
      clockSame clockedSlot hco wake deferred
  rw [← time] at atClock timelyClock
  refine ⟨closed, after, current, events, cs', step, htick, hframe, currentSlot, isClosed, stateOf,
    ?_, ?_, ?_, ?_, ?_, other, own, ?_, ?_⟩
  · simpa only [List.append_assoc] using hplus
  · simpa only [List.append_assoc] using keptReads
  · simpa only [List.append_assoc] using keptRowsPlus
  · simpa only [List.append_assoc] using keptNotBefore
  · simpa only [List.append_assoc] using keptDue
  · intro e member t timeOf
    exact (List.mem_append.1 member).elim (fun h0 => atClock e h0 t timeOf)
      (fun h0 => atTick e h0 t timeOf)
  · intro recoverable
    simpa only [List.append_assoc] using timelyTick (timelyClock recoverable)

end UnifiedDueTick

section ClosingDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 3: Due `CLOSING` and `LAST-ACK` arrival producers over `TcpTopInvPlus` -/

/-- **Due `CLOSING` or `LAST-ACK` arrival tick over `TcpTopInvPlus`:**
specializes `close_open_arrival_due_tick_plus` to `row.state = .Closing ∨ row.state = .LastAck`
from `RowsInvPlus`. -/
theorem closing_due_tick_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (hwake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (clockEvents ++ events) eff.val eff.val :=
  close_open_arrival_due_tick_plus now rel reads rowsPlus notBefore dueBefore present
    (IsCloseOrOpenState.of_closing state) (TcpEffect.tickWakeDue_iff.mpr (Or.inl hwake))
    deferred

end ClosingDuePlus

section PeerFinDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 4: Due peer-`<FIN>` arrival producers over `TcpTopInvPlus` -/

/-- **Due peer-`<FIN>` (open-data) arrival tick over `TcpTopInvPlus`:**
specializes `close_open_arrival_due_tick_plus` to `IsOpenDataState row.state` with
`RowsInvPlus`. -/
theorem peerFin_due_tick_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i row)
    (openRow : IsOpenDataState row.state)
    (wake : TcpEffect.tickWakeDue row (effNow s now) = true)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (clockEvents ++ events) eff.val eff.val :=
  close_open_arrival_due_tick_plus now rel reads rowsPlus notBefore dueBefore present
    (IsCloseOrOpenState.of_open openRow) wake
    deferred

end PeerFinDuePlus

#print axioms close_open_due_tick_plus
#print axioms close_open_arrival_due_tick_plus
#print axioms closing_due_tick_plus
#print axioms peerFin_due_tick_plus
end TcpLayerTopCloseArriveDuePlus
