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
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import (TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep cookieKey)
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.ArrivalDueTickRecords
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 2: a data arrival on an open row with a timer due

An arrival on an open data row (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2,
CLOSE-WAIT) whose wake is reached at the arrival clock first steps the host
clock and runs the row's timers (`Tcp.take_general`: `Tcp.step_clock`, then
`Tcp.tick_row_for_take`, `output.rs` `Conn::tick`; RFC 9293 §3.8.3,
§3.10.8).

`data_due_tick` reads that clock step and tick off the native code: the
ticked host keeps `TcpTopRel` and the record invariants with the clock and
tick events, at the arrival clock and on time, and the row is in its state
or CLOSED. Its inputs are exactly the Phase 4 tick receipts the live
assembly names (`timerTickRecordInputs`, `timerTickDeferredReceipt`).

`data_due_closed_not_row`: when the tick closes the row (an R2 abort, a
user timeout or a keep-alive abort) and the second lookup finds no row,
the take answers `.Untaken` or `.Closed`, never `.Row`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTickRowForTake TcpLayerTopTimersTickRelOut

set_option autoImplicit false

namespace TcpLayerTopDataArriveDue

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The due tick of an open data row inside the take.** On any host `s`
related to its log `l`, an arrival at `now` whose selected open data row
`row` has its wake reached at the take's clock `effNow s now`: the take's
`Tcp.step_clock` and `Tcp.tick_row_for_take` of that slot, the ticked host
related to `l ++ (clockEvents ++ events)` with its record invariants, the
row written back in its state or CLOSED (`closed` exactly when CLOSED), the
events the host's own, at the take's clock and on time. -/
theorem data_due_tick
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key cookieKey s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerStepClock.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key cookieKey)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (inv : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey s l h)
    (slot : SlotSome mem s i row) (openRow : IsOpenDataState row.state)
    (due : row.timers.wake.val ≤ (TcpLayerStepClock.effNow s now).val ∧
      row.timers.wake.val < seq.FAR.val)
    [noCookie : NoCookieKey cookieKey] :
    let eff := TcpLayerStepClock.effNow s now
    let clocked := TcpLayerStepClock.stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopRel mem laws config key cookieKey after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l (clockEvents ++ events) eff.val eff.val := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  dsimp only
  have rel := inv.toRel
  obtain ⟨cs, reads, rows, notBefore, dueBefore⟩ := inv.witness
  obtain ⟨closed, after, current, events, cs', step, tick, frame, currentSlot, isClosed, state,
    kept, keptReads, keptRows, keptNotBefore, keptDue, _, own, atEff, onTime⟩ :=
    TcpLayerTopTimersTickRtoOk.arrival_due_tick_records now rel reads rows.rows notBefore dueBefore
      slot (Or.inl due) (timerTickRecordInputs now rel reads slot)
      (rows.2 i row slot).orphan_deadline timerTickDeferredReceipt
  have openState : current.state = row.state ∨ current.state = .Closed := by
    rcases state with same | closedState | ⟨synReceived, _⟩
    · exact Or.inl same
    · exact Or.inr closedState
    · exact absurd synReceived (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.1
  exact ⟨closed, after, current, events, cs', step, tick, frame, currentSlot, isClosed, openState,
    kept, keptReads, keptRows, keptNotBefore, keptDue, own, atEff, onTime⟩

#print axioms data_due_tick

/-- **A take whose tick closes the selected row and finds no other row
answers `.Untaken` or `.Closed`.** The selected slot `i` of the clocked
host is ticked to CLOSED (`closed = true`), and the second lookup on the
ticked host finds nothing: the take keeps the arrival offered (full reset
ring, no RST) or answers the closed port (`.Closed`). In particular it is
never `.Row`. -/
theorem data_due_closed_not_row (_laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now eff : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (i : Usize)
    (clock : Tcp.step_clock mem s now = ok (eff, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags sy net = ok false)
    (selected : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (tick : Tcp.tick_row_for_take mem clocked i eff = ok (true, ticked))
    (noMatch : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (noKey : s.cookies = none := by cookie_none) :
    ∀ arrived after, Tcp.take_general mem s net bytes sy ce now = ok (arrived, after) →
      arrived = .Untaken ∨ arrived = .Closed := by
  intro arrived after run
  cases TcpLayerTakeGeneral.to_run mem run with
  | dropped _ decode' =>
    rw [decode] at decode'; cases TcpLayerArrive.ok_inj decode'
  | ignored _ decode' segment' ignore =>
    rw [decode] at decode'; cases TcpLayerArrive.ok_inj decode'
    rw [segment] at segment'; cases TcpLayerArrive.ok_inj segment'
    rw [keep] at ignore; cases TcpLayerArrive.ok_inj ignore
  | kept clock' decode' segment' _ found =>
    rw [clock] at clock'; cases TcpLayerArrive.ok_inj clock'
    rw [decode] at decode'; cases TcpLayerArrive.ok_inj decode'
    rw [segment] at segment'; cases TcpLayerArrive.ok_inj segment'
    cases found with
    | untaken find => rw [selected] at find; cases TcpLayerArrive.ok_inj find
    | closed find => rw [selected] at find; cases TcpLayerArrive.ok_inj find
    | row find tick' =>
      rw [selected] at find; cases TcpLayerArrive.ok_inj find
      rw [tick] at tick'; cases TcpLayerArrive.ok_inj tick'
    | gone => exact Or.inl rfl
    | goneClosed => exact Or.inr rfl
    | cookie find => rw [selected] at find; cases TcpLayerArrive.ok_inj find
    | goneCookie find tick' findAgain overflow =>
      rw [selected] at find; cases TcpLayerArrive.ok_inj find
      rw [tick] at tick'; cases TcpLayerArrive.ok_inj tick'
      cases TcpLayerArrive.ok_inj ((TcpLayerCookie.cookie_overflow_no_key mem _ _ _ _ _
        (TcpLayerCookie.key_after_tick mem (TcpLayerCookie.key_after_clock mem noKey clock) tick)).symm.trans overflow)
    | moved find tick' findAgain =>
      rw [selected] at find; cases TcpLayerArrive.ok_inj find
      rw [tick] at tick'; cases TcpLayerArrive.ok_inj tick'
      rw [noMatch] at findAgain; cases TcpLayerArrive.ok_inj findAgain

#print axioms data_due_closed_not_row

end TcpLayerTopDataArriveDue
