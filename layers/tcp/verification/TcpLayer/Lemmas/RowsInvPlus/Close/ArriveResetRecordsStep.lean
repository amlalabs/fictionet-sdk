import TcpLayer.Lemmas.Handshake.Cookie.Compose.Seat
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Front
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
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
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRoom
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRst
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Leaves.DispatchListenerAfterTimeout
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.FinishListenerAccept
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.TimeWait.ArrivePhase3TimeWait
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Tw.Stay
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.RecordsPreservedArriveOfLeaves
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Tw.TickRowTwRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusTimers
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseTwStay
open TcpLayerTopCloseArriveReopen
open TcpLayerTopCloseArriveLastAckBurst (LastAckCloseRel)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

variable {cookieKey : Option TcpCookieKey}

section TwStay

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Carried row records across Phase 3 close-arrival transitions

Lifts the Phase 3 close-arrival transitions onto the `RowRecords` / `LastRecords` /
`RecordsInv` / `RecordsStep` / `ArriveOblRecords` / `ArriveOblPlus` API:

1. **TIME-WAIT stay** (`TcpLayerTopCloseTwStay`, `TwStayRel`):
   * `twRowFacts_of_recordsInv`, `time_wait_stay_of_recordsInv`, `time_wait_stay_of_plus`,
     `time_wait_challenge_of_recordsInv`, `time_wait_challenge_of_plus`: discharges the
     `CloseArrivalInputs` TIME-WAIT row premises directly from `RecordsInv` / `TcpTopInvPlus`.
   * `rowRecovery_tw_stay`, `rowReads_tw_stay`, `rowRecords_tw_stay`, `lastRecords_tw_stay`,
     `recordsInv_tw_stay`: preserves `RowRecords`, `LastRecords` and `RecordsInv` across
     `TwStayRel` onto `extendLast inc (.entry (.received x m))`.

2. **TIME-WAIT leave / reset & due expiry** (`TcpLayerTopCloseArriveTwLeaves`, `TwResetRel`,
   `TcpLayerTopCloseArriveDue`):
   * `lastRecords_tw_reset`, `recordsInv_tw_reset`: `TwResetRel` leaves the slot `Closed`,
     closing `RecordsInv` via `recordsInv_gone`.
   * `time_wait_arrival_tick_records`: unconditional `RecordsStep` across the due TIME-WAIT
     arrival clock step and `tick_row_for_take` close.
   * `arrive_time_wait_due_records`, `arrive_time_wait_due_plus`: end-to-end
     `ArriveOblRecords` / `ArriveOblPlus` through the second-lookup listener, the CLOSED
     port, a consumed reset or an offered segment.
   * `recordsInv_listener_stay`: preserves `RecordsInv` when a second-lookup listener stays
     `Listen`.

3. **CLOSING / LAST-ACK removal** (`Closing -> TimeWait`, `LastAck -> Closed`,
   `Closing`/`LastAck` reset -> `Closed`):
   * `lastRecords_lastAck_closed`, `recordsInv_lastAck_closed`, `lastAck_close_recordsStep`:
     `LAST-ACK -> CLOSED` on the ACK of our FIN via `recordsInv_gone`.
   * `recordsInv_arrive_reset`, `arrive_reset_recordsStep`, `recordsInv_closing_due_closed`:
     `CLOSING` / `LAST-ACK` reset or due-tick close -> `CLOSED` via `recordsInv_gone`.
   * `rowPathCong_closing_to_timeWait`,
     `rowSackCong_closing_to_timeWait`, `rowReads_closing_to_timeWait`: carry the row records
     across `CLOSING -> TIME-WAIT` (`TwEntered`) on the ACK of our FIN.
-/

/-! ## 1. TIME-WAIT stay (`TcpLayerTopCloseTwStay`, `TwStayRel`) -/

/-- `TwRowFacts` directly from `RowsInv` and `RecordsInv`. -/
theorem twRowFacts_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (b : Bl)
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hRec : RecordsInv laws s cs) :
    TwRowFacts mem laws config key cookieKey s l b where
  idle_off_probes := fun i row _ hsel htw _ => by
    obtain ⟨_, _, _, _, _, _, hact⟩ := hsel.active
    have h4t : HasFourTuple row.state := four_of_timeWait htw
    have connWf := (hRows.slot_wf i row hact.1).connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, hlast, _, _⟩ := connWf h4t
    exact ((hRec i row hact.1).last inc hlast).2.1.tw_probes_zero htw
  ecn_off_quiet := fun i row _ hsel htw hoff => by
    obtain ⟨_, _, _, _, _, _, hact⟩ := hsel.active
    have h4t : HasFourTuple row.state := four_of_timeWait htw
    have connWf := (hRows.slot_wf i row hact.1).connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, hlast, _, _⟩ := connWf h4t
    exact ((hRec i row hact.1).last inc hlast).2.1.ecn_off_quiet h4t hoff

/-- The `time_wait_stay` field of `CloseArrivalInputs` from `RowsInv` and `RecordsInv`. -/
theorem time_wait_stay_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {now : U64} {b : Bl}
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hRec : RecordsInv laws s cs) :
    ∀ i row hasFin, TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin →
      row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
      ∀ cs0 inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
        ActiveRowInc mem laws s cs0 l i row inc → TwStayRel row after clock inc rx →
          TcpLayerTopCloseArriveTimeWait.TwStayOpen row after inc rx :=
  TcpLayerTopCloseTwStay.time_wait_stay (twRowFacts_of_recordsInv b hRows hRec)

end TwStay

section TwLeaves

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditional `RecordsStep` across the due `TIME-WAIT` arrival clock step and
`tick_row_for_take` close (`TcpLayerTopCloseArriveDue.time_wait_arrival_tick`). -/
theorem time_wait_arrival_tick_records [noCookie : NoCookieKey cookieKey] {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (deadline : isTimeWaitDue row (TcpLayerStepClock.effNow s now) = true) :
    let clock := TcpLayerStepClock.effNow s now
    let steppedHost := TcpLayerStepClock.stepped s now
    ∃ after current events,
      Tcp.step_clock mem s now = ok (clock, steppedHost) ∧
      Tcp.tick_row_for_take mem steppedHost i clock = ok (true, after) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem steppedHost after i ∧
      SlotSome mem after i current ∧ current.state = .Closed ∧
      TcpTopRel mem laws config key cookieKey after (l ++ events) h ∧
      RecordsStep mem laws config key cookieKey s cs after (l ++ events) ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clock.val events ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events clock.val clock.val := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  dsimp only
  let clock := TcpLayerStepClock.effNow s now
  let steppedHost := TcpLayerStepClock.stepped s now
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨state, hdl⟩ := (isTimeWaitDue_eq_true_iff row clock).mp deadline
  have reached : row.state = .TimeWait ∧
      ((row.timers.time_wait.val ≤ clock.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (clock = seq.FAR ∧ row.incarnation.tw_at_far = true)) :=
    ⟨state, hdl.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
  obtain ⟨clockRun, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel hR hRows hNB hDue
  have steppedSlot : SlotSome mem steppedHost i row := by
    unfold SlotSome
    rw [show steppedHost.rows = s.rows from sameRows]
    exact slot
  obtain ⟨after, current, _, tickRun, frame, currentSlot, currentClosed, mutate, written, actual⟩ :=
    TcpLayerTopCloseArriveDue.time_wait_take_tick laws clock steppedSlot
      (steppedNotBefore.timers_wake_eq i row steppedSlot)
      ((isTimeWaitDue_eq_true_iff row clock).mpr ⟨state, hdl⟩)
  obtain ⟨tickEvents, kept, atTick, _, _, _, closed1, _, cs', reads', rows', nb', due', off', onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing
      steppedRel steppedReads steppedRows steppedNotBefore steppedDue sameClock
      steppedSlot mutate actual reached
  rw [← written] at kept rows' nb' due'
  rw [← clockTime] at atClock onTimeClock
  have hrecStep : RecordsStep mem laws config key none s cs after (l ++ (clockEvents ++ tickEvents)) := by
    refine ⟨cs', ?_, ?_, ?_, ?_, fun hold => ?_⟩
    · simpa only [List.append_assoc] using reads'
    · simpa only [List.append_assoc] using rows'
    · simpa only [List.append_assoc] using nb'
    · simpa only [List.append_assoc] using due'
    · have holdStepped : RecordsInv laws steppedHost cs :=
        recordsInv_of_rows_eq hold sameRows
      have hrecAfter := recordsInv_write_gone holdStepped steppedSlot mutate
        (by rw [closed1]; exact id) off'
      rwa [← written] at hrecAfter
  refine ⟨after, current, clockEvents ++ tickEvents, clockRun, tickRun, frame,
    currentSlot, currentClosed, ?_, hrecStep, ?_, ?_⟩
  · simpa only [List.append_assoc] using kept
  · intro e member t timeOf
    rcases List.mem_append.mp member with before | later
    · exact atClock e before t timeOf
    · exact atTick e later t timeOf
  · intro recoverable
    simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)

/-- Offered full-queue due `TIME-WAIT` completion carrying `RecordsStep` (`ArriveOblRecords`). -/
theorem finish_time_wait_due_untaken_records
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (control : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
      (tcpReading.below (downs h) (.record b)))
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (kept : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (recStep : RecordsStep mem laws config key cookieKey s cs after (l ++ events))
    (atTime : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)) :
    ArriveOblRecords mem laws config key cookieKey s cs l h now b := by
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  have offered : TcpTopRel mem laws config key cookieKey after (l ++ events) (h ++ [.offered b]) := by
    refine { kept with kept := { kept.kept with below := ?_, above := ?_, up := ?_, down := ?_ } }
    · simpa [tookBelow_append, tookBelow] using kept.kept.below
    · simpa [tookAbove_append, tookAbove] using kept.kept.above
    · simpa only [ups_append, show ups ([.offered b] : List LayerEv) = [] from rfl,
        List.append_nil] using kept.kept.up
    · simpa only [downs_append, show downs ([.offered b] : List LayerEv) = [] from rfl,
        List.append_nil] using kept.kept.down
  exact ⟨.Done, after, arrived, trivial,
    Or.inr ⟨rfl, prepare positive, control, events, ⟨offered, recStep⟩, atTime, onTime⟩⟩

/-- A due TIME-WAIT arrival whose second take continues on the ticked host `after`: the
tick's records step to `(after, cs')` and the continuation's kept rows at `cs'` give the
arrival's obligation at the witness `cs`. -/
theorem finish_time_wait_due_after_records
    {s after next : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l events suffix : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (clock : U64)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, next))
    (recs : RecordsInv laws s cs → RecordsInv laws after cs')
    (same : TcpLayerTopArriveOver.RowsSameAt mem laws config key cookieKey after cs' next
      (l ++ events ++ suffix) (h ++ [.below b]))
    (atTime : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clock.val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (later : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clock.val suffix)
    (laterOn : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ events) suffix
      clock.val clock.val) :
    ArriveOblRecords mem laws config key cookieKey s cs l h now b := by
  obtain ⟨rel', count, rowsEq, reads, rows, notBefore, due⟩ := same
  refine ⟨.Done, next, arrived, trivial, .inl ⟨events ++ suffix,
    ⟨?_, cs', ?_, ?_, ?_, ?_, fun hold => recordsInv_of_rows (recs hold) count rowsEq⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · simpa only [answer, List.append_assoc] using rel'
  · simpa only [List.append_assoc] using reads
  · simpa only [List.append_assoc] using rows
  · simpa only [List.append_assoc] using notBefore
  · simpa only [List.append_assoc] using due
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with early | late
    · exact atTime event early time recorded
    · exact later event late time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using laterOn (onTime recoverable)
  · intro impossible
    cases impossible
  · intro x impossible
    cases impossible

/-- Compose the timeout and listener records steps with their arrival logs. -/
private theorem finish_time_wait_due_listener_records
    {s after : Tcp M Bf Rn Rw Ow} {cs middle : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv} {now clock : U64} {b : Bl}
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (recordsMiddle : RecordsInv laws s cs → RecordsInv laws after middle)
    (priorAt : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (listenerRun : ∃ final suffix, (tcpTakes mem).arrive s now b = ok (.Done, final) ∧
      TcpTopRel mem laws config key cookieKey final (l ++ events ++ suffix) (h ++ .below b :: answer .Done) ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key cookieKey after middle final (l ++ events ++ suffix)) :
    ArriveOblRecords mem laws config key cookieKey s cs l h now b := by
  obtain ⟨next, suffix, arrived, related, atTime, onTime, finalRecords⟩ := listenerRun
  obtain ⟨final, reads, rows, notBefore, due, records⟩ := finalRecords
  refine ⟨.Done, next, arrived, trivial, .inl ⟨events ++ suffix,
    ⟨?_, final, ?_, ?_, ?_, ?_, fun hold => records (recordsMiddle hold)⟩, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [answer, List.append_assoc] using related
  · simpa only [List.append_assoc] using reads
  · simpa only [List.append_assoc] using rows
  · simpa only [List.append_assoc] using notBefore
  · simpa only [List.append_assoc] using due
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

/-- The ignored segment after TIME-WAIT expiry preserves the listener records. -/
theorem finish_time_wait_due_listener_ignored_records [noCookie : NoCookieKey cookieKey] {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {initial index : Usize} {row : conn.Conn Bf Rn}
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
      (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧
      ((seg.flags &&& arrive.SYN) = 0#u8 ∨ (seg.flags &&& arrive.FIN) ≠ 0#u8)))
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (tickRecords : RecordsStep mem laws config key cookieKey s cs after (l ++ events))
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveOblRecords mem laws config key cookieKey s cs l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  refine TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored_cases now clock proto dg
    addresses network data syns decode segment admitted unicast advance find tick next slot listens
    ignore clockAfter prior publicRun ?_
  intro back arriving mutate pair inputLocal accepted eligible ignores below arrived
  obtain ⟨middle, readMiddle, rowsMiddle, nbMiddle, dueMiddle, recordsMiddle⟩ := tickRecords
  obtain ⟨suffix, related, atTime, onTime, finalRecords⟩ :=
    TcpLayerTopRowsInvPlusArrive.observe_listener_ignored_segment_with clock proto dg prior
      clockAfter slot listens mutate network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next) pair inputLocal accepted eligible ignores below
      readMiddle rowsMiddle nbMiddle dueMiddle
  exact finish_time_wait_due_listener_records clockBefore recordsMiddle priorAt priorOnTime
    ⟨_, suffix, arrived, related, atTime, onTime, finalRecords⟩

/-- After the actual timeout, carry records through the second lookup's listener,
CLOSED port, consumed reset or offered segment. -/
theorem arrive_time_wait_due_records [noCookie : NoCookieKey cookieKey]
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : isTimeWaitDue row (TcpLayerStepClock.effNow s now) = true)
    (unicast : DestinationUnicast b)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now) :
    ArriveOblRecords mem laws config key cookieKey s cs l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have state := ((isTimeWaitDue_eq_true_iff row (TcpLayerStepClock.effNow s now)).mp deadline).1
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, data,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := dgCeBit dg
  have readCe : ce_of net dg = ok ce := ce_of_eq_dgCeBit addresses network
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    .inl (by rw [state]; trivial)
  obtain ⟨rows, same, raw⟩ :=
    TcpLayerTopCloseArriveUntaken.take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now
      decode find slot fin closing
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have eqStart : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem start s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl, rfl, rfl⟩
  have startRel : TcpTopRel mem laws config key none start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv eqStart rel
  have startRows : RowsInv mem laws config key none start cs l :=
    TcpLayerTopHandshakeSynSentDue.rowsInv_of_rowsEquiv eqStart hRows
  have startNB : NotBeforeInv mem laws start cs l :=
    TcpLayerTopHandshakeSynSentDue.notBeforeInv_of_rowsEquiv eqStart hNB
  have startDue : DueInv mem laws start cs l :=
    TcpLayerTopHandshakeSynSentDue.dueInv_of_rowsEquiv eqStart hDue
  have startSlot : SlotSome mem start i row := by
    obtain ⟨cnt, hcnt, hlt, hr⟩ := slot
    exact ⟨cnt, same.1.trans hcnt, hlt, (same.2 i).trans hr⟩
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopCloseArriveUntaken.find_for_congr_ok mem same net _ _ find
  have publicRun : ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro r after run
    have rerun : Tcp.take_general mem { s with clock := TcpLayerStepClock.effNow s now, rows := rows }
        net bytes sy ce (TcpLayerStepClock.effNow s now) =
        Tcp.take_general mem start net bytes sy ce now := by
      exact (TcpLayerTakeGeneral.take_general_step mem start net bytes sy ce now).symm
    rw [input]
    exact TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s after now proto dg
      addresses network data syns readCe (raw.trans (rerun.trans run))
      (unicast _ _ _ _ _ input addresses network)
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨seg, segment, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have keepSegment : syn_ignored seg.flags sy net = ok false := by rw [flags]; exact keep
  have rowsSame : (TcpLayerStepClock.stepped start now).rows = start.rows := by
    unfold TcpLayerStepClock.stepped
    split <;> rfl
  have findBefore : Tcp.find_for mem (TcpLayerStepClock.stepped start now) net
      decoded.fields.source_port decoded.fields.destination_port = ok (some i) := by
    rw [TcpLayerFindFor.find_for_of_rows rowsSame]
    exact found
  have deadlineStart : isTimeWaitDue row (TcpLayerStepClock.effNow start now) = true := deadline
  obtain ⟨after, current, events, step, tick, frame, currentSlot, closed, kept, recStepStart, atTime, onTime⟩ :=
    time_wait_arrival_tick_records now startRel hR startRows startNB startDue startSlot deadlineStart
  have recStep : RecordsStep mem laws config key none s cs after (l ++ events) := by
    obtain ⟨cs', r1, r2, r3, r4, hrec⟩ := recStepStart
    exact ⟨cs', r1, r2, r3, r4, fun hold =>
      hrec (recordsInv_of_rows hold same.1 same.2)⟩
  have afterClock : after.clock = TcpLayerStepClock.effNow start now :=
    frame.clock.trans (TcpLayerStepClock.stepped_clock start now)
  have sameLen : after.owed_len = s.owed_len := by
    rw [frame.owed_len]
    unfold TcpLayerStepClock.stepped
    split <;> rfl
  have sameOwed : after.owed = s.owed := by
    rw [frame.owed]
    unfold TcpLayerStepClock.stepped
    split <;> rfl
  have clockBefore : (TcpLayerStepClock.effNow start now).val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after i current true net
    decoded.fields.source_port decoded.fields.destination_port currentSlot with next | ⟨_, noMatch⟩
  · obtain ⟨index, listener, listenerSlot, foundNext⟩ := next
    have steppedSlot : SlotSome mem (TcpLayerStepClock.stepped start now) i row := by
      unfold SlotSome; rwa [rowsSame]
    obtain ⟨_, _, _, _, _, _, steppedRows, _, _, _, _⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel hR startRows startNB startDue
    obtain ⟨_, listening⟩ := TcpLayerTopCloseArriveDue.time_wait_next_listener
      steppedRows frame steppedSlot state currentSlot closed listenerSlot findBefore foundNext
    let clock := TcpLayerStepClock.effNow start now
    have broadcastFree := unicast _ _ _ _ _ input addresses network
    have publicTransport : ∀ r final, Tcp.take_general mem start net bytes sy ce now = ok (r, final) →
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
      intro r final took
      simpa only [input] using publicRun r final took
    rw [input]
    -- The confirm hook on the listener the second lookup named: a confirming <ACK> it seats
    -- (RFC 4987 §3.6), or the host as it was.
    rcases TcpLayerCookieListenSplit.confirm_cases laws (net := net) (decoded := decoded) (sg := seg)
        (syns := sy) (eff := clock) (by obtain ⟨_, _, _, read⟩ := listenerSlot; exact read) with
      quiet | seated
    rotate_left
    · obtain ⟨middle, reads, rows, nb, due, recs⟩ := recStep
      obtain ⟨r, final, suffix, run, related, atSuffix, onSuffix, records⟩ :=
        TcpLayerCookieListenSplit.seatOut_of_datagram (ce := ce) TcpLayerCookieCompose.cookieSeatStep
          addresses network data syns decode segment keepSegment broadcastFree step
          (.moved findBefore tick foundNext) listenerSlot listening
          (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows listenerSlot listening foundNext)
          afterClock kept reads rows nb due seated
      exact finish_time_wait_due_listener_records clockBefore recs atTime onTime
        ⟨final, suffix, publicTransport r final run, related, atSuffix, onSuffix, records⟩
    refine TcpLayerTopCloseArriveTwLeaves.dispatch_listener_after_timeout (laws := laws)
      now clock sy ce step decode segment keepSegment findBefore tick foundNext listenerSlot
      listening kept.clock_inv.owed_len_le ?_ ?_ ?_ ?_ ?_ quiet
    · intro ignore
      exact finish_time_wait_due_listener_ignored_records now clock proto dg addresses network data
        syns decode segment keepSegment broadcastFree step findBefore tick foundNext listenerSlot
        listening ignore afterClock clockBefore kept atTime onTime recStep publicTransport
    · intro noRst fullAfter took
      have full : s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
        rw [← sameLen, ← sameOwed]
        exact fullAfter
      have control := TcpLayerTopCloseArriveTwLeaves.due_control (h := h) (proto := proto)
        startRel state addresses network data decode segment found startSlot (by simp [noRst])
      exact finish_time_wait_due_untaken_records now _ rel full prepare control
        (publicTransport _ _ took) kept recStep
        (by rw [← clockBefore]; exact atTime) (by rw [← clockBefore]; exact onTime)
    · intro noRst ackSet room
      obtain ⟨middle, reads, rows, nb, due, recs⟩ := recStep
      exact finish_time_wait_due_listener_records clockBefore recs atTime onTime
        (TcpLayerTopCloseArriveTwListener.listener_reset_ack_after_timeout now clock proto dg
          addresses network data syns decode segment keepSegment broadcastFree step findBefore
          tick foundNext listenerSlot listening noRst ackSet room afterClock kept publicTransport
          reads rows nb due)
    · intro noRst noAck synSet noFin usable
      obtain ⟨middle, reads, rows, nb, due, recs⟩ := recStep
      exact finish_time_wait_due_listener_records clockBefore recs atTime onTime
        (TcpLayerTopCloseArriveTwListener.listener_accept_after_timeout now clock proto dg
          addresses network data syns decode segment keepSegment broadcastFree step findBefore
          tick foundNext listenerSlot listening noRst noAck synSet noFin usable afterClock kept
          publicTransport reads rows nb due)
    · intro noRst noAck synSet noFin rejected room
      obtain ⟨middle, reads, rows, nb, due, recs⟩ := recStep
      have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
        fun _ _ _ _ matched => matched.settings_reads.1
      exact finish_time_wait_due_listener_records clockBefore recs atTime onTime
        (TcpLayerTopCloseArriveTwListener.listener_zero_mss_after_timeout offerRead now clock
          proto dg addresses network data syns decode segment keepSegment broadcastFree step
          findBefore tick foundNext listenerSlot listening noRst noAck synSet noFin rejected room
          afterClock kept publicTransport reads rows nb due)
  · obtain ⟨src', dst', net', bytes', sy', _, segIn, addresses', network', data', syns', _,
      inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
        TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
    rw [addresses] at addresses'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
    rw [network] at network'
    obtain rfl := Option.some.inj (Result.ok_injective network')
    rw [data] at data'
    obtain rfl := Result.ok_injective data'
    rw [syns] at syns'
    obtain rfl := Result.ok_injective syns'
    have unicastIn : segIn.facts.broadcastDestination = false :=
      broadcast.trans (unicast _ _ _ _ _ input addresses network)
    obtain ⟨wireSeg, wireReceived, header, _⟩ :=
      TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
    have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
      cases net <;> exact wireReceived
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases fullAfter : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · have full : s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
          rw [← sameLen, ← sameOwed]
          exact fullAfter
        have notRst := resetFlag
        obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        have untakenRun := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
          mem laws start (TcpLayerStepClock.stepped start now) after net bytes sy ce now
          (TcpLayerStepClock.effNow start now) decoded seg i present echo
          step decode segment keepSegment stamps findBefore tick noMatch).1 fullAfter notRst
        have arrived := publicRun .Untaken after untakenRun
        have control := TcpLayerTopCloseArriveTwLeaves.due_control (h := h) (proto := proto)
          startRel state addresses network data decode segment found startSlot notRst
        rw [← input] at control
        have clockEq := TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
        change (tcpHostForm config.receive_bytes key (tcpCookieTags none)).At (TcpLayerStepClock.effNow s now).val events at atTime
        change OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags none)) l events
          (TcpLayerStepClock.effNow s now).val (TcpLayerStepClock.effNow s now).val at onTime
        rw [clockEq] at atTime onTime
        exact finish_time_wait_due_untaken_records now b rel full prepare control arrived kept recStep atTime onTime
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := kept.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same
            apply fullAfter
            apply UScalar.eq_of_val_eq
            rw [Slice.len_val]
            exact same
          omega
        have stepAfter : Tcp.step_clock mem after (TcpLayerStepClock.effNow start now) = ok (TcpLayerStepClock.effNow start now, after) :=
          TcpLayerStepClock.step_clock_at_clock mem afterClock
        have restart := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
          start (TcpLayerStepClock.stepped start now) after net bytes sy ce now (TcpLayerStepClock.effNow start now)
          decoded seg i step stepAfter decode segment keepSegment findBefore tick noMatch
          (.inl resetFlag)
        obtain ⟨cs', reads', rows', nb', due', recs⟩ := recStep
        obtain ⟨next, suffix, raw, same, later, laterOn⟩ :=
          TcpLayerTopRowsInvPlusArrive.arrive_transport_closed_with (TcpLayerStepClock.effNow start now) proto dg src dst net
            bytes sy ce segIn decoded wireSeg kept network decode syns keep noMatch roomAfter wire
            header inputBytes inputLocal unicastIn broadcast sourceValid pairNet below
            (TcpLayerCookieCongr.overflowNone_of_noKey (by cookie_none) _ _ _ _) reads' rows' nb' due'
        have toCe : ∀ c : Bool,
            (if c then Tcp.take_with_ce mem after net bytes sy true (TcpLayerStepClock.effNow start now)
             else Tcp.take mem after net bytes sy (TcpLayerStepClock.effNow start now)) = ok (.Closed, next) →
            Tcp.take_with_ce mem after net bytes sy c (TcpLayerStepClock.effNow start now) = ok (.Closed, next) := by
          intro c run
          cases c <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using run
        have took := toCe ce raw
        rw [TcpLayerTopCloseArriveUntaken.take_with_ce_no_match_eq mem after net bytes sy ce _
          decode noMatch] at took
        have arrived := publicRun .Closed next (restart.trans took)
        have suffixClock : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) (TcpLayerStepClock.effNow start now) =
            (TcpLayerStepClock.effNow start now).val := by
          unfold Rfc.clock
          rw [← kept.clock_inv.clock_eq, afterClock]; clock_max
        rw [suffixClock] at later laterOn
        rw [← input] at same
        exact finish_time_wait_due_after_records now b (TcpLayerStepClock.effNow start now) clockBefore arrived recs same
          atTime onTime later laterOn
    · obtain ⟨owed', view, raw⟩ :=
        TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec mem laws start
          (TcpLayerStepClock.stepped start now) after net bytes sy ce now (TcpLayerStepClock.effNow start now)
          decoded seg i step decode segment keepSegment findBefore tick noMatch resetFlag
      have arrived := publicRun .Closed { after with owed := owed' } raw
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [TcpLayerHas.has_eq, resetFlag] at nativeRst
      have wireRst : wireSeg.header.flags.rst = true := by
        rw [header, ← flags]
        exact (Result.ok_injective nativeRst).symm
      obtain ⟨cs', reads', rows', nb', due', recs⟩ := recStep
      obtain ⟨suffix, same, later, laterOn⟩ :=
        TcpLayerTopRowsInvPlusArrive.observe_closed_port_reset_with (TcpLayerStepClock.effNow start now) proto dg kept afterClock
          view network noMatch wire (by rw [header]) (by rw [header]) wireRst inputBytes inputLocal
          unicastIn pairNet below reads' rows' nb' due'
      rw [← input] at same
      exact finish_time_wait_due_after_records now b (TcpLayerStepClock.effNow start now) clockBefore arrived recs same
        atTime onTime later laterOn

/-- A due TIME-WAIT arrival preserves the carried invariant. -/
theorem arrive_time_wait_due_plus [noCookie : NoCookieKey cookieKey]
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : isTimeWaitDue row (TcpLayerStepClock.effNow s now) = true)
    (unicast : DestinationUnicast b)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now) :
    ArriveOblPlus mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.mono
    (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 hRowsPlus.2)
    (arrive_time_wait_due_records now b H.toRel hR hRowsPlus.1 hNB hDue
      target deadline unicast prepare)

/-- A selected TIME-WAIT row carries its records through either expiry or the live take. -/
theorem arrive_time_wait_plus [noCookie : NoCookieKey cookieKey]
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (target : TargetsRow mem s b i row hasFin) (state : row.state = .TimeWait)
    (unicast : DestinationUnicast b)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now) :
    ArriveOblPlus mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  by_cases due : TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now
  · exact arrive_time_wait_due_plus now b H target due unicast prepare
  have selected := TcpLayerTopCloseArrivalRoute.selectedCloseArrival H.toRel target
    (four_of_timeWait state)
  have userTimeout : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val) := by
    rw [TcpLayerTopCloseArrivalRoute.timeWaitUserTimeout selected state]
    exact fun expired => Nat.lt_irrefl _ expired.1
  obtain ⟨_, _, _, _, _, _, active⟩ := selected.active
  obtain ⟨cs, reads, rows, notBefore, hDue⟩ := H.witness
  have stayed := time_wait_stay_of_recordsInv (b := b) rows.1 rows.2
    i row hasFin selected state due
  have records := TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait_live_records mem laws config key now b H.toRel
    target state (Bool.eq_false_of_not_eq_true due) userTimeout unicast
    (active.2.2.2.tw_retransmit_clear state)
    (fun _ _ matched => matched.2.2.2.settings_reads.1)
    reads rows.1 notBefore hDue
    (fun _ matched => ⟨matched.2.2.2.settings_reads.2.1, matched.2.2.2.settings_reads.2.2.1,
      ((rows.reads matched.1 matched.2.2.1).challenge_sync (four_of_timeWait state)).2
        config.receive_bytes key⟩)
    stayed
  exact TcpLayerTopArriveOver.ArriveOblOver.mono
    (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 rows.2) records

end TwLeaves

section ClosingLastAck

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RecordsInv` preserved across `LAST-ACK -> CLOSED` (`LastAckCloseRel`) via `recordsInv_gone`. -/
theorem recordsInv_lastAck_closed {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {i : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s i row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i = ok (some c'))
    (hclose : LastAckCloseRel laws config i row c' now1)
    (cs'_other : ∀ n, n ≠ slotRecordId i row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hclose.state]; exact id) cs'_other

/-- Lifts a `LAST-ACK -> CLOSED` witness tuple to `RecordsStep`. -/
theorem lastAck_close_recordsStep {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {i : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s i row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i = ok (some c'))
    (hclose : LastAckCloseRel laws config i row c' now1)
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ slotRecordId i row → cs' n = cs n) :
    RecordsStep mem laws config key cookieKey s cs s' l' :=
  recordsStep_of_tuple H (fun _ off hold =>
    recordsInv_lastAck_closed hold count other hslot at_row hclose off)

/-! ### 5b. `CLOSING` / `LAST-ACK` reset & due-tick close -> `CLOSED` -/

/-- `RecordsInv` preserved across an accepted `<RST>` closing slot `at_` (`row'.state = .Closed`)
via `recordsInv_gone`. -/
theorem recordsInv_arrive_reset {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = .Closed)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hstate]; exact id) cs'_other

/-- Lifts an accepted `<RST>` (`arrive_reset_step_rel`) witness tuple to `RecordsStep`. -/
theorem arrive_reset_recordsStep {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = .Closed)
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsStep mem laws config key cookieKey s cs s' l' :=
  recordsStep_of_tuple H (fun _ off hold =>
    recordsInv_arrive_reset hold count other hslot at_row hstate off)

end ClosingLastAck

end TcpLayerTopRowsInvPlusClose

#print axioms TcpLayerTopRowsInvPlusClose.twRowFacts_of_recordsInv
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_stay_of_recordsInv
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_arrival_tick_records
#print axioms TcpLayerTopRowsInvPlusClose.finish_time_wait_due_untaken_records
#print axioms TcpLayerTopRowsInvPlusClose.finish_time_wait_due_after_records
#print axioms TcpLayerTopRowsInvPlusClose.arrive_time_wait_due_records
#print axioms TcpLayerTopRowsInvPlusClose.arrive_time_wait_due_plus
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_lastAck_closed
#print axioms TcpLayerTopRowsInvPlusClose.lastAck_close_recordsStep
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_arrive_reset
#print axioms TcpLayerTopRowsInvPlusClose.arrive_reset_recordsStep
