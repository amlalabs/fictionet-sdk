import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferFreshRecords
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerHostWalks (walk)
open TcpLayerTopTimersWake (Hot planOf MinIn earliest_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersPlan (pull_ne_taken pull_clock_le)
open TcpLayerTopTimersWakeStep (isDefRow HotNonDefIn NonDefLeIn earliest_deferred_spec)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersTickSlot (ActiveAt SlotInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgress

variable {cookieKey : Option TcpCookieKey}

section WalkFacts

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The non-due offer reaches its planner before a finite persist-field
deadline, including when a user call previously advanced the row clock. -/
theorem offer_not_due_persist_not_reached
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (now : U64)
    (clock : row.now.val ≤ s.clock.val)
    (wake : row.timers.wake.val ≤ row.timers.persist.val)
    (notDue : row.timers.wake < seq.FAR → effNow s now < row.timers.wake) :
    seq.reached row.timers.persist row.now = ok false := by
  have rowClock : row.now.val ≤ (effNow s now).val := by
    rw [effNow_val]
    exact clock.trans (Nat.le_max_right _ _)
  have notReached : ¬ (row.timers.persist.val ≤ row.now.val ∧
      row.timers.persist.val < seq.FAR.val) := by
    rintro ⟨due, finite⟩
    have future : (effNow s now).val < row.timers.wake.val := notDue (Nat.lt_of_le_of_lt wake finite)
    exact (Nat.not_lt_of_ge (wake.trans (due.trans rowClock))) future
  simp [TcpLayerTier1.seq_reached_eq, notReached]

#print axioms offer_not_due_persist_not_reached

/-- The actual quiet offer after a Nothing plan preserves the row's incarnation match. -/
theorem offer_tail_planned_nothing_spec
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} (now : U64)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (owes : row.owes = true) (noReset : row.reset = conn.Reset.None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (nothing : planOf mem row = ok output.Planned.Nothing) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back =
      ok (none, { s with rows := back (some { row with owes := false }), clock := effNow s now }) ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm { row with owes := false } inc ∧
    (row.state ≠ .Closed → row.state ≠ .Listen → row.state ≠ .SynSent → row.ack_owed = false) ∧
    (row.state = .SynSent → row.send.next ≠ row.send.iss) := by
  refine ⟨offer_tail_planned_nothing mem now owes noReset seated nothing,
    row_matches_clear_owes mem matched, ?_, ?_⟩
  · exact plan_nothing_no_ack mem row nothing
  · intro state initial
    exact plan_nothing_not_initial_syn mem row nothing (Or.inl state) initial

#print axioms offer_tail_planned_nothing_spec

/-- A non-due offer that finds no output advances only the host clock and
clears the selected row's owes flag. Its only possible event is the clock tick. -/
theorem offer_planned_nothing_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key cookieKey s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (nothing : planOf mem row = ok .Nothing)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val)
    [noCookie : NoCookieKey cookieKey] :
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    let after := { s with rows := back (some { row with owes := false }), clock := effNow s now }
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (none, after) ∧
    TcpTopRel mem laws config key cookieKey after (l ++ es) h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey after cs (l ++ es) ∧
    NotBeforeInv mem laws after cs (l ++ es) ∧ DueInv mem laws after cs (l ++ es) ∧
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  dsimp only
  have call := (offer_of_not_due mem now mutable notDue).trans
    (offer_tail_planned_nothing mem now owes noReset seated nothing)
  obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows, nextNotBefore, nextDue, atClock, timely⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now relation reads rows notBefore due
  have nextSlot : SlotSome mem (stepped s now) i row := by
    unfold SlotSome
    rw [sameRows]
    exact slot
  have nextMutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      (stepped s now).rows i = ok (some row, back) := by rwa [sameRows]
  have clockAdvance : s.clock.val ≤ (stepped s now).clock.val := by
    rw [nextClock, effNow_val]
    exact Nat.le_max_right _ _
  have clockSettled : effNow (stepped s now) now = (stepped s now).clock :=
    TcpLayerStepClock.effNow_of_le _ now (by rw [nextClock, effNow_val]; exact Nat.le_max_left _ _)
  have nextRto (four : HasFourTuple row.state) (hold : row.ecn.timer_hold = false)
      (flight : row.send.una.val < row.send.max.val) :
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨ row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ (stepped s now).clock.val + max 1000 row.rtt.rto.val :=
    (rto four hold flight).imp_right (fun timer => timer.imp_right
      (fun saturated => saturated.trans (Nat.add_le_add_right clockAdvance _)))
  obtain ⟨_, rel', rows', notBefore', due', _, _⟩ :=
    offer_tail_planned_nothing_records mem now nextRel nextReads nextRows nextNotBefore nextDue
      nextSlot nextMutable clockSettled owes noReset seated nothing nextRto
  have afterEq : ({ (stepped s now) with rows := back (some { row with owes := false }) } :
      Tcp M Bf Rn Rw Ow) =
      { s with rows := back (some { row with owes := false }), clock := effNow s now } := by
    unfold stepped effNow
    split <;> rfl
  rw [afterEq] at rel' rows' notBefore' due'
  exact ⟨call, rel', nextReads, rows', notBefore', due', atClock, timely⟩

#print axioms offer_planned_nothing_records

/-- A non-due public offer with no output writes back the selected flight timer. -/
theorem offer_not_due_none_retransmit
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s after : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (noReset : row.reset = .None) (run : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, after)) :
    ∃ next, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ = ok (some next) ∧
      next.timers.retransmit = row.timers.retransmit := by
  rw [offer_of_not_due mem now read notDue] at run
  obtain ⟨_, _, _, _, _, _, _, _, timer⟩ :=
    offer_tail_none mem hRows s after at_ now row back read run
  exact timer noReset

#print axioms offer_not_due_none_retransmit

/-- The real offer suppresses the denied retransmission and carries an owed
ACK through the normal builder and selected row writeback, preserving the
selected row's match to its unchanged connection log. -/
theorem offer_tail_denied_spec
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row checked : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (seats : Bool) (plan : output.Plan)
    (owes : initial.owes = true) (noReset : initial.reset = conn.Reset.None)
    (syn : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial = ok seats)
    (selected : (if seats then seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key (effNow s now) else ok initial) = ok row)
    (planned : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (noRestart : NoIdlePlanRestart mem row (effNow s now) plan)
    (earlier : plan.seq < row.send.max)
    (occupies : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (denied : arrive.Conn.retransmission_allowed mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row plan.flags (effNow s now) = ok (false, checked)) :
    let reached : Prop := row.timers.persist.val ≤ (effNow s now).val ∧
      row.timers.persist.val < seq.FAR.val
    ∃ wake : U64,
      (reached → wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min seq.FAR.val row.timers.idle.val)))) ∧
      (¬ reached → wake = row.timers.wake) ∧
      let current : conn.Conn Bf Rn := { row with
        incarnation.resend := .No,
        incarnation.timers := { row.timers with
          persist := if reached then seq.FAR else row.timers.persist, wake := wake } }
      let clocked := { current with now := if effNow s now > current.now then effNow s now else current.now }
      let install := fun next : conn.Conn Bf Rn => { s with
        rows := back (some next), clock := effNow s now }
      let chooseAck := output.Conn.plan_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst current
      (∀ (lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst)
        {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg},
        RowMatchesInc lwB lwE l nm row inc →
        RowMatchesInc lwB lwE l nm { current with owes := false } inc ∧
        RowMatchesInc lwB lwE l nm clocked inc) ∧
      (chooseAck = ok none →
        offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back = ok (none, install { current with owes := false })) ∧
      (∀ ack, chooseAck = ok (some ack) →
        let build := output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst clocked ack
        (build = ok none → offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back = ok (none, install clocked)) ∧
        (∀ built len, build = ok (some built) → output.Built.length built = ok len →
          offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back =
            ok (some len, { install clocked with prepared := .Row at_, built := built }))) := by
  obtain ⟨wake, whenReached, whenNotReached, operational⟩ :=
    TcpLayerTopTimersEmitRow.plan_row_denied_shape mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial row row checked s.key s.built (effNow s now)
      seats plan syn selected planned (by
        by_cases text : plan.text > 0#u64
        · obtain ⟨idle, rto, idleRun, rtoRun, notDue⟩ := noRestart text
          exact Or.inr ⟨text, idle, rto, idleRun, rtoRun,
            Or.inl ⟨Nat.not_lt_of_ge notDue, rfl⟩⟩
        · exact Or.inl ⟨text, rfl⟩) earlier occupies denied
  refine ⟨wake, whenReached, whenNotReached, ?_⟩
  dsimp only at operational ⊢
  constructor
  · intro lwB lwE l nm inc matched
    refine ⟨row_matches_planner_writeback mem matched false .No row.now _ wake (Nat.le_refl _) (.inr rfl),
      row_matches_planner_writeback mem matched row.owes .No _ _ wake ?_ (.inr rfl)⟩
    split
    · exact Nat.le_of_lt ‹row.now.val < (effNow s now).val›
    · exact Nat.le_refl _
  constructor
  · intro noAck
    apply offer_tail_unprepared_row mem s at_ now initial _ back owes noReset
    rw [operational, noAck, bind_ok]
  · intro ack selectedAck
    constructor
    · intro missing
      apply offer_tail_unprepared_row mem s at_ now initial _ back owes noReset
      rw [operational, selectedAck, bind_ok]
      dsimp only
      rw [missing, bind_ok]
    · intro built len written length
      apply offer_tail_prepared_row mem s at_ now initial _ back built len owes noReset ?_ length
      rw [operational, selectedAck, bind_ok]
      dsimp only
      rw [written, bind_ok]

#print axioms offer_tail_denied_spec

/-- A non-due offer that selects an acknowledgment after retransmission denial
writes the real prepared row and keeps the same chosen connection histories.
Only the effective host-clock event is appended; no transmission is credited. -/
theorem offer_denied_ack_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row checked : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key cookieKey s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (plan : output.Plan)
    (planned : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (noRestart : NoIdlePlanRestart mem row (effNow s now) plan)
    (earlier : plan.seq < row.send.max)
    (occupies : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (denied : arrive.Conn.retransmission_allowed mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row plan.flags (effNow s now) = ok (false, checked))
    (timers : conn.Timers)
    (cleanup : (if row.timers.persist.val ≤ (effNow s now).val ∧ row.timers.persist.val < seq.FAR.val
      then conn.Timers.settle { row.timers with persist := seq.FAR }
      else ok row.timers) = ok timers)
    (ack : output.Plan)
    (selectedAck : output.Conn.plan_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with incarnation.resend := .No, incarnation.timers := timers } = ok (some ack))
    (built : output.Built) (len : Usize)
    (builtAck : output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with incarnation.resend := .No, now := effNow s now, incarnation.timers := timers } ack = ok (some built))
    (length : output.Built.length built = ok len)
    [noCookie : NoCookieKey cookieKey] :
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    let after := { s with
      rows := back (some { row with incarnation.resend := .No, now := effNow s now, incarnation.timers := timers })
      prepared := .Row i
      built := built
      clock := effNow s now }
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after) ∧
    TcpTopRel mem laws config key cookieKey after (l ++ es) h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey after cs (l ++ es) ∧
    NotBeforeInv mem laws after cs (l ++ es) ∧ DueInv mem laws after cs (l ++ es) ∧
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  dsimp only
  have rowClock : row.now.val ≤ (effNow s now).val := by
    have bounded := relation.clock_inv.row_now_le i row slot
    rw [effNow_val]
    exact bounded.trans (Nat.le_max_right _ _)
  have clockEq : (if effNow s now > row.now then effNow s now else row.now) = effNow s now := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      have : ¬ row.now.val < (effNow s now).val := by assumption
      omega
  obtain ⟨wake, whenReached, whenNotReached, frame, noAck, withAck⟩ :=
    offer_tail_denied_spec mem s i now row row checked back false plan owes noReset seated rfl
      planned noRestart earlier occupies denied
  have timerEq : timers = { row.timers with
      persist := if row.timers.persist.val ≤ (effNow s now).val ∧ row.timers.persist.val < seq.FAR.val
        then seq.FAR else row.timers.persist
      wake := wake } := by
    by_cases hit : row.timers.persist.val ≤ (effNow s now).val ∧ row.timers.persist.val < seq.FAR.val
    · rw [ite_eq_left hit] at cleanup
      obtain ⟨nextWake, settled, value⟩ := TcpEffect.settle_exists
        { row.timers with persist := seq.FAR }
      obtain rfl := TcpLayerScoreboard.ok_inj (cleanup.symm.trans settled)
      have sameWake : nextWake = wake := UScalar.eq_of_val_eq (value.trans (whenReached hit).symm)
      simp only [ite_eq_left hit, sameWake]
    · rw [ite_eq_right hit] at cleanup
      obtain rfl := TcpLayerScoreboard.ok_inj cleanup
      simp only [ite_eq_right hit, whenNotReached hit]
  dsimp only at withAck
  rw [clockEq, ← timerEq] at withAck
  have call := (offer_of_not_due mem now mutable notDue).trans
    ((withAck ack selectedAck).2 built len builtAck length)
  have four : HasFourTuple row.state := by
    cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp selectedAck with
    | owed _ synced =>
      cases state : row.state
      all_goals first
        | trivial
        | exact (synced (by simp [TcpEffect.BeforeSync, state])).elim
  obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows, nextNotBefore, nextDue, atClock, timely⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now relation reads rows notBefore due
  have nextSlot : SlotSome mem (stepped s now) i row := by
    unfold SlotSome
    rw [sameRows]
    exact slot
  have nextMutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      (stepped s now).rows i = ok (some row, back) := by rwa [sameRows]
  let nextRow : conn.Conn Bf Rn := { row with incarnation.resend := .No, now := effNow s now, incarnation.timers := timers }
  let after : Tcp M Bf Rn Rw Ow := { s with
    rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMutable nextRow
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
    refine { clock := nextClock.symm
             owed := ?_
             owed_start := ?_
             owed_len := ?_
             key_eq := ?_, generation := ?_, cookies := ?_
             turn := ?_
             deferred_mask := ?_
             deferred_at := ?_
             count := sameCount
             other := ?_
             at_row := ?_ }
    all_goals first
      | intro j different
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) j = _
        rw [readBack]; simp only [different, ↓reduceIte]
      | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) i = _
        rw [readBack]; simp
      | unfold after stepped; split <;> rfl
  have reportsForward : (stepped s now).reports_owed = true → after.reports_owed = true := by
    unfold after stepped
    split <;> exact id
  have adviceForward : (stepped s now).advice_owed = true → after.advice_owed = true := by
    unfold after stepped
    split <;> exact id
  have newSlot (invariant : SlotInv laws config key none cs (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])) (stepped s now).clock
      (stepped s now).reports_owed (stepped s now).advice_owed i row) :
      SlotInv laws config key none cs (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])) after.clock after.reports_owed after.advice_owed i nextRow := by
    have transported := slotInv_denied_ack_selected mem invariant owes four (effNow s now) wake
      (by rw [nextClock]) whenReached whenNotReached
    dsimp only at transported
    rw [clockEq, ← timerEq] at transported
    exact TcpLayerTopTimersTickFrame.slotInv_host transported rfl reportsForward adviceForward
  obtain ⟨rel', rows', notBefore', due'⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records
      (hdtw := fun _ h _ _ => TcpLayerTopInv.DeferredTwLive.frame h rfl
        (by show timers.time_wait = row.timers.time_wait; rw [timerEq]) rfl)
      nextRel nextReads nextRows nextNotBefore
      nextDue nextSlot update reportsForward adviceForward rfl rfl rfl rfl rfl rfl rfl rfl
      (fun inc matched => by
        dsimp only [nextRow]
        rw [timerEq]
        exact row_matches_planner_writeback mem matched row.owes .No _ _ wake rowClock (.inr rfl))
      newSlot
  exact ⟨call, rel', nextReads, rows', notBefore', due', atClock, timely⟩

#print axioms offer_denied_ack_records

end WalkFacts
end TcpLayerTopTimersProgress
