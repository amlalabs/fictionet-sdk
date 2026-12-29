import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Effect.Alive.IdleDue
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Output.Tick
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Step.Close.Arrive.Open.FinRfc.StalledSinceSnocReaction
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickCloseRow`): row facts for the closing ticks

Facts about the row a closing branch of `Conn::tick` leaves, shared by the TIME-WAIT,
user-timeout and R2 closes:

* `tick_premises`: the premises of `TcpLayerTopTimersTickRto.output_tick_spec`, read
  off the slot facts of a row with a four-tuple;
* `bumped_le`: the row clock `Conn::tick` moves to is at most the host clock;
* `coldTx_close_row`, `coldRx_close_row`: the cold conditions of the closed row are
  covered by those of the row before (so the cold mask, with only the deferral bit
  cleared, stays sound);
* `ringWf_cleared`, `runsInv_cleared`: the cleared buffers and run tables are
  well formed.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCloseRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The premises of `output_tick_spec` for a row with a four-tuple, read off its slot
facts. -/
theorem tick_premises {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hft : HasFourTuple row.state) :
    (HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) ∧
    row.send.una.val ≤ row.send.max.val ∧
    row.send.max.val - row.send.una.val ≤ 1073741826 ∧
    row.congestion.mss.val ≤ 65535 ∧
    row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                       minimum := 1000#u64, maximum := some 60000#u64 } ∧
    (RttProofs.config row.rtt_config).Valid ∧
    (RttProofs.tcp row.rtt).Bounded ∧
    1000 ≤ row.rtt.rto.val ∧ row.rtt.rto.val ≤ 60000 ∧
    (row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row)) := by
  have hfr := h.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4, -⟩ := h.idle_deadlines_exact
  exact ⟨fun _ => a2, by omega, (span_of_room a6), a26.1, h.rtt_min_floor.2, a17, a18, a19, a20,
    e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩

end

/-- The shared closing timer can expire at the last clock only when
its programmed deadline lands there exactly. -/
theorem closing_deadline_reached {deadline : Nat} {stored now : U64} {atFar : Bool}
    (exactTime : stored.val = min deadline seq.FAR.val)
    (exactEnd : atFar = decide (deadline = seq.FAR.val))
    (due : (stored.val ≤ now.val ∧ stored.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ atFar = true)) : deadline ≤ now.val := by
  rcases due with ⟨reached, finite⟩ | ⟨lastClock, armed⟩
  · omega
  · rw [exactEnd] at armed
    rw [lastClock]
    exact le_of_eq (of_decide_eq_true armed)

private theorem ended_take_of_live {M : Type} (tr : List (Entry M)) (m : Nat)
    (live : ended (proj tr) = false) : ended (proj (tr.take m)) = false := by
  have logEq : proj (tr.take m) ++ proj (tr.drop m) = proj tr := by
    unfold proj
    rw [← List.filterMap_append, List.take_append_drop]
  exact TcpLayerTopTimersTickReads.ended_of_ended_append_false (logEq ▸ live)

/-- Read the entry that began the current uninterrupted FIN-WAIT-2 interval. -/
theorem finWait2_current_entry {M : Type} (a : Agreed) (tr : List (Entry M))
    (current : finWait2 a (proj tr) = true) (live : ended (proj tr) = false) :
    ∃ n entry, tr[n]? = some entry ∧
      finWait2 a (proj (tr.take n)) = false ∧
      ∀ m, n < m → m ≤ tr.length →
        finWait2 a (proj (tr.take m)) = true ∧ ended (proj (tr.take m)) = false := by
  let before i := finWait2 a (proj (tr.take i)) = false
  let n := Nat.findGreatest before tr.length
  obtain ⟨bounded, atStart, after⟩ := Nat.findGreatest_eq_iff.mp (show Nat.findGreatest before tr.length = n from rfl)
  have found : before n := by
    by_cases zero : n = 0
    · simp only [before, zero, List.take_zero]; rfl
    · exact atStart zero
  have inside : n < tr.length := by
    by_contra outside
    have endEq : n = tr.length := by omega
    have atEnd : finWait2 a (proj (tr.take n)) = false := found
    rw [endEq, List.take_length, current] at atEnd
    cases atEnd
  refine ⟨n, tr[n], List.getElem?_eq_getElem inside, found, fun m entered prefixBound => ?_⟩
  exact ⟨Bool.eq_true_of_ne_false (after entered prefixBound), ended_take_of_live tr m live⟩

/-- The native arm uses the retained setting and the RTO from the arming reaction. -/
theorem OrphanDeadlineMatches.arm {B E : Type} (row : conn.Conn B E) (inc : Inc Msg)
    {j n releaseTime : Nat} {entry : Entry Msg}
    (released : row.orphaned = true)
    (hj : j < (entries inc.log).length)
    (release : (entries inc.log)[j]? = some (.user releaseTime .release))
    (hn : n < (entries inc.log).length) (enter : (entries inc.log)[n]? = some entry)
    (before : finWait2 inc.agreed (proj ((entries inc.log).take n)) = false)
    (stays : ∀ m, n < m → m ≤ (entries inc.log).length →
      finWait2 inc.agreed (proj ((entries inc.log).take m)) = true ∧
      ended (proj ((entries inc.log).take m)) = false)
    (clock : max releaseTime entry.time = row.now.val)
    (setting : (settingsNow tcpEndpointConfig ((entries inc.log).take j)).finTimeoutMs =
      row.settings.fin_timeout_ms.val)
    (rto : rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) (max j n) ≤
      ((TcpEffect.rtoMs row).val : Rat))
    (bounded : (TcpEffect.rtoMs row).val ≤ 60000) : OrphanDeadlineMatches (TcpEffect.armedFinWait2 row) inc := by
  let delay := TcpEffect.finWait2Delay row.settings.fin_timeout_ms (TcpEffect.rtoMs row)
  obtain ⟨settingBound, rtoBound⟩ := TcpEffect.finWait2Delay_bounds
    (timeout := row.settings.fin_timeout_ms) bounded
  have rtoCast : 7 * ((TcpEffect.rtoMs row).val : Rat) ≤ 2 * (delay.val : Rat) := by
    exact_mod_cast rtoBound
  refine ⟨j, n, releaseTime, entry, row.now.val + delay.val,
    ⟨hj, release, hn, enter, before, stays, ?_, ?_⟩,
    TcpEffect.armedFinWait2_deadline row released⟩
  · rw [clock, setting]
    exact Nat.add_le_add_left settingBound _
  · rw [clock, List.take_length]
    push_cast
    linarith only [rtoCast, rto]

/-- A release followed by FIN acknowledgment uses the RTO after the acknowledgment's reaction. -/
theorem OrphanDeadlineMatches.arm_at_received {B E : Type}
    (row : conn.Conn B E) (inc : Inc Msg)
    {tr rs : List (Entry Msg)} {x : Rx} {more : RecvMore} {j releaseTime : Nat}
    (logEq : entries inc.log = tr ++ .received x more :: rs)
    (reactions : ∀ e ∈ rs, e.isReaction = true)
    (before : finWait2 inc.agreed (proj tr) = false)
    (waiting : finWait2 inc.agreed inc.proto = true) (live : ended inc.proto = false)
    (released : row.orphaned = true) (earlier : j < tr.length)
    (release : tr[j]? = some (.user releaseTime .release))
    (releaseClock : releaseTime ≤ x.t) (clock : x.t = row.now.val)
    (setting : (settingsNow tcpEndpointConfig (tr.take j)).finTimeoutMs =
      row.settings.fin_timeout_ms.val)
    (rto : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
      ((TcpEffect.rtoMs row).val : Rat))
    (bounded : (TcpEffect.rtoMs row).val ≤ 60000) :
    OrphanDeadlineMatches (TcpEffect.armedFinWait2 row) inc := by
  have inside : tr.length < (entries inc.log).length := by simp [logEq]
  have armClock : max releaseTime (Entry.received (Message := Msg) x more).time = row.now.val :=
    (max_eq_right releaseClock).trans clock
  refine OrphanDeadlineMatches.arm row inc (j := j) (n := tr.length) released
    (earlier.trans inside) ?_ inside ?_ ?_ ?_ armClock ?_ ?_ bounded
  · rwa [logEq, List.getElem?_append_left earlier]
  · rw [logEq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rwa [logEq, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  · intro m entered _
    constructor
    · rw [logEq, TcpLayerTopCloseArriveOpenFinRfc.finWait2_take_reactions _ _ _ _ reactions entered]
      rw [← logEq]
      exact waiting
    · exact ended_take_of_live (entries inc.log) m live
  · rwa [logEq, List.take_append_of_le_length (Nat.le_of_lt earlier)]
  · rw [max_eq_right (Nat.le_of_lt earlier), rtoAtReaction, logEq,
      TcpLayerTopDataProcBurst.reactionEnd_append_head_all_react reactions]
    rw [List.take_of_length_le (by simp; omega)]
    exact logEq ▸ rto

/-- The live row carries the FIN ACK deadline through the idle timer update. -/
theorem OrphanDeadlineMatches.after_fin_ack
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat}
    {input acked final : conn.Conn Bf Rn} {inc : Inc Msg} {step : arrive.Step}
    {tr rs : List (Entry Msg)} {x : Rx} {more : RecvMore}
    (run : arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst input = ok (step, acked))
    (finalState : final.state = .FinWait2)
    (rttTail : final.rtt = acked.rtt)
    (timer : final.timers.time_wait =
      (TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 input)).timers.time_wait)
    (marker : final.tw_at_far = (TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 input)).tw_at_far)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm final inc)
    (logEq : entries inc.log = tr ++ .received x more :: rs)
    (reactions : ∀ e ∈ rs, e.isReaction = true)
    (before : finWait2 inc.agreed (proj tr) = false)
    (released : input.orphaned = true) (recorded : OrphanReleaseRecorded input tr)
    (times : EntryTimesOk (entries inc.log)) (clock : x.t = input.now.val)
    (bounded : final.rtt.rto.val ≤ 60000) :
    OrphanDeadlineMatches final inc := by
  obtain ⟨j, releaseTime, release, setting⟩ := recorded
  have earlier := (List.getElem?_eq_some_iff.1 release).1
  have releaseClock : releaseTime ≤ x.t := by
    exact times j tr.length earlier (.user releaseTime .release) (.received x more)
      (by rwa [logEq, List.getElem?_append_left earlier])
      (by rw [logEq, List.getElem?_append_right (Nat.le_refl _)]; simp)
  let entered := TcpEffect.afterAckFinWait2 input
  have live : HasFourTuple final.state := by rw [finalState]; trivial
  have waiting := (TcpLayerTopDataGeneralGoTakesText.finWait2_record matched finalState).1
  have rtt : final.rtt.rto.val = input.rtt.rto.val :=
    congrArg (fun r => r.rto.val) (rttTail.trans
      (TcpLayerTopCloseArriveAckSyncSpec.after_ack_rtt _ _ _ _ input run))
  have rto : (TcpEffect.rtoMs entered).val = final.rtt.rto.val :=
    (TcpEffect.rtoMs_val_of_bounded entered (rtt ▸ bounded)).trans rtt.symm
  have bound : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
      ((TcpEffect.rtoMs entered).val : Rat) := by
    rw [rto]
    exact (matched.rto_sync live).1
  obtain ⟨releaseIndex, entryIndex, releaseAt, entry, deadline, history, exactTime, exactMarker⟩ :=
    OrphanDeadlineMatches.arm_at_received entered inc logEq reactions before waiting matched.not_ended
      released earlier release releaseClock clock setting bound (rto.symm ▸ bounded)
  exact ⟨releaseIndex, entryIndex, releaseAt, entry, deadline, history,
    (congrArg UScalar.val timer).trans exactTime, marker.trans exactMarker⟩

/-- A later input that stays in FIN-WAIT-2 preserves the already armed deadline. -/
theorem OrphanDeadlineMatches.append_input {B E : Type}
    {row next : conn.Conn B E} {inc extended : Inc Msg} {e : Entry Msg} {rest : List (Entry Msg)}
    (matched : OrphanDeadlineMatches row inc)
    (logEq : entries extended.log = entries inc.log ++ e :: rest)
    (agreed : extended.agreed = inc.agreed) (input : e.isReaction = false)
    (waiting : ∀ m, (entries inc.log).length < m → m ≤ (entries extended.log).length →
      finWait2 extended.agreed (proj ((entries extended.log).take m)) = true ∧
      ended (proj ((entries extended.log).take m)) = false)
    (timer : next.timers.time_wait = row.timers.time_wait) (marker : next.tw_at_far = row.tw_at_far) :
    OrphanDeadlineMatches next extended := by
  obtain ⟨j, n, releaseAt, entry, deadline, history, oldTimer, oldMarker⟩ := matched
  have inHistory : max j n < (entries inc.log).length := max_lt history.1 history.2.2.1
  refine ⟨j, n, releaseAt, entry, deadline, ?_,
    (congrArg UScalar.val timer).trans oldTimer, marker.trans oldMarker⟩
  rw [logEq, agreed] at waiting ⊢
  exact history.extend waiting (le_of_eq
    (TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ _ input inHistory))

/-- A live final record rules out a terminal close at every prefix of the appended input. -/
theorem OrphanDeadlineMatches.append_input_live {B E : Type}
    {row next : conn.Conn B E} {inc extended : Inc Msg} {event : Entry Msg}
    {rest : List (Entry Msg)}
    (matched : OrphanDeadlineMatches row inc)
    (logEq : entries extended.log = entries inc.log ++ event :: rest)
    (agreed : extended.agreed = inc.agreed) (input : event.isReaction = false)
    (waiting : ∀ m, (entries inc.log).length < m → m ≤ (entries extended.log).length →
      finWait2 extended.agreed (proj ((entries extended.log).take m)) = true)
    (live : ended extended.proto = false)
    (timer : next.timers.time_wait = row.timers.time_wait) (marker : next.tw_at_far = row.tw_at_far) :
    OrphanDeadlineMatches next extended :=
  OrphanDeadlineMatches.append_input matched logEq agreed input (fun m later bound =>
    ⟨waiting m later bound, ended_take_of_live _ _ live⟩) timer marker

theorem OrphanDeadlineMatches.append_reaction {B E : Type}
    {row next : conn.Conn B E} {inc extended : Inc Msg}
    {event : Entry Msg} {rest : List (Entry Msg)}
    (matched : OrphanDeadlineMatches row inc)
    (logEq : entries extended.log = entries inc.log ++ event :: rest)
    (agreed : extended.agreed = inc.agreed) (input : event.isReaction = false)
    (reactions : ∀ e ∈ rest, e.isReaction = true)
    (waiting : finWait2 extended.agreed extended.proto = true) (live : ended extended.proto = false)
    (timer : next.timers.time_wait = row.timers.time_wait) (marker : next.tw_at_far = row.tw_at_far) :
    OrphanDeadlineMatches next extended := by
  refine OrphanDeadlineMatches.append_input_live matched logEq agreed input ?_ live timer marker
  intro m later _
  rw [logEq, TcpLayerTopCloseArriveOpenFinRfc.finWait2_take_reactions _ _ _ _ reactions later]
  rw [← logEq]
  exact waiting

theorem OrphanDeadlineMatches.append_quiet {B E : Type}
    {row next : conn.Conn B E} {inc extended : Inc Msg}
    {event : Entry Msg} {rest : List (Entry Msg)}
    (matched : OrphanDeadlineMatches row inc)
    (logEq : entries extended.log = entries inc.log ++ event :: rest)
    (agreed : extended.agreed = inc.agreed) (input : event.isReaction = false)
    (quiet : proj (event :: rest) = [])
    (timer : next.timers.time_wait = row.timers.time_wait) (marker : next.tw_at_far = row.tw_at_far) :
    OrphanDeadlineMatches next extended := by
  refine OrphanDeadlineMatches.append_input matched logEq agreed input ?_ timer marker
  intro m later _
  rw [logEq, agreed, List.take_append, List.take_of_length_le (Nat.le_of_lt later),
    TcpLayerTopHandshakeListenSynTrace.proj_append_entry,
    TcpLayerTopHandshakeListenSynTrace.proj_take_nil quiet, List.append_nil]
  obtain ⟨_, _, _, _, _, history, _, _⟩ := matched
  simpa only [List.take_length] using history.2.2.2.2.2.1 _ history.2.2.1 (Nat.le_refl _)

/-- A quiet entry preserves the interval when the row keeps its closing timer. -/
theorem orphanDeadlineStep_quiet {B E : Type}
    {row next : conn.Conn B E} {inc extended : Inc Msg} {event : Entry Msg}
    (logEq : entries extended.log = entries inc.log ++ [event])
    (agreed : extended.agreed = inc.agreed)
    (input : event.isReaction = false) (quiet : event.event? = none)
    (state : next.state = row.state) (owner : next.orphaned = row.orphaned)
    (timer : next.timers.time_wait = row.timers.time_wait) (marker : next.tw_at_far = row.tw_at_far) :
    OrphanDeadlineStep row next inc extended :=
  fun old released waiting => OrphanDeadlineMatches.append_quiet (old (owner ▸ released) (state ▸ waiting))
    logEq agreed input (by simp [proj, quiet]) timer marker

/-- A single entry preserves the interval when both its native row and its record stay live. -/
theorem orphanDeadlineStep_snoc_match {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {row next : conn.Conn Bf Rn}
    {inc extended : Inc Msg} {event : Entry Msg}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm next extended)
    (logEq : entries extended.log = entries inc.log ++ [event])
    (agreed : extended.agreed = inc.agreed) (input : event.isReaction = false)
    (state : next.state = .FinWait2 → row.state = .FinWait2) (owner : next.orphaned = row.orphaned)
    (timer : next.timers.time_wait = row.timers.time_wait) (marker : next.tw_at_far = row.tw_at_far) :
    OrphanDeadlineStep row next inc extended := by
  intro prior released waiting
  exact OrphanDeadlineMatches.append_reaction (rest := []) (prior (owner ▸ released) (state waiting))
    logEq agreed input (by simp)
    (TcpLayerTopDataGeneralGoTakesText.finWait2_record matched waiting).1 matched.not_ended timer marker

theorem OrphanDeadlineMatches.append_user {B E : Type}
    {row next : conn.Conn B E} {inc extended : Inc Msg} {t : Nat} {call : UserCall}
    (matched : OrphanDeadlineMatches row inc)
    (logEq : entries extended.log = entries inc.log ++ [.user t call])
    (agreed : extended.agreed = inc.agreed) (ordinary : call ≠ .close)
    (timer : next.timers.time_wait = row.timers.time_wait) (marker : next.tw_at_far = row.tw_at_far) :
    OrphanDeadlineMatches next extended :=
  OrphanDeadlineMatches.append_quiet matched logEq agreed rfl
    (TcpLayerTopHandshakeUserTrace.proj_snoc_user [] _ _ ordinary) timer marker

theorem OrphanDeadlineMatches.expiry {B E : Type} {row : conn.Conn B E} {inc : Inc Msg} {now : U64}
    (matched : OrphanDeadlineMatches row inc) (due : TcpEffect.isFinWait2Due row now = true) :
    let tr := entries inc.log
    OrphanCloseAt tcpEndpointConfig inc.agreed (tr ++ orphanCloseEntries now.val) (tr.length + 1) now.val := by
  obtain ⟨_, _, _, _, _, armed, exactTime, exactEnd⟩ := matched
  exact OrphanCloseAt.of_deadline armed
    (closing_deadline_reached exactTime exactEnd (TcpEffect.isFinWait2Due_iff.mp due).2.2)

/-- The bumped row clock is at most the host clock. -/
theorem bumped_le {Bf Rn : Type} {row : conn.Conn Bf Rn} {now clk : U64} (hnow : clk = now)
    (hle : row.now.val ≤ clk.val) :
    (if row.now.val < now.val then now else row.now).val ≤ clk.val := by
  subst hnow; split <;> omega

/-- `coldTx` of a row closed by `close_row` (state CLOSED, the early and SACK runs possibly
cleared, all else as before) is covered by `coldTx` of the row. -/
theorem coldTx_close_row {Bf Rn : Type} {row row1 : conn.Conn Bf Rn}
    (h : coldTx row1 = true) (hst : row1.state = .Closed)
    (e1 : row1.tos = row.tos) (e2 : row1.hop_limit = row.hop_limit) (e3 : row1.ecn = row.ecn)
    (e4 : row1.agreed = row.agreed) (e5 : row1.send_cold = row.send_cold)
    (e6 : row1.congestion = row.congestion)
    (e7 : row1.early.len.val ≤ row.early.len.val) (e8 : row1.settings.algorithm = row.settings.algorithm)
    (e9 : row1.sacked.len.val ≤ row.sacked.len.val) :
    coldTx row = true := by
  unfold coldTx at h ⊢
  rw [e1, e2, e3, e4, e5, e6, e8, hst] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true, false_and, or_false,
    decide_eq_true_eq] at h ⊢
  have : 0 < row1.early.len.val → 0 < row.early.len.val := fun h0 => by omega
  have : 0 < row1.sacked.len.val → 0 < row.sacked.len.val := fun h0 => by omega
  tauto

/-- `coldRx` of a row closed by `close_row` (SACK runs possibly cleared, the reopen
state reset) is covered by `coldRx` of the row. -/
theorem coldRx_close_row {Bf Rn : Type} {row row1 : conn.Conn Bf Rn}
    (h : coldRx row1 = true)
    (e1 : row1.send_cold = row.send_cold) (e2 : row1.congestion = row.congestion)
    (e3 : row1.sacked.len.val ≤ row.sacked.len.val)
    (e4 : row1.reopen.from_tw = false)
    (e5 : row1.retrans.r1_advised = row.retrans.r1_advised) (e6 : row1.ecn = row.ecn)
    (e7 : row1.agreed = row.agreed) (e8 : row1.settings.algorithm = row.settings.algorithm)
    (e9 : row1.recv_cold = row.recv_cold) :
    coldRx row = true := by
  unfold coldRx at h ⊢
  rw [e1, e2, e4, e5, e6, e7, e8, e9] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false] at h ⊢
  have : 0 < row1.sacked.len.val → 0 < row.sacked.len.val := fun h0 => by omega
  tauto

/-- A ring emptied in place is well formed. -/
theorem ringWf_cleared {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {r : ring.Ring B} (hwf : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } :=
  (TcpLayerTopTimersTickRow.ring_clear_spec bR bM lw r hwf).2

/-- A run table emptied in place meets `RunsInv` for any bounds. -/
theorem runsInv_cleared {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize, dropped := 0#u64 } lo hi :=
  (TcpLayerTopTimersTickRow.runs_clear_spec eR eM lw r lo hi).2

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The shared close path preserves the backing storage, the octets received in
order and the closed slot invariants, whatever reason `ended` records. -/
theorem slotInv_after_discard {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {clk now : U64} {ro ao : Bool} {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {reports : conn.Reports} {ended : Option user.CallError}
    (reset : conn.Reset)
    (hold : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao at_ row)
    (live : HasFourTuple row.state)
    (rowEq : row1 = TcpLayerTopCloseSpec.closedRow (TcpEffect.discardedRow
      { row with
        incarnation.ended := ended, now := if row.now.val < now.val then now else row.now,
        reports := reports, reset := reset }
      { row.send_buffer with start := 0#usize, len := 0#usize }
      { row.early with len := 0#usize, dropped := 0#u64 }
      { row.sacked with len := 0#usize, dropped := 0#u64 }))
    (clock : row1.now.val ≤ clk.val) :
    SlotInv laws config key cookieKey deviceMtu cs' l' clk (row1.reports.pending || ro)
      (row1.retrans.negative_advice_owed || ao) at_ row1 := by
  unfold TcpLayerTopCloseSpec.closedRow TcpEffect.discardedRow at rowEq
  have mask := hold.cold_mask_sound
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed (row0 := row) (row1 := row1) hold live (by rw [rowEq]) clock
    (fun h => (Bool.or_eq_false_iff.1 h).1) (fun h => (Bool.or_eq_false_iff.1 h).1)
    (TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed (row0 := row) (row1 := row1) (by rw [rowEq])
      (fun h => mask.1 (coldTx_close_row (row := row) (row1 := row1) h (by rw [rowEq])
        (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq])
        (by rw [rowEq]) (by rw [rowEq]; exact Nat.zero_le _) (by rw [rowEq]) (by rw [rowEq]; exact Nat.zero_le _)))
      (fun h => mask.2 (coldRx_close_row (row := row) (row1 := row1) h
        (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]; exact Nat.zero_le _) (by rw [rowEq]; rfl)
        (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]))))
    (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq])
    (by rw [rowEq]; exact hold.slot_wf.recv_ring)
    (by rw [rowEq]; exact ringWf_cleared hold.slot_wf.send_ring)
    (by rw [rowEq]; exact runsInv_cleared _ _ _ _)
    (by rw [rowEq]; exact runsInv_cleared _ _ _ _)
    (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq])
    (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq])
    (by rw [rowEq]; cases reset <;> rfl)
    (by rw [rowEq])
    (by rw [rowEq]; exact (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw _).1)
    (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq])
    (by rw [rowEq]) (by rw [rowEq]) (hflight := by rw [rowEq])
    (hfin_none := by rw [rowEq]) (hiss_kept := by rw [rowEq])
    (hinitial := by rw [rowEq]; exact hold.slot_wf.initial_none)
    (hhandoff := by rw [rowEq]) (hempty := by rw [rowEq])

end

end TcpLayerTopTimersTickCloseRow
