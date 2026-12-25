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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Owed
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Output.Plan
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerHostWalks (walk)
open TcpLayerTopTimersWake (Hot planOf MinIn earliest_loop_spec)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersPlan (pull_ne_taken pull_clock_le)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersTickSlot (ActiveAt SlotInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option warningAsError false -- WIP
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgress

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section WalkFacts

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem row_matches_clear_owes
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)}
    {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { row with owes := false } inc := by
  cases matched
  constructor <;> assumption

private theorem owed_replies_empty_without_ack_or_syn
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (connected : HasFourTuple row.state) (noAck : row.ack_owed = false)
    (sentSyn : row.send.next ≠ row.send.iss) : owedReplies inc.agreed inc.proto = [] := by
  cases replies : owedReplies inc.agreed inc.proto with
  | nil => rfl
  | cons reply _ =>
    have member : reply ∈ owedReplies inc.agreed inc.proto := by rw [replies]; simp
    rcases matched.owed_sync connected reply member with ⟨_, _, ack, _⟩ | ⟨_, ack, -⟩ | ⟨_, initial⟩
    · rw [noAck] at ack
      cases ack
    · rw [noAck] at ack
      cases ack
    · exact (sentSyn initial).elim

/-- The planner and the last incarnation agree that a row whose plan is
Nothing has no reply left to send. -/
theorem plan_nothing_no_reply
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (active : ActiveAt deviceMtu laws cs l i row inc)
    (nothing : planOf mem row = ok .Nothing) :
    owedReplies inc.agreed inc.proto = [] := by
  obtain ⟨notClosed, last, matchInc⟩ := active
  rcases Classical.em (row.state = .SynSent) with syn | notSynSent
  · have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent syn matchInc
    have member := List.mem_of_getLast? last
    obtain ⟨net, _, _, trace⟩ :=
      (reads.1 (slotRecordId i row) matchInc.in_names).2.2.2.2.2.2.2.2 inc member
    obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := trace.2.2.2.2.1
    cases replies : owedReplies inc.agreed inc.proto with
    | nil => rfl
    | cons reply rest =>
      have inReplies : reply ∈ owedReplies inc.agreed inc.proto := by rw [replies]; simp
      obtain ⟨reset, rfl⟩ := TcpLayerTopHandshakeSynSentOwed.owedReplies_rst_of_peerSyn_none
        net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto events noPeer reply inReplies
      exact (matchInc.no_owed_rst reset inReplies).elim
  rcases Classical.em (row.state = .Listen) with listen | notListen
  · rw [(matchInc.listen_sync listen).2.2.1]
    rfl
  have four : HasFourTuple row.state := by
    cases state : row.state <;>
      first | exact False.elim (notClosed state) | exact False.elim (notListen state) | trivial
  have noAck := plan_nothing_no_ack mem row nothing notClosed notListen notSynSent
  have sentSyn : row.send.next ≠ row.send.iss := by
    intro initial
    by_cases tw : row.state = .TimeWait
    · have bounds := h.slot_wf.connected
      obtain ⟨_, issUna, unaNext, _⟩ := bounds four
      rw [initial] at unaNext
      have unaIss : row.send.una = row.send.iss :=
        UScalar.eq_of_val_eq (Nat.le_antisymm unaNext issUna)
      rcases (h.syn_una_iss_sync four).2 unaIss with state | state | state | state <;>
        rw [tw] at state <;> cases state
    · change output.Conn.plan _ _ _ _ row = ok output.Planned.Nothing at nothing
      cases state : row.state
      all_goals
        first
        | exact notClosed state
        | exact notListen state
        | exact notSynSent state
        | exact tw state
        | exact plan_nothing_not_initial_syn mem row nothing (Or.inr state) initial
        | (cases (TcpEffect.plan_effect _ _ _ _ _ _).mp nothing with
           | ack s _ _ => rcases s with e | e | e <;> cases e.symm.trans state
           | syn s _ _ => cases s.symm.trans state
           | synReceived s _ => cases s.symm.trans state
           | opened _ run => rw [TcpEffect.plan_open_at_iss _ _ _ _ initial] at run; cases ok_inj run)
  exact owed_replies_empty_without_ack_or_syn mem matchInc four noAck sentSyn

#print axioms plan_nothing_no_reply

/-- A real Held result leaves no immediate protocol reply on the selected row. -/
theorem plan_held_no_reply
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (held : planOf mem row = ok output.Planned.Held) :
    row.ack_owed = false ∧ owedReplies inc.agreed inc.proto = [] := by
  have neverHeld (result : Option output.Plan)
      (run : output.segment_or_nothing result = ok output.Planned.Held) : False := by
    cases result <;> rw [TcpEffect.segment_or_nothing_eq] at run <;> cases ok_inj run
  have planning := held
  change output.Conn.plan _ _ _ _ row = ok output.Planned.Held at planning
  have run := (TcpEffect.plan_effect _ _ _ _ _ _).mp planning
  have notAck : ¬ TcpEffect.AckOnly row.incarnation.state := by
    intro state
    cases run with
    | ack _ _ seg => exact neverHeld _ seg
    | syn s _ _ => rcases state with e | e | e <;> rw [s] at e <;> cases e
    | synReceived s _ => rcases state with e | e | e <;> rw [s] at e <;> cases e
    | opened s _ => rcases state with e | e | e <;> rcases s with f | f | f | f | f | f <;> rw [f] at e <;> cases e
  have notClosed : row.state ≠ .Closed := fun state => notAck (Or.inl state)
  have notListen : row.state ≠ .Listen := fun state => notAck (Or.inr (Or.inl state))
  have notSyn : row.state ≠ .SynSent := by
    intro state
    cases run with
    | syn _ _ seg => exact neverHeld _ seg
    | ack s _ _ => rcases s with e | e | e <;> cases e.symm.trans state
    | synReceived s _ => cases s.symm.trans state
    | opened s _ => rcases s with e | e | e | e | e | e <;> cases e.symm.trans state
  have connected : HasFourTuple row.state := by
    cases state : row.state <;> first | exact (notClosed state).elim | exact (notListen state).elim | trivial
  have sentSyn : row.send.next ≠ row.send.iss := by
    intro initial
    cases run with
    | ack _ _ seg => exact neverHeld _ seg
    | syn _ _ seg => exact neverHeld _ seg
    | synReceived _ run =>
      rw [TcpEffect.plan_syn_received_at_iss _ _ _ _ initial] at run
      cases ok_inj run
    | opened _ run =>
      rw [TcpEffect.plan_open_at_iss _ _ _ _ initial] at run
      cases ok_inj run
  have noAck := TcpLayerTopTimersPlan.held_plan_ack_not_owed mem row held notClosed notListen notSyn
  exact ⟨noAck, owed_replies_empty_without_ack_or_syn mem matched connected noAck sentSyn⟩

#print axioms plan_held_no_reply

/-- A queued FIN with everything before it acknowledged, in a synchronized
state: the row is not in fast recovery. -/
theorem queued_fin_alone_not_fast
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} {reports advice : Bool}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (invariant : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row)
    (active : TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i row inc)
    (queued : row.send.fin = conn.Fin.Queued) (noOutstanding : row.send.una = row.send.max)
    (listening : row.state ≠ .Listen) (synSent : row.state ≠ .SynSent) (synReceived : row.state ≠ .SynReceived) :
    row.congestion.recovery ≠ congestion.Recovery.Fast := by
  intro cap
  obtain ⟨notClosed, last, matched⟩ := active
  have four : HasFourTuple row.state := by
    cases state : row.state <;> first | exact False.elim (notClosed state) | exact False.elim (listening state) | trivial
  have bounds := invariant.slot_wf.connected
  obtain ⟨_, issLe, unaNext, nextMax, _, _, _, maxWindow, _⟩ := bounds four
  have finSeq : ourFinSeq inc.proto = none := (matched.fin_sent_iff four).2 (Or.inr queued)
  by_cases timeWaitState : row.state = .TimeWait
  · have acked := (matched.state_sync four).2.2.2
    simp only [timeWaitState] at acked
    simp only [ourFinAcked, finSeq] at acked
    cases acked
  have rowPhaseSync : rowPhase row = .synchronized := by
    cases state : row.state <;> first
      | exact False.elim (notClosed state)
      | exact False.elim (listening state)
      | exact False.elim (synSent state)
      | exact False.elim (synReceived state)
      | simp only [rowPhase, state]
  have establishedHere : established inc.agreed inc.proto = true := by
    have phaseSync := matched.phase_eq.trans rowPhaseSync
    by_contra notEstablished
    have noEst := Bool.eq_false_iff.mpr notEstablished
    simp only [phase, noEst, finSeq, Option.isSome_none, Bool.and_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte] at phaseSync
    split at phaseSync
    · cases phaseSync
    · split at phaseSync <;> cases phaseSync
  have member : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? last
  obtain ⟨net, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc member
  have clean := TcpLayerTopTimersTickEcnShape.cong_clean_of_row matched issLe noOutstanding maxWindow trace four establishedHere
  obtain ⟨_, _, _, _, _, fastRel, _⟩ := matched.cong_sync four establishedHere
  rcases fastRel.mp cap with recovery | episode
  · rw [clean.2.1] at recovery
    cases recovery
  · rw [clean.2.2] at episode
    cases episode

#print axioms queued_fin_alone_not_fast

/-- Actual row invariants exclude a Nothing plan while a queued FIN waits with
everything before it acknowledged: the plan sends the FIN or holds it. -/
theorem plan_nothing_excludes_queued_fin
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} {reports advice : Bool}
    (invariant : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row)
    (active : TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i row inc)
    (queued : row.send.fin = conn.Fin.Queued)
    (noOutstanding : row.send.una = row.send.max)
    (nothing : planOf mem row = ok output.Planned.Nothing) : False := by
  obtain ⟨notClosed, last, matched⟩ := active
  by_cases listening : row.state = .Listen
  · have finNone := (invariant.pre_sync_clean.2.1 listening).1
    rw [queued] at finNone
    cases finNone
  have four : HasFourTuple row.state := by
    cases state : row.state <;> first | exact False.elim (notClosed state) | exact False.elim (listening state) | trivial
  have bounds := invariant.slot_wf.connected
  obtain ⟨_, issLe, unaNext, nextMax, _⟩ := bounds four
  have nextIss (same : row.send.una = row.send.iss) : row.send.next = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have huna := congrArg UScalar.val noOutstanding
    have hiss := congrArg UScalar.val same
    omega
  by_cases synSent : row.state = .SynSent
  · exact plan_nothing_not_initial_syn mem row nothing (Or.inl synSent)
      (nextIss ((invariant.syn_una_iss_sync four).1 (Or.inl synSent)))
  by_cases synReceived : row.state = .SynReceived
  · exact plan_nothing_not_initial_syn mem row nothing (Or.inr synReceived)
      (nextIss ((invariant.syn_una_iss_sync four).1 (Or.inr synReceived)))
  by_cases timeWaitState : row.state = .TimeWait
  · have acked := (matched.state_sync four).2.2.2
    have finSeq : ourFinSeq inc.proto = none := (matched.fin_sent_iff four).2 (Or.inr queued)
    simp only [timeWaitState] at acked
    simp only [ourFinAcked, finSeq] at acked
    cases acked
  obtain ⟨unsent, read, _⟩ := TcpLayerTopTimersPlan.unsent_total
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  refine TcpLayerTopTimersPlan.plan_ne_nothing_of_waits _ _ _ _ row unsent ?_ read
    (TcpEffect.waitsWith_of_queued queued) nothing
  cases state : row.incarnation.state <;> first
    | exact (notClosed state).elim
    | exact (listening state).elim
    | exact (synSent state).elim
    | exact (synReceived state).elim
    | exact (timeWaitState state).elim
    | simp

#print axioms plan_nothing_excludes_queued_fin

theorem plan_nothing_no_buffered
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (invariant : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) (notTimeWait : row.state ≠ .TimeWait)
    (nothing : planOf mem row = ok .Nothing)
    (same : row.send.next = row.send.una) (buffered : 0 < row.send_buffer.len.val) : False := by
  by_cases syn : row.state = .SynSent ∨ row.state = .SynReceived
  · exact plan_nothing_not_initial_syn mem row nothing syn
      (same.trans ((invariant.syn_una_iss_sync four).1 syn))
  have openState : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck := by
    cases state : row.state
    all_goals
      first
      | exact False.elim (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four state)
      | exact False.elim (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four state)
      | exact False.elim (syn (Or.inl state))
      | exact False.elim (syn (Or.inr state))
      | exact False.elim (notTimeWait state)
      | simp [state]
  obtain ⟨unsent, read, value⟩ := TcpLayerTopTimersPlan.unsent_total
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  have positive : 0 < unsent.val := by simpa [value, same] using buffered
  exact TcpLayerTopTimersPlan.plan_ne_nothing_of_waits _ _ _ _ row unsent openState read
    (TcpEffect.waitsWith_of_pos positive) nothing

theorem row_matches_planner_writeback
    {lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst}
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {row : conn.Conn Bf Rn}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (owes : Bool) (clock persist wake : U64) (forward : row.now.val ≤ clock.val) :
    RowMatchesInc deviceMtu lwB lwE l nm
      { row with
        owes := owes, now := clock,
        incarnation.timers := { row.timers with persist := persist, wake := wake } } inc := by
  refine TcpLayerTopFrame.rowMatchesInc_row_step matched [] ?_ ?_
  · intro part _
    cases part <;> simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer, forward]
  · intro _ impossible
    simp at impossible

/-- A selected fallback acknowledgment keeps the slot ready while denial clears
only a reached persist deadline. No send event is credited here. -/
theorem slotInv_denied_ack_selected
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (ready : row.owes = true) (four : HasFourTuple row.state)
    (eff wake : U64) (clock : clk.val ≤ eff.val)
    (whenReached : row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val →
      wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min seq.FAR.val row.timers.idle.val))))
    (whenNotReached : ¬ (row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val) →
      wake = row.timers.wake) :
    let reached : Prop := row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val
    let after : conn.Conn Bf Rn := { row with
      now := if eff > row.now then eff else row.now
      incarnation.timers := { row.timers with
        persist := if reached then seq.FAR else row.timers.persist
        wake := wake } }
    SlotInv laws config key cookieKey deviceMtu cs l eff ro ao i after := by
  have nowLe : row.now.val ≤ eff.val := h.row_now_le.trans clock
  have clockEq : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      have : ¬ row.now.val < eff.val := by assumption
      omega
  dsimp only
  rw [clockEq]
  let after : conn.Conn Bf Rn := { row with
    now := eff
    incarnation.timers := { row.timers with
      persist := if row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val
        then seq.FAR else row.timers.persist
      wake := wake } }
  have frame : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i after) after inc := by
    intro inc matched
    exact row_matches_planner_writeback mem matched row.owes eff _ wake nowLe
  have hback : ∀ inc, ActiveAt deviceMtu laws cs l i after inc → ActiveAt deviceMtu laws cs l i row inc :=
    fun inc active => TcpLayerTopTimersTickCalmIdle.activeAt_back' h active rfl rfl
  have rd : RowReadyOrDeferred after := Or.inl ready
  have persistKept : after.timers.persist ≠ seq.FAR →
      after.timers.persist = row.timers.persist := by
    intro finite
    dsimp only [after] at finite ⊢
    by_cases hit : row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val
    · simp only [ite_eq_left hit] at finite
      exact (finite rfl).elim
    · simp only [ite_eq_right hit]
  have settled : after.timers.wake.val = min after.timers.retransmit.val
      (min after.timers.ack.val (min after.timers.time_wait.val
        (min after.timers.persist.val after.timers.idle.val))) := by
    dsimp only [after]
    by_cases hit : row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val
    · simpa [hit] using whenReached hit
    · simpa only [hit, ↓reduceIte, whenNotReached hit] using h.timers_wake_eq
  refine
    { row_now_le := Nat.le_refl _
      row_ecn_hold_clock := h.row_ecn_hold_clock.of_frame rfl id rfl clock (now := nowLe)
      row_fresh_isn := h.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl clock
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      closed_fin_none := h.closed_fin_none
      iss_lt := h.iss_lt
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      next_rtt_default := h.next_rtt_default
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ?_
      reopen_saved_sync := ?_
      rto_floor := ?_
      persist_floor := ?_
      persist_at_una := ?_
      time_wait_exact := fun inc active => h.time_wait_exact inc (hback inc active)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ⟨h.idle_deadlines_exact.1, h.idle_deadlines_exact.2.1,
        h.idle_deadlines_exact.2.2.1, h.idle_deadlines_exact.2.2.2.1,
        KaOwedDue.frame h.idle_deadlines_exact.2.2.2.2 rfl rfl rfl rfl rfl rfl rfl nowLe⟩
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := settled
      owed_conn_replies := fun _ _ _ => Or.inl rd
      active_open_syn_due := fun _ _ _ _ => Or.inl rd
      ack_deadline_armed := ?_
      unacked_rto_armed := fun inc t active outstanding =>
        ⟨(h.unacked_rto_armed inc t (hback inc active) outstanding).1, Or.inl rd⟩
      unacked_retransmit_armed := fun inc active hlt =>
        (h.unacked_retransmit_armed inc (hback inc active) hlt).imp id
          (fun armed => armed.imp (fun progress => progress.of_frame le_rfl id clock) id)
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl rd, fun _ => Or.inl rd⟩
      window_waits := sorry
      fin_queued_progress := fun _ _ _ => Or.inl rd
      fin_queued_ready := fun _ _ _ _ _ _ => .inl rd
      text_kept := fun _ _ => .of_ready rd
      resend_kept := fun _ _ => .of_ready rd
      unsent_progress := fun _ _ _ _ _ _ => Or.inl rd
      pending_reset_tracked := fun _ => ready
      pending_report_pullable := fun inc active => h.pending_report_pullable inc (hback inc active) }
  · have bounds := h.slot_wf.connected
    refine { h.slot_wf with
        closed := fun closed => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four closed).elim
        listener := fun listen => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four listen).elim
        connected := ?_ }
    intro ft
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
      inc, last, matched, generation⟩ := bounds ft
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21.trans nowLe, a22.trans nowLe, a23.trans nowLe, a24.trans nowLe,
      a25, a26, a27, a28, ?_, inc, last, frame inc matched, generation⟩
    exact a29.imp_right fun old => old.trans nowLe
  · intro inc active reopened
    exact h.reopen_saved_sync inc (hback inc active) reopened
  · intro inc active finite
    obtain ⟨at_, before, floor⟩ := h.rto_floor inc (hback inc active) finite
    exact ⟨at_, before.trans nowLe, floor⟩
  · intro inc active finite
    have kept := persistKept finite
    obtain ⟨at_, before, floor⟩ := h.persist_floor inc (hback inc active)
      (by rw [← kept]; exact finite)
    exact ⟨at_, before.trans nowLe, by rw [kept]; exact floor⟩
  · intro inc active finite
    have kept := persistKept finite
    have old := (h.persist_at_una inc (hback inc active)).clock_mono clock
    exact old (by rw [← kept]; exact finite) |>.imp_right fun ⟨stamps, bound⟩ =>
      ⟨stamps, by rw [kept]; exact bound⟩
  · intro finite
    obtain ⟨eligible, at_, before, bound⟩ := h.idle_positive_and_eligible finite
    exact ⟨eligible, at_, before.trans nowLe, bound⟩
  · intro inc idx rx active received needed unanswered
    obtain ⟨closed, listen, syn, armed⟩ :=
      h.ack_deadline_armed inc idx rx (hback inc active) received needed unanswered
    refine ⟨closed, listen, syn, ?_⟩
    rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
    · exact Or.inl ⟨ack, ready⟩
    · exact Or.inl ⟨ack, ready⟩
    · exact Or.inr (Or.inr timer)

#print axioms slotInv_denied_ack_selected

/-- A held row with a queued FIN, nothing before it and no ECN hold: the peer's
window takes nothing at SND.UNA. The FIN waits there for the persist timer. -/
theorem held_fin_queued_ready
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
    {clock : U64} {reports advice : Bool}
    (invariant : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row)
    (held : planOf mem row = ok output.Planned.Held)
    {inc : Inc Msg} (active : ActiveAt deviceMtu laws cs l i row inc)
    (queued : row.send.fin = conn.Fin.Queued) (same : row.send.una = row.send.max)
    (empty : row.send_buffer.len = 0#usize) (notHeld : row.ecn.timer_hold = false) :
    WindowShut row.send := by
  have opened : row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧ row.state ≠ .SynReceived ∧
      HasFourTuple row.state := by
    have planning := held
    change output.Conn.plan _ _ _ _ row = ok output.Planned.Held at planning
    cases (TcpEffect.plan_effect _ _ _ _ _ _).mp planning with
    | ack _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
    | syn _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
    | synReceived _ run =>
      cases (TcpEffect.plan_syn_received_effect _ _ _ _ _ _).mp run with
      | syn _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
      | ack _ _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
    | opened state _ =>
      rcases state with e | e | e | e | e | e <;> change row.state = _ at e <;> rw [e] <;>
        exact ⟨nofun, nofun, nofun, trivial⟩
  obtain ⟨notListen, notSyn, notSynReceived, four⟩ := opened
  have bounds := invariant.slot_wf.connected
  obtain ⟨_, issLe, unaNext, nextMax, _⟩ := bounds four
  have nextUna : row.send.next = row.send.una := by
    have : row.send.una.val = row.send.max.val := congrArg UScalar.val same
    exact UScalar.eq_of_val_eq (by omega)
  rcases TcpLayerTopTimersPlan.plan_held_waits mem laws config key rows slot held with text | ⟨_, why⟩
  · rw [empty] at text
    exact (Nat.lt_irrefl 0 text).elim
  rcases why with hold | fast | waits
  · exact absurd (notHeld.symm.trans hold) (by decide)
  · exact absurd fast (queued_fin_alone_not_fast mem reads invariant active queued same notListen notSyn notSynReceived)
  · by_contra opened
    have position : (core.num.U64.saturating_add row.incarnation.send.next 0#u64).val =
        row.send.una.val := by
      rw [Library.u64_saturating_add_val]
      have small := row.incarnation.send.next.hBounds
      have : row.incarnation.send.next.val = row.incarnation.send.una.val := congrArg UScalar.val nextUna
      scalar_tac
    obtain ⟨wide, before⟩ := not_or.mp opened
    have due : TcpEffect.finDue row
        (core.num.U64.saturating_add row.incarnation.send.next 0#u64) = true := by
      simp only [TcpEffect.finDue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine .inl ⟨?_, .inl ?_⟩
      · show UScalar.val _ < UScalar.val _
        rw [position, Library.u64_saturating_add_val]
        have small := row.send.una.hBounds
        have room := (bounds four).max_lt_limit
        have limit := seq.LIMIT_val
        change row.send.una.val < min _ (row.send.una.val + row.send.taken.val)
        scalar_tac
      · show UScalar.val _ < UScalar.val _
        rw [position]
        exact Nat.lt_of_not_le before
    have fin : row.incarnation.send.fin = .Queued := queued
    simp only [TcpEffect.finGoesValue, fin, due, decide_true, Bool.and_self] at waits
    cases waits

#print axioms held_fin_queued_ready

end WalkFacts

section Clauses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Clauses 1–4 of `MeetsRfc.progress` -/

/-- Clause 1 of `progress_step`: `Takes.pull` never returns `.Taken`. -/
theorem progress_clause1 {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (_hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hpull : (tcpTakes mem).pull s now = ok (.Taken, s')) :
    rank s' < rank s :=
  False.elim (pull_ne_taken mem hpull)

/-- Clause 2 of `progress_step`: `Takes.pull` returning `.Nothing` never increases `rank`. -/
theorem progress_clause2 {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (_hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hpull : (tcpTakes mem).pull s now = ok (.Nothing, s')) :
    rank s' ≤ rank s := by
  have hle := pull_clock_le mem hpull
  unfold rank; omega

#print axioms progress_clause1
#print axioms progress_clause2
end Clauses
end TcpLayerTopTimersProgress
