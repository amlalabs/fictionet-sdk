import Batteries.Tactic.OpenPrivate
import RfcFormTcpUniqPaws
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.RecordsInvSynSentConnRst
import TcpLayer.Lemmas.Late.SynElapsed
import TcpLayer.Top.Wake.ByClock
import TcpLayer.Top.Wake.SynTimer
import TcpLayer.Top.Calls.WaitStarts
import TcpProtoSpec.ResetProgress

/-! # The wake of an outstanding SYN, in terms of its record

Before the public wake, the SYN's timer is still running, the log has a lower deferral,
or R2 has stopped its retransmission. The timer bound counts backoffs in the record.
The live row bounds each recorded expiry by its previous timer start or expiry. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole

set_option autoImplicit false

open private sent_syn_no_rst from RfcFormTcpUniqPaws

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {w : U64} {t : Nat}

private theorem synExpiryOfReading {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    (named : nm ∈ names (toHostLog (project l))) (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (young : (sndState inc.agreed inc.proto).synAcked = false)
    (silent : ∀ x m, .received x m ∉ entries inc.log) {x : Tx}
    (sent : x ∈ txs inc.proto) (syn : x.seg.isSyn = true)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) :
    TcpLayerLate.SynExpiryBound tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨own, readOwn, rows, -, -⟩ := inv.witness
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  obtain ⟨_, _, waits⟩ := TcpLayerLate.syn_waits trace.events_ok young sent syn
  have tcb := TcpLayerLate.holds_of_waits inv.toRel readOwn rows.rows reads named member live waits
  obtain ⟨i, row, localInc, active, rfl, four, localTcb, same, scale, _⟩ :=
    TcpLayerLate.row_same_events inv.toRel readOwn rows.rows reads named member live tcb first took
  obtain ⟨front₁, front₂, tail, log₁, log₂, frontLocal, frontOther, along⟩ :=
    TcpLayerLate.log_alike_of_row inv.toRel readOwn rows.rows reads named member live tcb
      active rfl localTcb same scale
  have noInput : rxs localInc.proto = [] := (congrArg rxs same).trans (TcpLayerSynExpiry.unheard trace.1 silent)
  have quietLocal : ∀ rx more, .received rx more ∉ entries localInc.log := by
    intro rx more came
    have inner : Event.received rx ∈ localInc.proto := List.mem_filterMap.mpr ⟨_, came, rfl⟩
    have seen : rx ∈ rxs localInc.proto := List.mem_filterMap.mpr ⟨_, inner, rfl⟩
    simp [noInput] at seen
  have sameNow := along tail.length
  rw [List.take_length, ← log₁, ← log₂] at sameNow
  have notAcked : (sndState localInc.agreed localInc.proto).synAcked = false :=
    sameNow.1.core.2.2.2.trans young
  have state : row.incarnation.state = .SynSent :=
    TcpLayerTopRowsInvPlus.synSent_of_peer_missing four active.2.2.2.phase_eq
    (TcpLayerSynExpiry.peerSyn_none_of_unheard noInput)
  obtain ⟨init, last⟩ := List.getLast?_eq_some_iff.mp active.2.2.1
  obtain ⟨fresh, notReopened⟩ :=
    TcpLayerTopRowsInvPlusArriveSynSent.start_not_reopened_not_resumed_of_synSent
      readOwn state last active.2.2.2
  have notAgain : localInc.start.isReopened = false := by
    cases start : localInc.start <;> simp [start, Start.isReopened, Start.isResumed] at fresh notReopened ⊢
  have opened := TcpLayerTopHandshakeSynSentFolded.activeOpen_of_openCall_not_listens
    (begun_of_match active.2.2.2 active.2.1 notAgain) ((active.2.2.2.live_sync four).2 state)
  have elapsed := ((rows.2.records i row active.1).expiry localInc active.2.2.1
    ⟨opened, quietLocal, notAcked⟩ active.2.1 (by rw [state]; exact conn.State.noConfusion)).1
  rw [log₁] at elapsed
  rw [log₂]
  exact TcpLayerLate.SynExpiryBound.of_shared_tail frontLocal frontOther
    (fun n => (along n).2.rto _) elapsed

/-- The record bounds the RTO of an outstanding SYN by the number of backoffs, or gives a reason it waits. -/
theorem syn_retry_before_wake (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w)
    (time : (tcpForm config key cookieKey deviceMtu).latest l ≤ t) (beforeWake : t < w.val)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (young : (sndState c.agreed (proj (entries log))).synAcked = false)
    (sent : ourSyns (proj (entries log)) ≠ []) {option : List Nat → Nat}
    (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest → syn.wsValues ≠ [] →
      c.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (c.agreed.sndShift = 0 ∧ (ourSyns (proj (entries log))).any (·.wsValues.isEmpty) = true)) :
    (∃ before x more after, entries log = before ++ .sent x more :: after ∧ x.seg.isSyn = true ∧
        (∀ z m, .sent z m ∈ after → z.seg.isSyn = false) ∧ (∀ at_, .timerExpired at_ ∉ after) ∧
        (t : Rat) < x.t + wholeRto tcpEndpointConfig.rto c.agreed (entries log) ∧
        ((rtoAfter tcpEndpointConfig.rto c.agreed (entries log)).backoffs ≤ (ourSyns (proj (entries log))).length - 1 →
          (t : Rat) < x.t + 1000 * 2 ^ ((ourSyns (proj (entries log))).length - 1)) ∧
        (∀ dial : Nat, (∀ e ∈ entries log, StartsWait e → dial ≤ e.time) →
          (∀ x m, .received x m ∉ entries log) →
          (t : Rat) < x.t + (x.t + 1000 - dial))) ∨
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).latest l) nm ∈ project l ∨
      ∃ y, (sndState c.agreed (proj (entries log))).iss = some y ∧
        earliestRtoPosition c.agreed (entries log) = some y ∧ StoppedByR2 c.agreed (entries log) y t := by
  rw [latest_eq_host_clock rel] at time ⊢
  rcases wake_by_syn rel run reads named now_ live young sent first took time with
    ⟨before, x, more, after, split, syn, last, quiet, bound⟩ | zero | put | stopped
  · obtain ⟨member, rfl⟩ := open_now reads named now_
    obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
    have samples : ∀ e ∈ entries c.log, e.isRtt = false :=
      fun _ => TcpLayerLate.no_rtt_before_syn_ack trace.2.2.2.2.2.2.2.2.1 young
    have past : (t : Rat) < w.val := by exact_mod_cast beforeWake
    have early := past.trans_le bound
    refine .inl ⟨before, x, more, after, split, syn, last, quiet, early, ?_, ?_⟩
    · intro counted
      exact TcpLayerLate.syn_retry_count_bound samples young early counted
    · intro dial begun silent
      have sentHere : x ∈ txs c.proto := by
        apply List.mem_filterMap.mpr
        refine ⟨.sent x, List.mem_filterMap.mpr ⟨.sent x more, ?_, rfl⟩, rfl⟩
        rw [split]
        exact List.mem_append_right _ List.mem_cons_self
      have bounds := synExpiryOfReading rel reads named member live young silent sentHere syn first took
      refine TcpLayerLate.syn_retry_elapsed_bound trace.2.2.2.2.2.2.2.2.1 young trace.2.1 split quiet early ?_ syn bounds
      intro e inside start
      apply begun e inside
      cases e with
      | sent z m =>
        have logged : Event.sent z ∈ c.proto := List.mem_filterMap.mpr ⟨.sent z m, inside, rfl⟩
        obtain ⟨_, event⟩ := ResetProgress.withPrefixAux_mem [] _ _ logged
        exact sent_syn_no_rst (trace.events_ok _ event).sent_ok.2.1 start
      | lowerDeferred => trivial
      | _ => cases start
  · omega
  · obtain ⟨clock, i, row, slot, matchesName, openRow, deferred⟩ := put
    obtain ⟨-, _, inv, -⟩ := rel
    have logged := inv.toRel.host_queue.deferred_row_logged i row slot openRow deferred
    rw [← clock, matchesName] at logged
    exact .inr (.inl logged)
  · exact .inr (.inr stopped)

end TcpTop
