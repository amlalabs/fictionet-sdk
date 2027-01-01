import TcpLayer.Lemmas.Emit.Sent.StallNative
import TcpLayer.Lemmas.Row.Recovery.ProbeApart
import TcpLayer.Lemmas.Emit.Sent.TimerMoves
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.B.EmitQuiet
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.B.EmitStateOfNoFin
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.Timed
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Touched.EmitTouchedStateSync

/-! # What starts the retransmission timer, across a row emit

A send that moves the timer sets it to `now` and the timeout, and its segment starts at SND.UNA. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTimerStart
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries)
open TcpLayerTopRowRecovery (RowRecovery TimerStart TimerFrom)
open TcpLayerTopTimersBurstSent (SentStopsTimer)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **`RowRecovery.timer_start` across the emit.** -/
theorem emit_timer_start (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    TimerStart row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have connected := (C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour
  have log : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ .sent tx more :: [] := by rw [appendOwn_entries]; rfl
  have una : row'.send.una = row.send.una := C.hcur.una
  have rtt : row'.rtt = row.rtt := C.hcore.rtt_eq
  have noSample : ∀ x ∈ [Entry.sent (Message := Msg) tx more].takeWhile Entry.isReaction, x.isRtt = false := by
    simp [List.takeWhile, Entry.isReaction]
  have noNew : NoneNew inc.agreed (entries inc.log) [.sent tx more] := .of_quiet (by simp)
  -- a deadline of `now` and the timeout is one the segment sets
  have sets (P : List (Entry Msg) → Entry Msg → Prop) (is_ : P (entries inc.log) (.sent tx more))
      (deadline : Nat) (bound : deadline ≤ s'.clock.val + row.rtt.rto.val) :
      TimerFrom (Inc.appendOwn inc [.entry (.sent tx more)]) P deadline :=
    TimerFrom.set (row := row') (now := s'.clock.val) log is_
      (by change _ ≤ tx.t; rw [C.htx]) (by simp [List.takeWhile]) (by simp) (.inr (by simp))
      (C.hrm'.rto_sync (C.hcore.hasFourTuple_iff.mpr C.hfour)).2.2 (by rw [rtt]; exact bound)
  -- a segment that takes sequence space from `at'` on takes `at'`
  have takes (occ : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
      occupies tx.seg (UInt32.ofNat s'.built.plan.seq.val) = true := by
    refine TcpLayerTopTimersRowEmitResidual.occupies_own_start (by rw [C.htx]; exact C.hseq) ?_
    have ends := C.hcur.end_ne.mpr occ
    have length := emit_segLen C
    have value : end1.val ≠ s'.built.plan.seq.val := fun e => ends (UScalar.eq_of_val_eq e)
    omega
  have first (occ : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
      (at_una : s'.built.plan.seq.val = row.send.una.val) :
      startsTimer inc.agreed (entries inc.log) (UInt32.ofNat row'.send.una.val) (.sent tx more) := by
    refine ⟨?_, ?_⟩
    · rw [C.htx]
      exact (TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair _ _ _ _ row s'.built hd.len out out' seg inc.pair
        C.ready C.hspan ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq C.hfour) C.hwr
        C.hencs).2.2.1.trans C.hplan.1.no_rst
    · rw [una, ← at_una]
      exact takes occ
  have idleFirst (occ : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
      (idle : row.send.una.val = row.send.max.val) : s'.built.plan.seq.val = row.send.una.val := by
    have above := C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una connected.una_le_next connected.next_le_max occ
    have below : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
    change row.send.una.val ≤ s'.built.plan.seq.val at above
    omega
  obtain ⟨_, cursor, value, allocates, -, -, -⟩ :=
    TcpLayerTopTimersBurstSent.sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built connected.rto_min C.hsent
  have moves := sent_timer_cases _ _ _ _ s'.clock row row' s'.built C.hsent
  have fresh (armed : row'.incarnation.timers.retransmit.val =
      min (s'.clock.val + min row.incarnation.rtt.rto.val seq.FAR.val) U64.max) :
      row'.timers.retransmit.val ≤ s'.clock.val + row.rtt.rto.val := by
    change row'.incarnation.timers.retransmit.val ≤ s'.clock.val + row.incarnation.rtt.rto.val
    omega
  have farthest : row'.timers.retransmit.val ≤ seq.FAR.val := TcpLayerTopTimersTickRow.u64_val_le_far _
  -- after the first probe of a closed window no segment is in flight
  have flat (stops : SentStopsTimer row s'.built.plan row') : row'.send.una = row'.send.max := una.trans stops.max_eq.symm
  refine ⟨fun f waits => ?_, fun f deferred => ?_, fun f _ counted => ?_⟩
  · by_cases waited : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred
    · have old := h.timer_start.waits (emit_timed C f) waited
      by_cases less : row'.timers.retransmit.val ≤ row.timers.retransmit.val
      · have kept := StartedBy.append old (Nat.cast_le.mpr less) noSample noNew
        unfold TimerFrom TcpLayerTopRowRecovery.startsUna
        rw [log, una]
        exact kept
      · have going : ¬ SentStopsTimer row s'.built.plan row' := fun stops => by
          rcases waits with flight | put
          · exact flight.ne (congrArg UScalar.val (flat stops))
          · rcases emit_quiet_retrans C (flat stops) with ⟨-, none_, -⟩ | ⟨-, -, same⟩
            · exact nomatch none_.symm.trans put
            · exact less (Nat.le_of_eq (congrArg UScalar.val same))
        rcases (or_assoc.mpr moves).resolve_right going with same | ⟨occ, why⟩
        · exact absurd (Nat.le_of_eq (congrArg UScalar.val same)) less
        · have armed := (value.resolve_left fun same => less (Nat.le_of_eq (congrArg UScalar.val same))).resolve_right going
          refine sets _ (first occ ?_) _ (fresh armed)
          rcases why with far | idle | same
          · exact absurd (farthest.trans (Nat.le_of_eq (congrArg UScalar.val far).symm)) less
          · exact idleFirst occ (congrArg UScalar.val idle).symm
          · exact congrArg UScalar.val same
    · have idle : row.send.una = row.send.max :=
        UScalar.eq_of_val_eq (Nat.le_antisymm C.ready.una_max (Nat.not_lt.mp fun lt => waited (Or.inl lt)))
      have none_ : row.retrans.first_handoff = .None := by
        cases marker : row.retrans.first_handoff with
        | None => rfl
        | Deferred => exact absurd (Or.inr marker) waited
      have now_ := waits.resolve_right fun d => nomatch (emit_handoff_none C none_).symm.trans d
      have occ : 0 < s'.built.plan.text.val ∨
          (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
        by_contra absent
        have ends : end1 = s'.built.plan.seq := by
          by_contra distinct
          exact absent (C.hcur.end_ne.mp distinct)
        have top := C.hcur.max_val
        have below : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
        have same := congrArg UScalar.val idle
        rw [una] at now_
        change row.send.una.val < row'.incarnation.send.max.val at now_
        change _ = max _ row.send.max.val at top
        rw [ends] at top
        omega
      have starts := first occ (idleFirst occ (congrArg UScalar.val idle))
      cases on : row.ecn.timer_hold with
      | true =>
        rcases value with same | armed | stops
        · have old := StartedBy.append (h.hold_start.idle (emit_timed C f) on idle (UInt32.ofNat row.send.una.val))
            (le_refl _) noSample noNew
          unfold TimerFrom TcpLayerTopRowRecovery.startsUna
          rw [log, una, show row'.timers.retransmit = row.timers.retransmit from same]
          exact old
        · exact sets _ starts _ (fresh armed)
        · exact nomatch stops.unheld.symm.trans on
      | false =>
        have stopped : row.timers.retransmit = seq.FAR := by
          by_contra running
          have deferred := (h.deferred_origin C.hfour).unheld_deferred
            (fun state => by have four := C.hfour; rw [state] at four; exact four)
            (fun state => by have four := C.hfour; rw [state] at four; exact four)
            (emit_timed C f).2 idle running on
          exact nomatch none_.symm.trans deferred
        exact sets _ starts _ (fresh ((allocates (cursor.end_ne.mpr occ) stopped on).resolve_right
          fun stops => now_.ne (congrArg UScalar.val (flat stops))))
  · have was : row.retrans.first_handoff = .Deferred := by
      rcases C.hpost.first_handoff_cleared_or_kept with cleared | kept
      · exact nomatch cleared.symm.trans deferred
      · exact kept.symm.trans deferred
    have since : row'.retrans.retry_since = row.retrans.retry_since :=
      ((sent_stall_cases _ _ _ _ s'.clock row row' s'.built C.hsent (h.probe_apart C.hrm0 C.hfour)).2 (Or.inr was)).1
    have old := StartedBy.append (h.timer_start.stall (emit_timed C f) was) (le_refl _) noSample noNew
    unfold TimerFrom TcpLayerTopRowRecovery.startsUna
    rw [log, since, rtt, una]
    exact old
  · have before : 0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
      rw [log, una] at counted
      exact counted.trans_le (TcpLayerTopRowRecovery.retransmissionTimeouts_append_le _ _ _ _ (by simp))
    have waited : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred := by
      by_contra quiet
      obtain ⟨landed, waiting⟩ := not_or.mp quiet
      have idle : row.send.una = row.send.max :=
        UScalar.eq_of_val_eq (Nat.le_antisymm C.ready.una_max (Nat.not_lt.mp landed))
      have none_ : row.retrans.first_handoff = .None := by
        cases marker : row.retrans.first_handoff with
        | None => rfl
        | Deferred => exact absurd marker waiting
      have flight := TcpLayerTopTimersTickRow.earliestOutstanding_of_row C.hrm0 C.hfour C.ready.iss_una
        C.ready.una_max (span_of_room connected.send_room)
      rw [ite_eq_right landed] at flight
      refine before.ne' (retransmissionTimeouts_of_no_position _ _ _ ?_)
      rw [earliestRtoPosition, show earliestOutstanding inc.agreed (proj (entries inc.log)) = none from flight,
        (h.handoff_sync C.hfour idle).2 none_]
      nofun
    refine (h.timer_start.whole (emit_timed C f) waited).append rfl log (by simp) una (congrArg (·.rto) rtt)
      (fun _ => ((sent_stall_cases _ _ _ _ s'.clock row row' s'.built C.hsent
        (h.probe_apart C.hrm0 C.hfour)).2
        (waited.imp_left fun lt same => lt.ne' (congrArg UScalar.val same))).1)
        (fun running t member whole => ?_) counted
    rcases value with same | armed | stops
    · rw [show row'.timers.retransmit = row.timers.retransmit from same] at running ⊢
      exact whole running
    · obtain ⟨_, rel⟩ := C.hrel
      refine TcpLayerTopRowRecovery.runs_after (now := s'.clock.val)
        (TcpLayerTopRecoverable.entries_time_le_of_hostReads C.hR rel.clock_inv.host_time_le
          C.hrm0.in_names inc (by rw [C.hcs_nm]; simp) _ member) running ?_
      change row'.incarnation.timers.retransmit.val = min (s'.clock.val + row.incarnation.rtt.rto.val) _
      have := seq.FAR_val_max
      omega
    · exact absurd stops.stopped running

end TcpLayerTopRowEmitRecords
