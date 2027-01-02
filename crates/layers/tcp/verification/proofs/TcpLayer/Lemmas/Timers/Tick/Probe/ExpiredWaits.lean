import TcpLayer.Effect.Output.ProbeAt
import TcpLayer.Inv.TopInv.RowDefs.WholeRto
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredRow

/-! # What waits behind a closed window as the probes' timer runs out

The row owes the probe, and the timer starts again (`probedRow`). The wait for that probe is over
(RFC 9293 3.8.6.1): a whole RTO for the first one, and what the last one left for a later one. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {Bf Rn M : Type} {row : conn.Conn Bf Rn} {a : Agreed} {log es : List (Entry M)} {wake : U64}

/-- The timer that starts again as it runs out runs for one timeout: that entry does not move the timeout. -/
theorem againBy_expired (waits : windowWaits a log = true) (counted : probePutOff a log = false)
    (rto : (row.rtt.rto.val : Rat) ≤ TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto a log) :
    AgainBy a (log ++ .probeExpired row.now.val :: es) (TcpEffect.probeAgainAt row row.now) := by
  refine ⟨log.length, row.now.val, by simpa using waits, by simp [probeTimedOut, counted], ?_⟩
  have still : rtoAfter tcpEndpointConfig.rto a (log ++ [.probeExpired row.now.val]) =
      rtoAfter tcpEndpointConfig.rto a log := by
    have silent : proj (log ++ [.probeExpired row.now.val]) = proj log := by
      rw [proj, List.filterMap_append]; exact List.append_nil _
    rw [TcpLayerRtoWhole.rtoAfter_snoc]
    simp [rtoStep, silent]
  rw [List.take_length_add_append, List.take_succ_cons, List.take_zero,
    TcpLayerRtoWhole.wholeRto_same still (by simp [Entry.isRtt])]
  have most : (TcpEffect.probeAgainAt row row.now).val ≤ row.now.val + row.rtt.rto.val := by
    rw [TcpEffect.probeAgainAt, core.num.U64.saturating_add_val_eq]
    exact (Nat.min_le_right _ _).trans (Nat.add_le_add_left ((TcpEffect.rtoMs_val row).trans_le (Nat.min_le_left _ _)) _)
  have most : ((TcpEffect.probeAgainAt row row.now).val : Rat) ≤ row.now.val + row.rtt.rto.val := by exact_mod_cast most
  linarith

/-- The probe that is owed has waited its time. -/
theorem probesTimed_probed (timed : ProbesTimed row a log) (owes : row.owes = true)
    (ended : row.timers.persist.val ≤ row.now.val)
    (first : row.retrans.probe_ms = 0#u64 → TcpEffect.probeDue row row.now = true) (segments : ∀ e ∈ es, NoSegment e)
    (again : row.retrans.probe_ms ≠ 0#u64 → AgainBy a (log ++ es) (TcpEffect.probeAgainAt row row.now)) :
    ProbesTimed (probedRow row row.now wake) a (log ++ es) where
  first unprobed := by
    rw [probesSince_append segments]
    have due := (TcpEffect.probeDue_iff.mp (first unprobed)).2
    have at_ : TcpEffect.probeAt row = core.num.U64.saturating_add row.retrans.una_since (TcpEffect.rtoMs row) :=
      TcpEffect.probeAt_of_unprobed unprobed
    rw [at_, Library.u64_saturating_add_val, ← seq.FAR_val_max] at due
    have whole : (TcpEffect.rtoMs row).val ≤ row.now.val - row.retrans.una_since.val := by omega
    have waits := timed.first unprobed
    cases went : probesSince a log with
    | nil => exact ⟨nofun, .inl (.inl owes), .inl (whole.trans (Nat.le_mul_of_pos_left _ Nat.two_pos)), .inl whole,
        (absurd · (TcpEffect.probeAsked_ne_no _))⟩
    | cons last =>
      rw [went] at waits
      have owed {P : Prop} (unowed : row.retrans.probe_owed = .No) : P :=
        absurd unowed (waits.restarted last rfl).1
      exact ⟨fun last at_ => ⟨TcpEffect.probeAsked_ne_no _, (waits.restarted last at_).2⟩, .inl (.inl owes),
        waits.over.imp_right (.imp_left owed),
        waits.backoff.imp_right (.imp_left owed),
        (absurd · (TcpEffect.probeAsked_ne_no _))⟩
  next probed := by
    obtain ⟨last, earlier, went, waits⟩ := timed.next probed
    exact ⟨last, earlier, (probesSince_append segments).trans went, .inl (.inl owes),
      fun ends => .inl ((waits.over ends).elim id fun runs => runs.2.1.trans ended),
      waits.capped, waits.least, waits.spaced, (absurd · (TcpEffect.probeAsked_ne_no _)), waits.later⟩
  again probed _ := again probed
  put_off counts := by
    have same := TcpEffect.timedOut_put_off (row := row) counts.1
    unfold CountsPutOff probedRow at counts
    rw [same] at counts
    exact (timed.put_off counts).imp_right (·.append es)

/-- Only the wait for the probe goes on. -/
theorem windowWaits_probed (kept : WindowWaits row a log) (waits : windowWaits a log = true) (owes : row.owes = true)
    (ended : row.timers.persist.val ≤ row.now.val)
    (first : row.retrans.probe_ms = 0#u64 → TcpEffect.probeDue row row.now = true) (synced : row.state ≠ .SynSent)
    (segments : ∀ e ∈ es, NoSegment e) (dated : ∀ e ∈ es, row.retrans.una_since.val ≤ e.time)
    (again : row.retrans.probe_ms ≠ 0#u64 → AgainBy a (log ++ es) (TcpEffect.probeAgainAt row row.now)) :
    WindowWaits (probedRow row row.now wake) a (log ++ es) := by
  have shut {grown : List (Entry M)} (rested : Rested a (log ++ grown)) (none_ : ∀ e ∈ grown, NoSegment e) :
      WaitsClosed a log := (rested.of_append none_).windowWaits.mp waits
  have opened {P : Prop} (rested : RestedWith false a (log ++ es)) : P :=
    have old := rested.of_append segments
    absurd ((old.1.windowWaits.mp waits).2.symm.trans old.2) nofun
  exact kept.append (fun live _ _ _ => ⟨live, le_rfl⟩) (fun live rested => kept.counted live (rested.of_append segments))
    (fun live closed => probesTimed_probed (kept.closed live (shut ⟨closed.1.1, closed.1.2.1⟩ segments)) owes ended
      first segments again)
    (fun live => (kept.asked live).append segments)
    (fun _ rested none_ => absurd ((shut rested.1 segments).1.append rested.1 segments) none_)
    (fun _ text => opened ⟨⟨text.1.1, text.1.2.1⟩, text.2.2⟩)
    (fun _ _ e at_ _ => dated e (List.mem_of_getElem? at_))
    (fun _ _ _ at_ _ => (segments _ (List.mem_of_getElem? at_)).elim)
    (fun live rested => kept.retried live (rested.of_append segments))
    (fun _ text => opened ⟨⟨text.1.1, text.1.2.1⟩, text.2.2⟩) (fun _ rested => opened rested)
    fun opening => absurd opening synced

end TcpLayerTopTimersTickProbe
