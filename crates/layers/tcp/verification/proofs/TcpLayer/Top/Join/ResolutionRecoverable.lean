import RfcFormTcpCalls.PathAndReceive
import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Lemmas.Close.Log

/-! A finishing suffix may drain the final report queue after completing the
endpoint trace. This lets the same endpoint suffix finish after a local
resolution failure coalesces pending reports. -/

open Machines
open TcpLayerTopInv (Msg)
open TcpLayerTopCloseLog (ackDeadlinesOkCalls_mono incFinishedCalls_mono incLive_mono)

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
  {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}

private theorem report_free_suffix (suffix : List (CallsEv Msg)) :
    ∃ kept : List (CallsEv Msg), kept.Sublist suffix ∧ toHostLog kept = toHostLog suffix ∧
      (∀ st, owedFrom st kept = owedFrom st suffix) ∧
      (∀ t nm, CallsEv.deferred t nm ∈ suffix → CallsEv.deferred t nm ∈ kept) ∧
      ∀ queue, ∃ after, pendingReportsFrom queue kept = some after := by
  induction suffix with
  | nil => exact ⟨[], .slnil, rfl, fun _ => rfl, (fun _ _ h => nomatch h), fun q => ⟨q, rfl⟩⟩
  | cons e tail ih =>
    obtain ⟨rest, sub, host, owed, deferred, total⟩ := ih
    have keep (step : ∀ q, ∃ q', reportsStep q e = some q') :
        ∃ kept : List (CallsEv Msg), kept.Sublist (e :: tail) ∧
          toHostLog kept = toHostLog (e :: tail) ∧
          (∀ st, owedFrom st kept = owedFrom st (e :: tail)) ∧
          (∀ t nm, CallsEv.deferred t nm ∈ e :: tail → CallsEv.deferred t nm ∈ kept) ∧
          ∀ queue, ∃ after, pendingReportsFrom queue kept = some after := by
      refine ⟨e :: rest, sub.cons_cons e, ?_, ?_, ?_, ?_⟩
      · change toHostLog ([e] ++ rest) = toHostLog ([e] ++ tail)
        rw [toHostLog_append, toHostLog_append, host]
      · intro st
        change owedFrom st ([e] ++ rest) = owedFrom st ([e] ++ tail)
        rw [owedFrom_append, owedFrom_append]
        cases owedFrom st [e] with
        | none => rfl
        | some st => exact owed st
      · intro t nm h
        exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (deferred t nm))
      · intro queue
        obtain ⟨next, stepped⟩ := step queue
        simpa only [pendingReportsFrom, stepped] using total next
    cases e with
    | pullReport t nm report =>
      refine ⟨rest, sub.cons _, host, owed, ?_, total⟩
      intro t' nm' seen
      rcases List.mem_cons.mp seen with impossible | seen
      · cases impossible
      · exact deferred t' nm' seen
    | resolution event => cases event <;> exact keep (fun _ => ⟨_, rfl⟩)
    | unsentSeg nm pair tx more reason lost => cases reason <;> cases lost <;> exact keep (fun _ => ⟨_, rfl⟩)
    | _ => exact keep (fun _ => ⟨_, rfl⟩)

variable {settled : Nat → Nat → Prop}

/-- Preserve a finishing endpoint suffix across a change to the prefix's
report queue. The suffix reuses its original times and drains its remaining
report debts at the end. -/
theorem recoverable_of_report_queue
    {l next : List (CallsEv Msg)} {t : Nat}
    (allowed : (form Msg cfgOf secret tolPpm cfg cookies settled).Allowed next)
    (clock : (form Msg cfgOf secret tolPpm cfg cookies settled).latest next ≤ t)
    (sameHost : toHostLog next = toHostLog l) (sameOwed : owedState next = owedState l)
    (sameDeferred : ∀ time nm, CallsEv.deferred time nm ∈ l → CallsEv.deferred time nm ∈ next)
    (sameKept : ∀ cs, TimerRunsWhileKept cs l → TimerRunsWhileKept cs next)
    (before : (form Msg cfgOf secret tolPpm cfg cookies settled).Recoverable l t) :
    (form Msg cfgOf secret tolPpm cfg cookies settled).Recoverable next t := by
  let r := form Msg cfgOf secret tolPpm cfg cookies settled
  obtain ⟨suffix, own, future, ⟨⟨cs, reads, runs, ack, live⟩, owed, _, ordered, _, throttle, _⟩⟩ := before
  obtain ⟨kept, sub, host, keptOwed, keptDeferred, total⟩ := report_free_suffix suffix
  obtain ⟨pending, reports⟩ := allowed.2.2.1
  obtain ⟨after, nextReports⟩ := total pending
  let time := max t (r.latest (next ++ kept))
  let drains := drainReports (Message := Msg) time after
  have drainTime (e : CallsEv Msg) (h : e ∈ drains) : e.time = some time := by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    rfl
  have owned (e : CallsEv Msg) (h : e ∈ kept ++ drains) : r.Own e := by
    rcases List.mem_append.mp h with old | drained
    · exact own e (sub.subset old)
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp drained
      exact ⟨rfl, rfl⟩
  refine ⟨kept ++ drains, owned, ?_, ?_⟩
  · intro e h atTime timed
    rcases List.mem_append.mp h with old | drained
    · exact future e (sub.subset old) atTime timed
    · change e.time = some atTime at timed
      rw [drainTime e drained] at timed
      cases timed
      exact Nat.le_max_left _ _
  have nextHost : toHostLog (next ++ (kept ++ drains)) = toHostLog (l ++ suffix) := by
    rw [toHostLog_append, toHostLog_append, toHostLog_append, sameHost, host]
    rw [drainReports_toHostLog time after, List.append_nil]
  have deferrals : ∀ time nm, CallsEv.deferred time nm ∈ l ++ suffix →
      CallsEv.deferred time nm ∈ next ++ (kept ++ drains) := by
    intro time nm seen
    rcases List.mem_append.mp seen with prior | ext
    · exact List.mem_append_left _ (sameDeferred time nm prior)
    · exact List.mem_append_right _ (List.mem_append_left _ (keptDeferred time nm ext))
  have preOrdered : NonDecreasing (next ++ kept) := by
    unfold NonDecreasing at *
    rw [List.pairwise_append] at ordered ⊢
    refine ⟨allowed.2.2.2.1, ordered.2.1.sublist sub, ?_⟩
    intro a ha b hb ta tb hta htb
    exact Nat.le_trans
      (Nat.le_trans (latest_ge_of_mem (cfgOf := cfgOf) (secret := secret)
        (tolPpm := tolPpm) (cfg := cfg) (cookies := cookies) ha hta) clock)
      (future b (sub.subset hb) tb htb)
  refine ⟨⟨cs, ?_, (sameKept cs runs.of_prefix).append (own_keeps_none owned), ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [nextHost]
  · rw [nextHost]
    intro nm listed c hc
    exact ackDeadlinesOkCalls_mono deferrals (ack nm listed c hc)
  · rw [nextHost]
    intro nm listed
    exact incLive_mono (fun c h => incFinishedCalls_mono deferrals h) _ (live nm listed)
  · change owedFrom OwedState.empty (next ++ (kept ++ drains)) = some OwedState.empty
    rw [owedFrom_append, show owedFrom OwedState.empty next = owedFrom OwedState.empty l from sameOwed]
    change owedFrom OwedState.empty (l ++ suffix) = some OwedState.empty at owed
    rw [owedFrom_append] at owed
    cases start : owedFrom OwedState.empty l with
    | none => simp [start] at owed
    | some st =>
      simp only [start, Option.bind_some] at owed
      simp only [Option.bind_some, owedFrom_append, keptOwed, owed]
      exact drainReports_owedFrom time OwedState.empty after
  · unfold pendingReports
    rw [pendingReportsFrom_append, show pendingReportsFrom [] next = some pending from reports,
      Option.bind_some, pendingReportsFrom_append, nextReports, Option.bind_some]
    exact drainReports_pendingReports time after
  · rw [← List.append_assoc]
    exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret)
      (tolPpm := tolPpm) (cfg := cfg) (cookies := cookies)
      preOrdered (Nat.le_max_right _ _) drainTime
  · exact unmatchedIcmpOk_append allowed.2.2.2.2.1 fun e h _ _ equal => by
      have taken := (owned e h).1
      subst e
      cases taken
  · unfold HostChallengeThrottleOk at throttle ⊢
    rwa [nextHost]
  · exact pathAndReceiveOk_append allowed.2.2.2.2.2.2
      (fun e h => CallsEv.sizeQuiet_of_below_nil (owned e h).1)
      fun e h => CallsEv.receiveQuiet_of_above_nil (owned e h).2

#print axioms recoverable_of_report_queue

end TcpProtoSpec.HostCalls
