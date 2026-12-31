import RfcFormTcpCalls.LastRules
import RfcFormTcpCalls.Bridge

/-! A local failure grows the call trace and its report debts while
preserving the endpoint trace. -/

open Machines

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message Secret : Type} {cfgOf : Secret → HostForm.NamedConfig} {secret : Secret}
  {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {sackRuns : Nat → Nat}

@[simp] theorem resolutions_append (l extra : List (CallsEv Message)) :
    resolutions (l ++ extra) = resolutions l ++ resolutions extra :=
  List.filterMap_append

theorem pendingReports_resolution_failed (log : List (CallsEv Message))
    (token : Nat) (names : List Nat) (pending : List (Nat × Report))
    (before : pendingReports log = some pending) :
    pendingReports (log ++ [.resolution (.failed token names)]) =
      some (recordResolutionReports pending names) := by
  rw [pendingReports_append, before]
  rfl

variable {settled : Nat → Nat → Prop}

/-- A resolution callback leaves the endpoint and owed logs unchanged.
Failure can coalesce new report debts. -/
theorem allowed_resolution_snoc {log : List (CallsEv Message)} (resolution : ResolutionEvent)
    (base : (form Message cfgOf secret tolPpm cfg cookies settled).Allowed log) :
    (form Message cfgOf secret tolPpm cfg cookies settled).Allowed
      (log ++ [.resolution resolution]) := by
  let event : CallsEv Message := .resolution resolution
  obtain ⟨endpoint, ⟨owed, owedBefore⟩, ⟨pending, reports⟩, ordered, icmp, throttle, path⟩ := base
  have hostSame : toHostLog (log ++ [event]) = toHostLog log := by
    rw [toHostLog_append]
    exact List.append_nil _
  refine ⟨?_, ⟨owed, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact allowedReading_append endpoint rfl
  · unfold owedState at owedBefore ⊢
    rw [owedFrom_append, owedBefore]
    rfl
  · change ∃ out, pendingReports (log ++ [event]) = some out
    rw [pendingReports_append, reports]
    cases resolution <;> exact ⟨_, rfl⟩
  · unfold NonDecreasing at ordered ⊢
    rw [List.pairwise_append]
    refine ⟨ordered, List.pairwise_singleton _ _, ?_⟩
    intro _ _ b member _ _ _ timed
    obtain rfl := List.mem_singleton.mp member
    cases timed
  · exact unmatchedIcmpOk_append icmp (by
      intro x member t e
      obtain rfl := List.mem_singleton.mp member
      intro impossible
      cases impossible)
  · change HostChallengeThrottleOk cfgOf secret tolPpm cfg (log ++ [event]) cookies
    unfold HostChallengeThrottleOk at throttle ⊢
    rwa [hostSame]
  · exact lastRulesOk_append path (by
      intro x member
      obtain rfl := List.mem_singleton.mp member
      rfl)

/-- A resolution callback sends nothing. -/
theorem HostSackedSkipOk.resolution {log : List (CallsEv Message)} {e : ResolutionEvent}
    (skips : HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns log cookies) :
    HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns (log ++ [.resolution e]) cookies := by
  unfold HostSackedSkipOk
  rwa [toHostLog_append, show toHostLog [CallsEv.resolution (Message := Message) e] = [] from rfl, List.append_nil]

/-- The joined RFC licenses a failure's reports using the earlier live wait
of each named TCP record. -/
theorem allowed_resolution_failed {log : List (CallsEv Message)} {waits : Nat → Option Nat}
    {token : Nat} {names : List Nat}
    (base : (form Message cfgOf secret tolPpm cfg cookies settled).Allowed log)
    (trace : ResolutionTrace (resolutions log) waits)
    (skips : HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns log cookies)
    (valid : (ResolutionEvent.failed token names).valid waits) :
    (formWithResolution Message cfgOf secret tolPpm cfg sackRuns cookies settled).Allowed
      (log ++ [.resolution (.failed token names)]) := by
  refine ⟨allowed_resolution_snoc (.failed token names) base,
    ⟨resolutionWaitStep waits (.failed token names), ?_⟩, skips.resolution⟩
  rw [resolutions_append]
  exact trace.snoc valid

theorem resolution_latest (log : List (CallsEv Message)) :
    (formWithResolution Message cfgOf secret tolPpm cfg sackRuns cookies settled).latest log =
      (form Message cfgOf secret tolPpm cfg cookies settled).latest log := by
  induction log with
  | nil => rfl
  | cons event history ih =>
    simp only [Rfc.latest, ih]
    rfl

theorem resolution_clock (log : List (CallsEv Message)) (now : Aeneas.Std.U64) :
    (formWithResolution Message cfgOf secret tolPpm cfg sackRuns cookies settled).clock log now =
      (form Message cfgOf secret tolPpm cfg cookies settled).clock log now := by
  rw [Rfc.clock, Rfc.clock, resolution_latest]

/-- A finishing suffix cannot invent a wait or a failure. Both inputs
must come from below. -/
theorem resolutionTrace_own_suffix {log suffix : List (CallsEv Message)} {waits : Nat → Option Nat}
    (trace : ResolutionTrace (resolutions log) waits)
    (own : ∀ e ∈ suffix, (form Message cfgOf secret tolPpm cfg cookies settled).Own e) :
    ∃ after, ResolutionTrace (resolutions (log ++ suffix)) after := by
  induction suffix using List.reverseRecOn with
  | nil => exact ⟨waits, by simpa only [List.append_nil] using trace⟩
  | append_singleton earlier e ih =>
    obtain ⟨prior, before⟩ := ih (fun e found => own e (List.mem_append_left _ found))
    have ownLast : e.below = [] := (own e (List.mem_append_right earlier (List.mem_singleton_self e))).1
    rw [← List.append_assoc, resolutions_append]
    cases e with
    | resolution _ => cases ownLast
    | _ => exact ⟨prior, by simpa only [resolutions, List.filterMap_cons, List.filterMap_nil,
             List.append_nil] using before⟩

/-- Own events that finish the log in the form with every name settled finish it in this one. -/
theorem finished_with_resolution {log suffix : List (CallsEv Message)}
    (allowed : (formWithResolution Message cfgOf secret tolPpm cfg sackRuns cookies settled).Allowed log)
    (own : ∀ e ∈ suffix, (form Message cfgOf secret tolPpm cfg cookies settled).Own e)
    (finished : (form Message cfgOf secret tolPpm cfg cookies fun _ _ => True).Finished (log ++ suffix))
    (skips : HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns (log ++ suffix) cookies) :
    (formWithResolution Message cfgOf secret tolPpm cfg sackRuns cookies settled).Finished (log ++ suffix) := by
  obtain ⟨⟨_, _, _, _, _, _, _, strict, _⟩, ⟨_, trace⟩, _⟩ := allowed
  obtain ⟨host, owed, reports, ordered, icmp, throttle, path, _, releases⟩ := finished
  exact ⟨⟨host, owed, reports, ordered, icmp, throttle, path, hostReceiveRefusedOk_append strict fun e member =>
    CallsEv.receiveQuiet_of_callQuiet (CallsEv.callQuiet_of_above_nil (own e member).2), releases⟩, resolutionTrace_own_suffix trace own, skips⟩

#print axioms allowed_resolution_failed

end TcpProtoSpec.HostCalls
