import SshSatisfiable.Protocol

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem empty_global_replies : GlobalRepliesOk environment.globalSupported [] [] := by
  simp [GlobalRepliesOk, globalReplies, wantReplyGlobals]

theorem pending_global_reply : GlobalRepliesOk environment.globalSupported [.globalRequest true global] [] := by
  simp [GlobalRepliesOk, globalReplies, wantReplyGlobals]

theorem matched_global_reply : GlobalRepliesOk environment.globalSupported
    [.globalRequest true global] [.requestFailure] := by
  constructor
  · decide +kernel
  · intro i request reply atRequest atReply
    cases i with
    | succ i => simp [wantReplyGlobals] at atRequest
    | zero =>
      cases atRequest
      cases atReply
      trivial

theorem global_replies : GlobalRepliesTraceOk environment.globalSupported events := by
  intro n within
  rcases n with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | exact empty_global_replies | exact pending_global_reply | exact matched_global_reply

theorem global_outcomes : GlobalOutcomesOk environment.globalSupported environment.portAvailable
    events connection.globalOutcomes := by
  constructor
  · rfl
  · intro outcome member
    change outcome ∈ [⟨10, false, 0, .allFamilies⟩] at member
    simp only [List.mem_singleton] at member
    subst outcome
    intro s w request received
    change some (Ev.recv 5 (.globalRequest true global) .processed) =
      some (Ev.recv s (.globalRequest w request) .processed) at received
    cases received
    refine ⟨?_, ?_⟩
    · intro impossible
      cases impossible
    · intro _ reply atReply
      change some Msg.requestFailure = some reply at atReply
      cases atReply
      constructor
      · simp
      · intro impossible
        cases impossible

theorem service_requests : serviceRequestsRecv events = [(6, serviceUserauth)] := by rfl

theorem service_trace : ServiceTraceOk environment.services events := by
  constructor
  · intro j service sent
    have position : j = 7 ∧ service = serviceUserauth := by
      simp only [event_lookup] at sent
      simpa [events, reply_value, indexed, indexedFrom, eq_comm] using sent
    obtain ⟨rfl, rfl⟩ := position
    exact ⟨6, rfl, by decide, rfl⟩
  · intro i service member forbidden
    rw [service_requests] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    obtain ⟨rfl, rfl⟩ := member
    have allowed : environment.services serviceUserauth = true := rfl
    rw [allowed] at forbidden
    cases forbidden

theorem algorithm_capabilities : CapabilitiesOk capabilities events := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro ki member
  have present : ki ∈ (sentMsgs events).filterMap kexinitOf :=
    List.mem_filterMap.mpr ⟨.kexinit ki, member, rfl⟩
  rw [own_kexes, List.mem_singleton] at present
  subst ki
  simp [freshOffer, config, offer, capabilities, algorithms]

#print axioms global_replies
#print axioms global_outcomes
#print axioms service_trace
#print axioms algorithm_capabilities

end SshSpec.Satisfiable.Session
