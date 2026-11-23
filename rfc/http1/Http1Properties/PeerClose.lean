import Http1Properties.Fields
import Http1Properties.Splits

/-! # A client close while a 100 (Continue) is due

RFC 9112 9.5: "A client, server, or proxy MAY close the transport connection
at any time." While a request is owed an immediate response
(`ServerEvent.continueDue`), `ServerTraceOk` lets the client close the
connection (`ServerEvent.peerClosed`). Before commit "rfc/http1: a client may
close while a 100 (Continue) is due" it did not, and `peer_close_refused`
proved the trace below refused.
-/

namespace Http1Spec.Properties

/-- The PUT that waits for 100 (Continue) is owed an immediate response once
its head is in. -/
theorem put_continueDue :
    ServerEvent.continueDue strictChoices [.recvRequest 0 (str "PUT") http11 putFields] 0 := by
  refine ⟨⟨str "PUT", http11, putFields, .length 1, by simp, rfl, put_expects, put_framing,
    show 1 > 0 by decide⟩, by simp, by simp, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  rintro ⟨s, c, h, _⟩
  simp at h

/-- The client sends the PUT and closes the connection before the server
answers: the rules allow it. -/
theorem peer_close_allowed :
    ServerTraceOk strictChoices true (fun _ => false)
      [.recvRequest 0 (str "PUT") http11 putFields, .peerClosed] := by
  unfold ServerTraceOk
  rw [splits_iff]
  simp only [allSplits, List.nil_append]
  refine ⟨?_, ?_, trivial⟩
  · simp only [List.not_mem_nil, not_false_eq_true, true_and, false_implies]
    refine ⟨fun h => ?_, ?_, ?_⟩
    · obtain ⟨_, _, _, h, _⟩ := h
      cases h
    · simp
    · simp only [reduceCtorEq, false_implies, implies_true, true_and, ServerEvent.recvRequest.injEq]
      exact ⟨fun j _ _ _ ⟨hj, _⟩ => ⟨hj.symm, fun ⟨_, _, _, _, hm, _⟩ => by simp at hm⟩,
        by simp, fun i h => by simp [ServerEvent.continueDue] at h⟩
  · simp [ServerEvent.switchesAt]

end Http1Spec.Properties
