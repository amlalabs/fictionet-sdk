import Http1Properties.PeerClose

/-! # Runs that stop owing an action are refused

Each run below meets the trace rule (`ServerTraceOk`, `ClientTraceOk`,
`LengthBodyTraceOk`) and stops where the RFC requires an action, doing
nothing. The trace rules judge prefixes, so they accept it; the stop rules
(`ServerStopOk`, `ClientStopOk`, `LengthBodyStopOk`) refuse it.
-/

namespace Http1Spec.Properties

/-- RFC 9110 10.1.1: a server that receives a request waiting for 100
(Continue) and does nothing. -/
def silentOnContinue : List ServerEvent := [.recvRequest 0 (str "PUT") http11 putFields]

theorem silentOnContinue_traceOk :
    ServerTraceOk strictChoices true (fun _ => false) silentOnContinue := by
  unfold ServerTraceOk
  rw [splits_iff]
  simp only [allSplits, silentOnContinue]
  refine ⟨?_, trivial⟩
  simp only [List.not_mem_nil, not_false_eq_true, true_and, false_implies]
  refine ⟨fun h => ?_, by simp, ?_⟩
  · obtain ⟨_, _, _, h, _⟩ := h
    cases h
  · simp only [reduceCtorEq, false_implies, implies_true, true_and, ServerEvent.recvRequest.injEq]
    exact ⟨fun j _ _ _ ⟨hj, _⟩ => ⟨hj.symm, fun ⟨_, _, _, _, hm, _⟩ => by simp at hm⟩,
      by simp, fun i h => by simp [ServerEvent.continueDue] at h⟩

theorem silentOnContinue_refused :
    ¬ ServerStopOk strictChoices true (fun _ => false) silentOnContinue :=
  fun h => h.2 ⟨by simp [silentOnContinue], Or.inr (Or.inl ⟨0, put_continueDue⟩)⟩

/-- RFC 9112 9.6: a server that answers a request carrying "close" and does
not close. -/
def silentAfterClose : List ServerEvent :=
  [.recvRequest 0 (str "GET") http11 getCloseFields, .process 0, .finishProcessing 0,
   .sendResponse 0 200 false]

theorem silentAfterClose_traceOk :
    ServerTraceOk strictChoices true (fun _ => false) silentAfterClose := by
  unfold ServerTraceOk
  rw [splits_iff]
  simp only [allSplits, silentAfterClose, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  all_goals simp [ServerEvent.switchesAt, ServerEvent.switchedBefore, ServerEvent.answered,
    ServerEvent.processing, ServerEvent.methodOf, ServerEvent.reqCloses, ServerEvent.continueDue,
    ServerEvent.closesAfter, isInformational, isSuccessful, connect_ne_get]
  all_goals (intros; subst_vars; simp_all)

theorem silentAfterClose_refused :
    ¬ ServerStopOk strictChoices true (fun _ => false) silentAfterClose :=
  fun h => h.2 ⟨by simp [silentAfterClose], Or.inl
    ⟨0, 200, false, by simp [silentAfterClose],
      Or.inr ⟨by decide, Or.inl ⟨str "GET", http11, getCloseFields, by simp [silentAfterClose],
        getClose_closes⟩⟩⟩⟩

/-- RFC 9110 10.1.1: a server that sends 100 (Continue), receives and
processes the content, and sends no final response. -/
def silentAfterContinue : List ServerEvent :=
  [.recvRequest 0 (str "PUT") http11 putFields, .sendResponse 0 100 false, .recvContent 0,
   .process 0, .finishProcessing 0]

theorem silentAfterContinue_traceOk :
    ServerTraceOk strictChoices true (fun _ => false) silentAfterContinue := by
  unfold ServerTraceOk
  rw [splits_iff]
  simp only [allSplits, silentAfterContinue, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals simp [ServerEvent.switchesAt, ServerEvent.switchedBefore, ServerEvent.answered,
    ServerEvent.processing, ServerEvent.methodOf, ServerEvent.reqCloses, ServerEvent.continueDue,
    ServerEvent.closesAfter, ServerEvent.reqMustClose, isInformational, isSuccessful, connect_ne_put]
  all_goals (intros; subst_vars; simp_all [http11_ne_http10])

theorem silentAfterContinue_refused :
    ¬ ServerStopOk strictChoices true (fun _ => false) silentAfterContinue :=
  fun h => h.2 ⟨by simp [silentAfterContinue], Or.inr (Or.inr ⟨0, false, by simp [silentAfterContinue],
    by simp [silentAfterContinue], by simp [silentAfterContinue, ServerEvent.answered, isInformational],
    by simp [silentAfterContinue]⟩)⟩

/-- RFC 9112 9.6: a client that sent "close", reads the final response, and
does not close. -/
def clientSilentAfterClose : List ClientEvent :=
  [.sendRequest (str "GET") true, .recvResponse (str "GET") 200 http11 respEmptyFields false]

theorem clientSilentAfterClose_traceOk :
    ClientTraceOk strictChoices false true clientSilentAfterClose := by
  unfold ClientTraceOk
  rw [splits_iff]
  simp only [allSplits, clientSilentAfterClose, List.nil_append]
  refine ⟨by simp, ?_, trivial⟩
  simp [outstandingMethods, isInformational, isSuccessful]
  intros; subst_vars; rfl

theorem clientSilentAfterClose_refused :
    ¬ ClientStopOk strictChoices false true clientSilentAfterClose :=
  fun h => h.2 ⟨by simp [clientSilentAfterClose], [.sendRequest (str "GET") true], str "GET", 200,
    http11, respEmptyFields, false, rfl, Or.inr ⟨⟨str "GET", by simp⟩, by decide, by simp [sends, finals]⟩⟩

/-- RFC 9112 9.6: a client that reads a response carrying "close" and does not
close. -/
def clientSilentOnClose : List ClientEvent :=
  [.sendRequest (str "GET") false, .recvResponse (str "GET") 200 http11 respCloseFields false]

theorem clientSilentOnClose_traceOk :
    ClientTraceOk strictChoices false true clientSilentOnClose := by
  unfold ClientTraceOk
  rw [splits_iff]
  simp only [allSplits, clientSilentOnClose, List.nil_append]
  refine ⟨by simp, ?_, trivial⟩
  simp [outstandingMethods, isInformational, isSuccessful]
  intros; subst_vars; rfl

theorem clientSilentOnClose_refused :
    ¬ ClientStopOk strictChoices false true clientSilentOnClose :=
  fun h => h.2 ⟨by simp [clientSilentOnClose], [.sendRequest (str "GET") false], str "GET", 200,
    http11, respCloseFields, false, rfl, Or.inl (Or.inr (Or.inl respClose_closes))⟩

/-- RFC 9112 6.3 item 6: a recipient whose sender closes after two of five
declared octets, and that does nothing. -/
def lengthSilent : List LengthBodyEvent := [.declared 5, .octets 2, .senderClosed]

theorem lengthSilent_traceOk : LengthBodyTraceOk 5 lengthSilent := by
  refine ⟨rfl, ?_⟩
  rw [splits_iff]
  simp only [allSplits, lengthSilent, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, trivial⟩ <;> refine ⟨by simp, ?_⟩ <;>
    rw [splits_iff] <;> simp [allSplits, LengthBodyEvent.received]

theorem lengthSilent_refused : ¬ LengthBodyStopOk 5 lengthSilent :=
  fun h => h.2 ⟨[.declared 5, .octets 2], .senderClosed, [], rfl, Or.inl rfl, by simp,
    by simp [LengthBodyEvent.received], Or.inl rfl⟩

end Http1Spec.Properties
