import Http1Properties.Fields
import Http1Properties.Splits

/-! # The connection rules are satisfiable by runs that do the work

Concrete runs that meet every connection rule of `Http1Connection` at once and
do what HTTP/1.1 is for: a server that receives a request waiting for
100 (Continue), answers it, receives its content, sends the final response,
then serves a pipelined request that asks for the connection to close and
closes it; a client that sends a request, reads an interim and a final
response, sends a second request with "close", reads its response and closes;
the TLS actions of both sides; a length-delimited body read whole, and one cut
short and recorded as incomplete.
-/

namespace Http1Spec.Properties

/-! ## Server -/

/-- The server's run: request 0 (PUT, 100-continue, one octet), 100, its
content, processing, 200; request 1 (GET, "close"), processing, 200 with
"close", close. -/
def serverRun : List ServerEvent :=
  [.recvRequest 0 (str "PUT") http11 putFields, .sendResponse 0 100 false, .recvContent 0,
   .process 0, .finishProcessing 0, .sendResponse 0 200 false,
   .recvRequest 1 (str "GET") http11 getCloseFields, .process 1, .finishProcessing 1,
   .sendResponse 1 200 true, .close]

theorem serverRun_traceOk : ServerTraceOk strictChoices true (fun _ => false) serverRun := by
  unfold ServerTraceOk
  rw [splits_iff]
  simp only [allSplits, serverRun, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals simp [ServerEvent.switchesAt, ServerEvent.switchedBefore, ServerEvent.answered,
    ServerEvent.processing, ServerEvent.methodOf, ServerEvent.reqCloses, ServerEvent.reqMustClose, ServerEvent.closesAfter,
    isInformational, isSuccessful, ServerEvent.continueDue, connect_ne_put, connect_ne_get]
  all_goals and_intros
  all_goals (try (intros; subst_vars; simp_all [putFields_persist, http11_ne_http10,
    no_connection_option _ putFields_noConnection]; done))
  all_goals (try (rintro i x x1 x2 (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> simp; done))
  all_goals (try (rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    simp_all [putFields_persist, no_connection_option _ putFields_noConnection]; done))

/-- The server's run meets every rule and owes nothing at its end. -/
theorem serverRun_stopOk : ServerStopOk strictChoices true (fun _ => false) serverRun :=
  ⟨serverRun_traceOk, fun h => h.1 (by simp [serverRun])⟩

/-! ## Client -/

/-- The client's run: a PUT, its 100 and 200; a GET with "close", its 200 with
"close"; close. -/
def clientRun : List ClientEvent :=
  [.sendRequest (str "PUT") false, .recvResponse (str "PUT") 100 http11 [] false,
   .recvResponse (str "PUT") 200 http11 respEmptyFields false, .sendRequest (str "GET") true,
   .recvResponse (str "GET") 200 http11 respCloseFields false, .close]

theorem clientRun_traceOk : ClientTraceOk strictChoices false true clientRun := by
  unfold ClientTraceOk
  rw [splits_iff]
  simp only [allSplits, clientRun, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals simp [outstandingMethods, finals, sends, isInformational, isSuccessful]
  · intros; subst_vars; exact ⟨rfl, fun h => nil_keeps h.ends⟩
  · intros; subst_vars; exact ⟨rfl, fun h => respEmpty_keeps h.ends⟩
  · refine ⟨?_, ?_⟩ <;> rintro _ _ _ _ (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · simp [put_ne_connect]
    · simp [put_ne_connect]
    · exact nil_keeps
    · exact respEmpty_keeps
  · refine ⟨?_, ?_⟩
    · rintro _ _ _ _ (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> simp [put_ne_connect]
    · intros; subst_vars; rfl

theorem clientRun_stopOk : ClientStopOk strictChoices false true clientRun :=
  ⟨clientRun_traceOk, fun h => h.1 (by simp [clientRun])⟩

/-! ## A length-delimited body -/

/-- Five declared octets, received in two pieces, the message complete. -/
def lengthWhole : List LengthBodyEvent := [.declared 5, .octets 2, .octets 3, .complete]

/-- Five declared octets, two received, the sender closes; the recipient
records the message as incomplete and closes (RFC 9112 6.3 item 6). -/
def lengthShort : List LengthBodyEvent :=
  [.declared 5, .octets 2, .senderClosed, .incomplete, .close]

theorem lengthWhole_traceOk : LengthBodyTraceOk 5 lengthWhole := by
  refine ⟨rfl, ?_⟩
  rw [splits_iff]
  simp only [allSplits, lengthWhole, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> refine ⟨by simp [LengthBodyEvent.received], ?_⟩ <;>
    rw [splits_iff] <;> simp [allSplits]

theorem lengthShort_traceOk : LengthBodyTraceOk 5 lengthShort := by
  refine ⟨rfl, ?_⟩
  rw [splits_iff]
  simp only [allSplits, lengthShort, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> refine ⟨by simp, ?_⟩ <;>
    rw [splits_iff] <;> simp [allSplits, LengthBodyEvent.received]

theorem lengthWhole_stopOk : LengthBodyStopOk 5 lengthWhole := by
  refine ⟨lengthWhole_traceOk, ?_⟩
  rintro ⟨q, x, r, h, hx, _, _, hr⟩
  have hl := congrArg List.getLast? h
  rcases hr with rfl | rfl <;> rcases hx with rfl | rfl <;> simp [lengthWhole] at hl

theorem lengthShort_stopOk : LengthBodyStopOk 5 lengthShort := by
  refine ⟨lengthShort_traceOk, ?_⟩
  rintro ⟨q, x, r, h, hx, _, _, hr⟩
  have hl := congrArg List.getLast? h
  rcases hr with rfl | rfl <;> rcases hx with rfl | rfl <;> simp [lengthShort] at hl

end Http1Spec.Properties
