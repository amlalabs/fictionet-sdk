import Http1Properties.ServerStep
import Http1Properties.ClientStep
import Http1Properties.Witness

/-! # The server's staged close, and a switch as the end of HTTP/1.1

RFC 9112 9.6: "First, the server performs a half-close by closing only the
write side of the read/write connection. The server then continues to read from
the connection until it receives a corresponding close by the client".
`ServerTraceOk` allows the client's close (`ServerEvent.peerClosed`) after the
server's close, once, and nothing else.

RFC 9110 7.8 and RFC 9112 6.3 item 2: after a 101, or a 2xx response to
CONNECT, the connection carries the new protocol or the tunnel; HTTP/1.1 on it
is over. The `close` event stands for that end too, so a client that hands the
connection over after a 101 meets `ClientStopOk`, and one that sends another
HTTP/1.1 request on it does not meet `ClientTraceOk`.
-/

namespace Http1Spec.Properties

set_option autoImplicit false

/-- `serverRun` (Witness.lean) ends with the server's close after a response
that carried "close"; then the client closes its side. -/
def serverStaged : List ServerEvent := serverRun ++ [.peerClosed]

theorem serverRun_close_mem : ServerEvent.close ∈ serverRun := by simp [serverRun]

theorem serverRun_no_peerClosed : ServerEvent.peerClosed ∉ serverRun := by simp [serverRun]

theorem serverRun_no_switch :
    ¬ ∃ i s c, ServerEvent.sendResponse i s c ∈ serverRun ∧ ServerEvent.switchesAt serverRun i s := by
  rintro ⟨i, s, c, hm, hs⟩
  simp only [serverRun, List.mem_cons, ServerEvent.sendResponse.injEq, reduceCtorEq, false_or,
    or_false, List.not_mem_nil] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hs with h | ⟨h, v, fs, hc⟩ <;>
    first
    | simp [serverRun, connect_ne_put, connect_ne_get] at hc
    | cases h

/-- Positive: the client's close after the server's close meets the rules, and
the run may stop there. -/
theorem serverStaged_stopOk : ServerStopOk strictChoices true (fun _ => false) serverStaged := by
  refine ⟨(serverTraceOk_snoc _ _ _ _ _).2 ⟨serverRun_traceOk, ?_⟩,
    fun h => h.1 (by simp [serverStaged, serverRun])⟩
  refine ⟨fun _ => ⟨rfl, serverRun_no_peerClosed⟩, fun h => absurd h serverRun_no_switch,
    fun _ _ _ he => (by cases he), fun _ _ _ _ he => (by cases he), fun _ he => (by cases he),
    fun _ he => (by cases he), fun _ => Or.inr rfl, fun _ _ => by simp⟩

/-- Negative: the client's close may come once. -/
theorem serverStaged_twice_refused :
    ¬ ServerTraceOk strictChoices true (fun _ => false) (serverStaged ++ [.peerClosed]) := by
  intro h
  have hs := ((serverTraceOk_snoc _ _ _ _ _).1 h).2
  exact (hs.1 (by simp [serverStaged, serverRun])).2 (by simp [serverStaged])

/-- Negative: after the server's close, no request is read: "The server MUST
NOT process any further requests received on that connection" (RFC 9112 9.6). -/
theorem serverRun_request_after_close_refused :
    ¬ ServerTraceOk strictChoices true (fun _ => false)
      (serverRun ++ [.recvRequest 2 (str "GET") http11 getCloseFields]) := by
  intro h
  have hs := ((serverTraceOk_snoc _ _ _ _ _).1 h).2
  cases (hs.1 serverRun_close_mem).1

/-- A client asks to upgrade, gets 101, and hands the connection over: the
hand-over is the end of HTTP/1.1 on the connection (`close`). -/
def clientSwitch : List ClientEvent :=
  [.sendRequest (str "GET") false, .recvResponse (str "GET") 101 http11 [] false, .close]

/-- Positive: the run meets the rules and may stop. -/
theorem clientSwitch_stopOk : ClientStopOk strictChoices false true clientSwitch := by
  refine ⟨?_, fun h => h.1 (by simp [clientSwitch])⟩
  have h0 : ClientTraceOk strictChoices false true [] := clientTraceOk_nil _ _ _
  have h1 := (clientTraceOk_snoc _ _ _ [] (.sendRequest (str "GET") false)).2 ⟨h0, by
    refine ⟨by simp, fun ⟨_, _, _, _, _, h, _⟩ => by simp at h, fun _ _ _ => ⟨by simp, by simp,
      by simp [sends], fun h => (by cases h)⟩, fun h => (by cases h), fun _ _ _ _ _ h => (by cases h),
      ?_⟩
    rintro ⟨pre, _, _, _, _, _, h, _⟩
    have := congrArg List.length h
    simp at this⟩
  have h2 := (clientTraceOk_snoc _ _ _ [.sendRequest (str "GET") false]
    (.recvResponse (str "GET") 101 http11 [] false)).2 ⟨h1, by
    refine ⟨by simp, fun ⟨_, _, _, _, _, h, _⟩ => by simp at h, fun _ _ h => (by cases h),
      fun h => (by cases h), fun m s v fs t h => ?_, ?_⟩
    · cases h
      simp [outstandingMethods]
    · rintro ⟨pre, _, _, _, _, _, h, _⟩
      have := congrArg List.getLast? h
      simp at this⟩
  exact (clientTraceOk_snoc _ _ _ _ .close).2 ⟨h2, by
    refine ⟨by simp, fun _ => rfl, fun _ _ h => (by cases h), fun h => (by cases h),
      fun _ _ _ _ _ h => (by cases h), fun _ => rfl⟩⟩

/-- Negative: after the 101, another HTTP/1.1 request is not sent on the
connection: "HTTP ends at closure or switch". -/
theorem clientSwitch_request_refused :
    ¬ ClientTraceOk strictChoices false true
      [.sendRequest (str "GET") false, .recvResponse (str "GET") 101 http11 [] false,
        .sendRequest (str "GET") false] := by
  intro h
  have hs := ((clientTraceOk_snoc _ _ _
    [.sendRequest (str "GET") false, .recvResponse (str "GET") 101 http11 [] false]
    (.sendRequest (str "GET") false)).1 h).2
  cases hs.2.1 ⟨str "GET", 101, http11, [], false, by simp, Or.inl rfl⟩

/-! ## The end of an empty content ends the duty to send 100 (Continue)

RFC 9110 10.1.1: "A server MAY omit sending a 100 (Continue) response if it
has already received some or all of the content for the corresponding request".
A chunked request whose content is empty has all of it once its last chunk is
in: `recvContent` is logged there. -/

/-- A PUT with chunked content that waits for 100 (Continue). -/
def putChunkedFields : List Field :=
  [hostA, ⟨str "Transfer-Encoding", str "chunked"⟩, ⟨str "Expect", str "100-continue"⟩]

theorem putChunked_expects : hasExpect100 putChunkedFields :=
  (Ref.hasExpect100B_iff putChunkedFields).mp (by decide)

theorem putChunked_framing :
    Framing strictChoices ⟨true, [], 0, putChunkedFields⟩ (.ok (.chunked [])) :=
  (Ref.framingF_iff _ _ _).mpr (by rfl)

theorem putChunked_continueDue :
    ServerEvent.continueDue strictChoices
      [.recvRequest 0 (str "PUT") http11 putChunkedFields, .process 0] 0 := by
  refine ⟨⟨str "PUT", http11, putChunkedFields, .chunked [], by simp, rfl, putChunked_expects,
    putChunked_framing, trivial⟩, by simp, by simp, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  rintro ⟨s, c, h, _⟩
  simp at h

/-- Positive: the empty content's end arrives before any 100; the server then
owes no 100 (Continue). -/
theorem putChunked_end_not_due :
    ¬ ServerEvent.continueDue strictChoices
      [.recvRequest 0 (str "PUT") http11 putChunkedFields, .process 0, .recvContent 0] 0 :=
  fun h => h.2.1 (by simp)

/-- Negative: without the end of its content, a server that stops there still
owes the 100 or a final response. -/
theorem putChunked_silent_refused :
    ¬ ServerStopOk strictChoices true (fun _ => false)
      [.recvRequest 0 (str "PUT") http11 putChunkedFields, .process 0] :=
  fun h => h.2 ⟨by simp, Or.inr (Or.inl ⟨0, putChunked_continueDue⟩)⟩

/-! ## The client may close before the server's close after a closing response

RFC 9112 9.6: "A server that sends a "close" connection option MUST initiate
closure of the connection (see below) after it sends the response containing
the "close" connection option"; RFC 9112 9.5: "A client, server, or proxy MAY
close the transport connection at any time." After a response that ends the
connection the server's next action is its close, and the client may close
first; the server still closes. -/

/-- A GET with "close", its response with "close", the client's close, then
the server's. -/
def serverPeerFirst : List ServerEvent :=
  [.recvRequest 0 (str "GET") http11 getCloseFields, .process 0, .finishProcessing 0,
   .sendResponse 0 200 true, .peerClosed, .close]

/-- Positive: the run meets the rules and may stop. -/
theorem serverPeerFirst_stopOk :
    ServerStopOk strictChoices true (fun _ => false) serverPeerFirst := by
  refine ⟨?_, fun h => h.1 (by simp [serverPeerFirst])⟩
  unfold ServerTraceOk
  rw [splits_iff]
  simp only [allSplits, serverPeerFirst, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals simp [ServerEvent.switchesAt, ServerEvent.switchedBefore, ServerEvent.answered,
    ServerEvent.processing, ServerEvent.methodOf, ServerEvent.reqCloses, ServerEvent.continueDue,
    ServerEvent.closesAfter, isInformational, isSuccessful, connect_ne_get]
  all_goals and_intros
  all_goals (try (intros; subst_vars; simp_all; done))

/-- Negative: the server that stops after the client's close without closing
still owes its close. -/
theorem serverPeerFirst_silent_refused :
    ¬ ServerStopOk strictChoices true (fun _ => false) (serverPeerFirst.take 5) :=
  fun h => h.2 ⟨by simp [serverPeerFirst], Or.inl ⟨0, 200, true, by simp [serverPeerFirst],
    Or.inl rfl⟩⟩

/-- Negative: after a response that ends the connection, the server does not
go on reading the request's content. -/
theorem serverClosing_content_refused :
    ¬ ServerTraceOk strictChoices true (fun _ => false)
      (serverPeerFirst.take 4 ++ [.recvContent 0]) := by
  intro h
  have hs := ((serverTraceOk_snoc _ _ _ _ _).1 h).2
  rcases hs.2.2.2.2.2.2.1 ⟨0, 200, true, by simp [serverPeerFirst], Or.inl rfl⟩ with h | h <;>
    cases h

end Http1Spec.Properties
