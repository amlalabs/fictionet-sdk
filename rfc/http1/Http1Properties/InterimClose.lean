import Http1Properties.Witness

/-! # An interim response does not end the current response

RFC 9112 9.3 closes the connection "after the current response" when the most
recently received message is HTTP/1.0 without "keep-alive". An interim (1xx)
response comes "prior to completing the requested action and sending a final
response" (RFC 9110 15.2), and a client "MUST be able to parse one or more 1xx
responses received prior to a final response": the close comes after the final
response (`responseClosesAfter`).

* Positive: a client reads `HTTP/1.0 100` without "keep-alive", then the final
  response, and may stop (`clientInterim10_stopOk`). The interim response is one
  after which `responseEnds` holds (`interim10_ends`) and after which the client
  does not close (`interim10_no_close`).
* Negative, the rule's requirement on a final response: after a final
  `HTTP/1.0 200` without "keep-alive" the next event is the close
  (`clientFinal10_reads_on_refused`), and the client may not stop without it
  (`clientFinal10_silent_refused`).
* Negative, the interim responses the client still closes after: one that
  carries "close" (RFC 9112 9.6; `clientInterimClose_reads_on_refused`).
-/

namespace Http1Spec.Properties

theorem http10_alone_not_persists : ¬ persists strictChoices http10 [] := by
  rintro ⟨-, h | ⟨-, h, -⟩⟩
  · exact absurd h (by decide)
  · exact no_connection_option _ (by decide) h

/-- RFC 9112 9.3: the connection does not persist after an HTTP/1.0 message
without "keep-alive". -/
theorem interim10_ends : responseEnds strictChoices http10 [] false :=
  Or.inr (Or.inl http10_alone_not_persists)

/-- RFC 9110 15.2: the client does not close after reading it as an interim
response. -/
theorem interim10_no_close : ¬ responseClosesAfter strictChoices 100 http10 [] false := by
  rintro (h | h | h | h)
  · cases h
  · exact no_connection_option _ (by decide) h
  · rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · cases h
    · exact absurd h (by decide)
  · exact absurd h.1 (by decide)

/-- A PUT; `HTTP/1.0 100` without "keep-alive"; the final response. -/
def clientInterim10 : List ClientEvent :=
  [.sendRequest (str "PUT") false, .recvResponse (str "PUT") 100 http10 [] false,
   .recvResponse (str "PUT") 200 http11 respEmptyFields false]

theorem clientInterim10_traceOk : ClientTraceOk strictChoices false true clientInterim10 := by
  unfold ClientTraceOk
  rw [splits_iff]
  simp only [allSplits, clientInterim10, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, trivial⟩
  all_goals simp [outstandingMethods, finals, sends, isInformational, isSuccessful]
  · intros; subst_vars; exact ⟨rfl, fun h => interim10_no_close h⟩
  · intros; subst_vars; rfl

/-- The client reads the final response after the HTTP/1.0 interim response and
owes no close. -/
theorem clientInterim10_stopOk : ClientStopOk strictChoices false true clientInterim10 := by
  refine ⟨clientInterim10_traceOk, ?_⟩
  rintro ⟨-, pre, m, s, v, fs, t, hs, h⟩
  have hl := congrArg List.getLast? hs
  simp [clientInterim10] at hl
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
  have hpre : pre = [.sendRequest (str "PUT") false,
      .recvResponse (str "PUT") 100 http10 [] false] := by
    have := congrArg List.dropLast hs
    simpa [clientInterim10] using this.symm
  subst hpre
  rcases h with h | ⟨⟨m', hm⟩, -⟩
  · exact respEmpty_keeps h.ends
  · simp at hm

/-- A final `HTTP/1.0 200` without "keep-alive" to the first of two pipelined
requests, and the client reads on. -/
def clientFinal10ReadsOn : List ClientEvent :=
  [.sendRequest (str "GET") false, .sendRequest (str "GET") false,
   .recvResponse (str "GET") 200 http10 [] false,
   .recvResponse (str "GET") 200 http11 respEmptyFields false]

theorem final10_closes : responseClosesAfter strictChoices 200 http10 [] false :=
  Or.inr (Or.inr (Or.inr ⟨by decide, http10_alone_not_persists⟩))

/-- RFC 9112 9.3: "The connection will close after the current response". -/
theorem clientFinal10_reads_on_refused :
    ¬ ClientTraceOk strictChoices false true clientFinal10ReadsOn := by
  intro h
  have step := (h [.sendRequest (str "GET") false, .sendRequest (str "GET") false]
    (.recvResponse (str "GET") 200 http10 [] false)
    [.recvResponse (str "GET") 200 http11 respEmptyFields false] rfl).2.2.2.2.1
    (str "GET") 200 http10 [] false rfl
  rcases step.2 final10_closes with h' | h' <;> simp at h'

/-- The same final response, and the client stops without closing. -/
def clientFinal10Silent : List ClientEvent :=
  [.sendRequest (str "GET") false, .recvResponse (str "GET") 200 http10 [] false]

theorem clientFinal10_silent_refused :
    ¬ ClientStopOk strictChoices false true clientFinal10Silent :=
  fun h => h.2 ⟨by simp [clientFinal10Silent], [.sendRequest (str "GET") false], str "GET", 200,
    http10, [], false, rfl, Or.inl final10_closes⟩

/-- An interim response that carries "close", and the client reads on. -/
def clientInterimCloseReadsOn : List ClientEvent :=
  [.sendRequest (str "PUT") false, .recvResponse (str "PUT") 100 http11 respCloseFields false,
   .recvResponse (str "PUT") 200 http11 respEmptyFields false]

/-- RFC 9112 9.6: "close the connection after reading the response message
containing the "close" connection option". -/
theorem clientInterimClose_reads_on_refused :
    ¬ ClientTraceOk strictChoices false true clientInterimCloseReadsOn := by
  intro h
  have step := (h [.sendRequest (str "PUT") false]
    (.recvResponse (str "PUT") 100 http11 respCloseFields false)
    [.recvResponse (str "PUT") 200 http11 respEmptyFields false] rfl).2.2.2.2.1
    (str "PUT") 100 http11 respCloseFields false rfl
  rcases step.2 (Or.inr (Or.inl respClose_closes)) with h' | h' <;> simp at h'

end Http1Spec.Properties
