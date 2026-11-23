import Http1Properties.NeverStuck
import Http1Properties.PeerClose

/-! # The actions the RFC requires happen

Each theorem takes a run that may stop where it ends (`ServerStopOk`,
`ClientStopOk`, `LengthBodyStopOk`: the endpoint does not stop while it owes an
action, the fairness the RFC's duties assume) and shows the duty discharged.
Each comes with a run that meets its premises (`*_premise`).
-/

namespace Http1Spec.Properties

/-- A request stays owed an immediate answer until it gets a response or its
content arrives. -/
theorem continueDue_append {ch : Choices} {pre more : List ServerEvent} {i : Nat}
    (hd : ServerEvent.continueDue ch pre i)
    (hm : ∀ e ∈ more, e ≠ .recvContent i ∧ ∀ s c, e ≠ .sendResponse i s c) :
    ServerEvent.continueDue ch (pre ++ more) i := by
  obtain ⟨⟨m, v, fs, k, hr, h11, hx, hf, hc⟩, hnc, hn100, hna, hall⟩ := hd
  refine ⟨⟨m, v, fs, k, List.mem_append_left _ hr, h11, hx, hf, hc⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact hnc h
    · exact (hm _ h).1 rfl
  · intro c h
    rcases List.mem_append.mp h with h | h
    · exact hn100 c h
    · exact (hm _ h).2 100 c rfl
  · rintro ⟨s, c, h, _⟩
    rcases List.mem_append.mp h with h | h
    · exact hna ⟨s, c, h, by assumption⟩
    · exact (hm _ h).2 s c rfl
  · intro j hj
    obtain ⟨s, c, h, hi⟩ := hall j hj
    exact ⟨s, c, List.mem_append_left _ h, hi⟩

/-- RFC 9110 10.1.1: a request owed an immediate answer after the first `n`
events gets, at or after event `n`, a 100 (Continue) or a final response, or
its content arrives first ("A server MAY omit sending a 100 (Continue) response
if it has already received some or all of the content"), or the server closes
the connection. -/
theorem server_answers_continue {ch : Choices} {persistent : Bool} {safe : Bytes → Bool}
    {es : List ServerEvent} {n i : Nat} (h : ServerStopOk ch persistent safe es)
    (hd : ServerEvent.continueDue ch (es.take n) i) :
    ServerEvent.close ∈ es ∨ ∃ k, n ≤ k ∧
      ((∃ s c, es[k]? = some (.sendResponse i s c) ∧ (s = 100 ∨ isInformational s = false)) ∨
        es[k]? = some (.recvContent i)) := by
  by_cases hc : ServerEvent.close ∈ es
  · exact Or.inl hc
  right
  suffices key : ∀ d n, es.length - n = d → ServerEvent.continueDue ch (es.take n) i →
      ∃ k, n ≤ k ∧
        ((∃ s c, es[k]? = some (.sendResponse i s c) ∧ (s = 100 ∨ isInformational s = false)) ∨
          es[k]? = some (.recvContent i)) from key _ n rfl hd
  intro d
  induction d with
  | zero =>
    intro n hn hd
    have : es.take n = es := List.take_of_length_le (by omega)
    rw [this] at hd
    exact absurd ⟨hc, Or.inr (Or.inl ⟨i, hd⟩)⟩ h.2
  | succ d ih =>
    intro n hn hd
    have hlt : n < es.length := by omega
    have hd' : es.length - (n + 1) = d := by omega
    have hsplit : es = es.take n ++ es[n] :: es.drop (n + 1) := by simp
    have step := (h.1 _ _ _ hsplit).2.2.2.2.2.2.2 i hd
    have hget : es[n]? = some es[n] := List.getElem?_eq_getElem hlt
    have hmore : (es[n] ≠ .recvContent i ∧ ∀ s c, es[n] ≠ .sendResponse i s c) →
        ServerEvent.continueDue ch (es.take (n + 1)) i := by
      intro hne
      have : es.take (n + 1) = es.take n ++ [es[n]] := by simp
      rw [this]
      exact continueDue_append hd (by simpa using hne)
    have hnext : (es[n] ≠ .recvContent i ∧ ∀ s c, es[n] ≠ .sendResponse i s c) →
        ∃ k, n ≤ k ∧
          ((∃ s c, es[k]? = some (.sendResponse i s c) ∧ (s = 100 ∨ isInformational s = false)) ∨
            es[k]? = some (.recvContent i)) := by
      intro hne
      obtain ⟨k, hk, hr⟩ := ih (n + 1) hd' (hmore hne)
      exact ⟨k, Nat.le_of_succ_le hk, hr⟩
    have hmem : es[n] ∈ es := List.getElem_mem hlt
    rcases step with ⟨s, c, he, hs⟩ | he | he | he | ⟨j, m, v, fs, he⟩ | he | he
    · exact ⟨n, Nat.le_refl n, Or.inl ⟨s, c, by rw [hget, he], hs⟩⟩
    · exact hnext (by rw [he]; simp)
    · exact hnext (by rw [he]; simp)
    · exact ⟨n, Nat.le_refl n, Or.inr (by rw [hget, he])⟩
    · exact hnext (by rw [he]; simp)
    · rw [he] at hmem
      exact absurd hmem hc
    · exact hnext (by rw [he]; simp)

theorem server_answers_continue_premise :
    ServerStopOk strictChoices true (fun _ => false) serverRun ∧
      ServerEvent.continueDue strictChoices (serverRun.take 1) 0 :=
  ⟨serverRun_stopOk, put_continueDue⟩

/-- A response that ends the connection still ends it after more events. -/
theorem closesAfter_append {ch : Choices} {pre more : List ServerEvent} {i s : Nat} {c : Bool}
    (h : ServerEvent.closesAfter ch pre i s c) : ServerEvent.closesAfter ch (pre ++ more) i s c := by
  rcases h with h | ⟨hi, ⟨m, v, fs, hm, hc⟩ | ⟨m, v, fs, hm, hc⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨hi, Or.inl ⟨m, v, fs, List.mem_append_left _ hm, hc⟩⟩
  · exact Or.inr ⟨hi, Or.inr ⟨m, v, fs, List.mem_append_left _ hm, hc⟩⟩

/-- The first close in a list of events. -/
theorem first_close (q r : List ServerEvent) :
    ∃ q' r', q ++ .close :: r = q' ++ .close :: r' ∧ ServerEvent.close ∉ q' := by
  induction q with
  | nil => exact ⟨[], r, rfl, by simp⟩
  | cons x q ih =>
    by_cases hx : x = .close
    · subst hx
      exact ⟨[], q ++ .close :: r, rfl, by simp⟩
    · obtain ⟨q', r', h, hn⟩ := ih
      exact ⟨x :: q', r', by simp [h], by simp [hn, Ne.symm hx]⟩

/-- RFC 9112 9.6, 6.1, 9.3: after a response that ends the connection, the
server closes; before its close only the client's close of the connection may
come (RFC 9112 9.5). -/
theorem server_closes_after_response {ch : Choices} {persistent : Bool} {safe : Bytes → Bool}
    {es pre post : List ServerEvent} {i s : Nat} {c : Bool}
    (h : ServerStopOk ch persistent safe es) (hs : es = pre ++ .sendResponse i s c :: post)
    (hcl : ServerEvent.closesAfter ch pre i s c) :
    ∃ q r, post = q ++ .close :: r ∧ ∀ e ∈ q, e = .peerClosed := by
  have hpre : ServerEvent.close ∉ pre := fun hc =>
    nomatch ((h.1 pre _ post hs).1 hc).1
  have hmem : ServerEvent.close ∈ post := by
    refine Classical.byContradiction fun hno => ?_
    refine h.2 ⟨?_, Or.inl ⟨i, s, c, by simp [hs], ?_⟩⟩
    · simp [hs, hpre, hno]
    · rw [hs, show pre ++ ServerEvent.sendResponse i s c :: post =
        pre ++ (ServerEvent.sendResponse i s c :: post) from rfl]
      exact closesAfter_append hcl
  obtain ⟨q, r, hq, hnot⟩ : ∃ q r, post = q ++ .close :: r ∧ ServerEvent.close ∉ q := by
    obtain ⟨q, r, hq⟩ := List.append_of_mem hmem
    obtain ⟨q', r', h', hn⟩ := first_close q r
    exact ⟨q', r', hq.trans h', hn⟩
  refine ⟨q, r, hq, fun e he => ?_⟩
  obtain ⟨q1, q2, hq1⟩ := List.append_of_mem he
  have hsplit : es = (pre ++ ServerEvent.sendResponse i s c :: q1) ++ e :: (q2 ++ .close :: r) := by
    simp [hs, hq, hq1]
  rcases (h.1 _ _ _ hsplit).2.2.2.2.2.2.1
      ⟨i, s, c, by simp, by
        rw [show pre ++ ServerEvent.sendResponse i s c :: q1 =
          pre ++ (ServerEvent.sendResponse i s c :: q1) from rfl]
        exact closesAfter_append hcl⟩ with hc | hp
  · exact absurd (hc ▸ he) hnot
  · exact hp

theorem server_closes_after_response_premise :
    ServerStopOk strictChoices true (fun _ => false) serverRun ∧
      serverRun = serverRun.take 9 ++ .sendResponse 1 200 true :: [.close] :=
  ⟨serverRun_stopOk, rfl⟩

/-- RFC 9110 10.1.1: a request sent 100 (Continue) and processed gets a final
response, unless the connection is closed. -/
theorem server_final_after_continue {ch : Choices} {persistent : Bool} {safe : Bytes → Bool}
    {es : List ServerEvent} {i : Nat} {c : Bool} (h : ServerStopOk ch persistent safe es)
    (h100 : ServerEvent.sendResponse i 100 c ∈ es) (hf : ServerEvent.finishProcessing i ∈ es) :
    ServerEvent.answered es i ∨ ServerEvent.close ∈ es ∨ ServerEvent.peerClosed ∈ es := by
  refine Classical.byContradiction fun hn => ?_
  simp only [not_or] at hn
  exact h.2 ⟨hn.2.1, Or.inr (Or.inr ⟨i, c, h100, hf, hn.1, hn.2.2⟩)⟩

theorem server_final_after_continue_premise :
    ServerStopOk strictChoices true (fun _ => false) serverRun ∧
      ServerEvent.sendResponse 0 100 false ∈ serverRun ∧
      ServerEvent.finishProcessing 0 ∈ serverRun ∧
      ServerEvent.peerClosed ∉ serverRun :=
  ⟨serverRun_stopOk, by simp [serverRun], by simp [serverRun], by simp [serverRun]⟩

/-- RFC 9112 6.1, 9.3, 9.6: after a response after which the connection does
not persist, the client's next event is its close. -/
theorem client_closes_after_response {ch : Choices} {retry persistent : Bool}
    {es pre post : List ClientEvent} {m : Bytes} {s : Nat} {v : Version} {fs : List Field}
    {t : Bool} (h : ClientStopOk ch retry persistent es)
    (hs : es = pre ++ .recvResponse m s v fs t :: post)
    (he : responseClosesAfter ch s v fs t) : post.head? = some .close := by
  have hstep := h.1 pre _ post hs
  rcases (hstep.2.2.2.2.1 m s v fs t rfl).2 he with h' | rfl
  · exact h'
  · exfalso
    refine h.2 ⟨?_, pre, m, s, v, fs, t, hs, Or.inl he⟩
    rw [hs]
    simpa using hstep.1

/-- RFC 9112 9.6: a client that sent "close" closes after the final response
to that request. -/
theorem client_closes_after_own_close {ch : Choices} {retry persistent : Bool}
    {es pre post : List ClientEvent} {m m' : Bytes} {s : Nat} {v : Version} {fs : List Field}
    {t : Bool} (h : ClientStopOk ch retry persistent es)
    (hs : es = pre ++ .recvResponse m' s v fs t :: post)
    (hm : ClientEvent.sendRequest m true ∈ pre) (hi : isInformational s = false)
    (hn : sends pre = finals pre + 1) : post.head? = some .close := by
  have hstep := h.1 pre _ post hs
  rcases hstep.2.2.2.2.2 m m' s v fs t hm rfl hi hn with h' | rfl
  · exact h'
  · exfalso
    refine h.2 ⟨?_, pre, m', s, v, fs, t, hs, Or.inr ⟨⟨m, hm⟩, hi, hn⟩⟩
    rw [hs]
    simpa using hstep.1

theorem client_closes_premise :
    ClientStopOk strictChoices false true clientRun ∧
      clientRun = clientRun.take 4 ++
        .recvResponse (str "GET") 200 http11 respCloseFields false :: [.close] ∧
      responseClosesAfter strictChoices 200 http11 respCloseFields false ∧
      ClientEvent.sendRequest (str "GET") true ∈ clientRun.take 4 ∧
      sends (clientRun.take 4) = finals (clientRun.take 4) + 1 :=
  ⟨clientRun_stopOk, rfl, Or.inr (Or.inl respClose_closes), by simp [clientRun],
    by simp [clientRun, sends, finals, isInformational]⟩

/-- RFC 9112 6.3 item 6: when the sender closes or the recipient times out
before the declared octets have arrived, the recipient records the message as
incomplete and then closes. -/
theorem lengthBody_incomplete_then_close {n : Nat} {es q r : List LengthBodyEvent}
    {x : LengthBodyEvent} (h : LengthBodyStopOk n es) (hs : es = q ++ x :: r)
    (hx : x = .senderClosed ∨ x = .timedOut) (hq : LengthBodyEvent.complete ∉ q)
    (hlt : LengthBodyEvent.received q < n) : ∃ rest, r = .incomplete :: .close :: rest := by
  match r, hs with
  | [], hs => exact absurd ⟨q, x, [], hs, hx, hq, hlt, Or.inl rfl⟩ h.2
  | [a], hs =>
    have ha := (h.1.2 (q ++ [x]) a [] (by simp [hs])).2 q x [] rfl hx hq hlt
    have : a = .incomplete := ha.1 rfl
    subst this
    exact absurd ⟨q, x, [.incomplete], hs, hx, hq, hlt, Or.inr rfl⟩ h.2
  | a :: b :: rest, hs =>
    have ha := (h.1.2 (q ++ [x]) a (b :: rest) (by simp [hs])).2 q x [] rfl hx hq hlt
    have hb := (h.1.2 (q ++ [x, a]) b rest (by simp [hs])).2 q x [a] rfl hx hq hlt
    have h1 : a = .incomplete := ha.1 rfl
    have h2 : b = .close := (hb.2 (by simp)).2
    subst h1 h2
    exact ⟨rest, rfl⟩

theorem lengthBody_premise :
    LengthBodyStopOk 5 lengthShort ∧
      lengthShort = [.declared 5, .octets 2] ++ .senderClosed :: [.incomplete, .close] ∧
      LengthBodyEvent.complete ∉ [LengthBodyEvent.declared 5, .octets 2] ∧
      LengthBodyEvent.received [.declared 5, .octets 2] < 5 :=
  ⟨lengthShort_stopOk, rfl, by simp, by simp [LengthBodyEvent.received]⟩

end Http1Spec.Properties
