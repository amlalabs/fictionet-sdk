import TcpProtoSpec.Endpoint.RetryThresholds

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.8.4, verbatim:

  It is extremely important to remember that ACK segments that contain
  no data are not reliably transmitted by TCP.  Consequently, if a
  keep-alive mechanism is implemented it MUST NOT interpret failure to
  respond to any specific probe as a dead connection (MUST-29).
-/

/-- The number of keep-alives sent since the last processed segment received
(RFC 9293 §3.8.4 MUST-26: only processed data/ACK segments reset keep-alive
liveness; rejected/dropped segments do not). -/
def keepAlivesUnanswered (a : Agreed) (tr : List (Entry Message)) : Nat :=
  (prefixes tr).foldl (fun n pe => match pe.2 with
    | .sent x _ =>
      if keepAliveForm (sndState a (proj pe.1)) x.seg && !isWindowProbe a pe.1 x.seg then n + 1 else n
    | .received r _ => if r.d.action == .process then 0 else n
    | _ => n) 0

/-- The time of the most recent unanswered keep-alive probe since the last
processed segment received, if any (RFC 9293 §3.8.4, MUST-26, MUST-29). -/
def lastKeepAliveTime (a : Agreed) (tr : List (Entry Message)) : Option Nat :=
  (prefixes tr).foldl (fun t pe => match pe.2 with
    | .sent x _ =>
      if keepAliveForm (sndState a (proj pe.1)) x.seg && !isWindowProbe a pe.1 x.seg then some x.t else t
    | .received r _ => if r.d.action == .process then none else t
    | _ => t) none

/- RFC 9293 §3.8.3, verbatim:

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.
-/

/- RFC 9293 §3.8.3, verbatim:

  However, the values of R1 and R2 may be different for SYN and data
  segments.  In particular, R2 for a SYN segment MUST be set large
  enough to provide retransmission of the segment for at least 3
  minutes (MUST-23).  The application can close the connection (i.e.,
  give up on the open attempt) sooner, of course.
-/

/- RFC 9293 §3.9.1.1, verbatim:

  The timeout, if present, permits the caller to set up a timeout for
  all data submitted to TCP.  If data is not successfully delivered to
  the destination within the timeout period, the TCP endpoint will
  abort the connection.  The present global default is five minutes.
-/

/- RFC 9293 §3.8.4, verbatim:

  It is extremely important to remember that ACK segments that contain
  no data are not reliably transmitted by TCP.  Consequently, if a
  keep-alive mechanism is implemented it MUST NOT interpret failure to
  respond to any specific probe as a dead connection (MUST-29).
-/

/- RFC 9293 §3.8.6.1, verbatim:

  A TCP implementation MAY keep its offered receive window closed
  indefinitely (MAY-8).  As long as the receiving TCP peer continues to
  send acknowledgments in response to the probe segments, the sending
  TCP peer MUST allow the connection to stay open (MUST-37).  This
  enables TCP to function in scenarios such as the "printer ran out of
  paper" situation described in Section 4.2.2.17 of [19].  The behavior
  is subject to the implementation's resource management concerns, as
  noted in [41].
-/

/-- The connection is deleted for a timeout (`CloseCause.timeout`) only for
one of the reasons the RFC gives.

* R2 (§3.8.3 (c)), in the response to the expiry of the timer with R2
  reached (`inResponse`), not while zero-window probes are answered
  (MUST-37). For a SYN: "R2 for a SYN segment
  MUST be set large enough to provide retransmission of the segment for at
  least 3 minutes (MUST-23)." The SYN age starts when TCP hands the
  segment to the lower layer.
* The user timeout (§3.9.1.1): "If data is not successfully delivered to
  the destination within the timeout period, the TCP endpoint will abort
  the connection"; §3.8.3: "The application can close the connection (i.e.,
  give up on the open attempt) sooner, of course." A segment that the layer below
  put off is not delivered either; its time runs from when it was handed down.
  While the peer's window is closed it runs from the first probe that the peer
  has not answered (MUST-37).
* Keep-alives (§3.8.4): with nothing outstanding and keep-alives on; "if a
  keep-alive mechanism is implemented it MUST NOT interpret failure to
  respond to any specific probe as a dead connection (MUST-29)", so at least
  two probes went unanswered.

The user-timeout disjunct uses `rtoStallSince`, as R2 does, so partial-ACK progress
resets the user-timeout stall clock. A listener's half-open connection (`relistens`)
closes for the user timeout only after at least one retransmission timeout
(`0 < retransmissionTimeouts`; see `DEVIATIONS.md`). -/
def TimeoutCloseOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t c, (c = .timeout ∨ c = .toListenTimeout) → tr[i]? = some (.wire (.closed t c)) →
    let p := proj (tr.take i)
    (∃ j te y r2, inResponse tr j i = true ∧ tr[j]? = some (.timerExpired te) ∧
      let q := tr.take (j + 1)
      probesAnswered a (proj q) = false ∧ earliestRtoPosition a q = some y ∧
        (thresholds cfg a q y).2 = some r2 ∧ reached a q y te r2 = true ∧
        (awaitingSynAck a (proj q) = true → ∀ f,
          ordinaryRtoStallSince a q y = some f → f + 180000 ≤ t)) ∨
    (c = .timeout ∧ ∃ j te r2, inResponse tr j i = true ∧ tr[j]? = some (.probeExpired te) ∧
      let q := tr.take (j + 1)
      windowWaits a q = true ∧ windowProbesAnswered a q = false ∧
        (windowThresholds cfg q).2 = some r2 ∧ windowProbesReached a q te r2 = true) ∨
    (c = .timeout ∧ probesAnswered a p = false ∧
      ∃ ms y f, userTimeoutNow (tr.take i) = some ms ∧ earliestRtoPosition a (tr.take i) = some y ∧
        (relistens a p = false ∨ 0 < retransmissionTimeouts a (tr.take i) y) ∧
        rtoStallSince a (tr.take i) y = some f ∧ f + ms ≤ t) ∨
    (c = .timeout ∧ windowWaits a (tr.take i) = true ∧ windowProbesAnswered a (tr.take i) = false ∧
      ∃ ms f, userTimeoutNow (tr.take i) = some ms ∧
        (windowProbes a (tr.take i)).2.2 = some f ∧ f + ms ≤ t) ∨
    (c = .timeout ∧ earliestOutstanding a p = none ∧ windowWaits a (tr.take i) = false ∧
      (keepAliveNow cfg (tr.take i)).1 = true ∧
      2 ≤ keepAlivesUnanswered a (tr.take i) ∧
      ∀ tk, lastKeepAliveTime a (tr.take i) = some tk →
        (tk : Rat) + (rtoAfter cfg.rto a (tr.take i)).rto ≤ (t : Rat))

/-- An expired orphan deadline deletes the row without reporting to the released name. -/
def orphanCloseEntries {M : Type} (t : Nat) : List (Entry M) :=
  [.orphanTimerExpired t, .wire (.closed t .orphanExpired)]

/-- The orphan FIN-WAIT-2 timer starts at application release or at entry
into FIN-WAIT-2, whichever is later. The delay uses the setting at release
and the retransmission interval at arming. -/
def OrphanDeadlineAt (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (k j n releaseTime : Nat) (entry : Entry Message) (deadline : Nat) : Prop :=
  j < k ∧ tr[j]? = some (.user releaseTime .release) ∧
  n < k ∧ tr[n]? = some entry ∧
  finWait2 a (proj (tr.take n)) = false ∧
  (∀ m, n < m → m ≤ k →
    finWait2 a (proj (tr.take m)) = true ∧ ended (proj (tr.take m)) = false) ∧
  let anchor := max releaseTime entry.time
  let beforeExpiry := tr.take k
  anchor + (settingsNow cfg (tr.take j)).finTimeoutMs ≤ deadline ∧
  (anchor : Rat) + (7 / 2 : Rat) * rtoAtReaction cfg.rto a beforeExpiry (max j n) ≤ (deadline : Rat)

def OrphanCloseAt (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (i t : Nat) : Prop :=
    ∃ k j n releaseTime entry,
      inResponse tr k i = true ∧ tr[k]? = some (.orphanTimerExpired t) ∧
      OrphanDeadlineAt cfg a tr k j n releaseTime entry t

private theorem OrphanDeadlineAt.append {cfg : EndpointConfig} {a : Agreed}
    {tr more : List (Entry Message)} {k j n releaseTime deadline : Nat} {entry : Entry Message}
    (armed : OrphanDeadlineAt cfg a tr k j n releaseTime entry deadline)
    (prefixBound : k ≤ tr.length) : OrphanDeadlineAt cfg a (tr ++ more) k j n releaseTime entry deadline := by
  obtain ⟨hj, released, hn, entered, beforeEntry, stays, setting, rto⟩ := armed
  have take : ∀ p ≤ k, (tr ++ more).take p = tr.take p :=
    fun _ bound => List.take_append_of_le_length (bound.trans prefixBound)
  refine ⟨hj, by rwa [List.getElem?_append_left (lt_of_lt_of_le hj prefixBound)],
    hn, by rwa [List.getElem?_append_left (lt_of_lt_of_le hn prefixBound)],
    by rwa [take n (Nat.le_of_lt hn)], fun m fromEntry untilExpiry => ?_, ?_, ?_⟩
  · rw [take m untilExpiry]
    exact stays m fromEntry untilExpiry
  · rwa [take j (Nat.le_of_lt hj)]
  · rwa [take k (Nat.le_refl _)]

/-- A live interval keeps its original deadline when later entries preserve its arming RTO. -/
theorem OrphanDeadlineAt.extend {cfg : EndpointConfig} {a : Agreed}
    {tr more : List (Entry Message)} {j n releaseTime deadline : Nat} {entry : Entry Message}
    (armed : OrphanDeadlineAt cfg a tr tr.length j n releaseTime entry deadline)
    (waiting : ∀ m, tr.length < m → m ≤ (tr ++ more).length →
      finWait2 a (proj ((tr ++ more).take m)) = true ∧ ended (proj ((tr ++ more).take m)) = false)
    (rto : rtoAtReaction cfg.rto a (tr ++ more) (max j n) ≤ rtoAtReaction cfg.rto a tr (max j n)) :
    OrphanDeadlineAt cfg a (tr ++ more) (tr ++ more).length j n releaseTime entry deadline := by
  obtain ⟨hj, released, hn, entered, before, stays, setting, floor⟩ :=
    armed.append (more := more) (Nat.le_refl _)
  have length : tr.length ≤ (tr ++ more).length := by simp
  refine ⟨hj.trans_le length, released, hn.trans_le length, entered, before, ?_, setting, ?_⟩
  · intro m fromEntry untilNow
    by_cases original : m ≤ tr.length
    · exact stays m fromEntry original
    · exact waiting m (Nat.lt_of_not_ge original) untilNow
  · rw [List.take_length]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at floor
    linarith only [rto, floor]

/-- Once the programmed deadline is reached, record the expiry immediately before deletion. -/
theorem OrphanCloseAt.of_deadline {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)}
    {j n releaseTime deadline t : Nat} {entry : Entry Message}
    (armed : OrphanDeadlineAt cfg a tr tr.length j n releaseTime entry deadline)
    (elapsed : deadline ≤ t) : OrphanCloseAt cfg a (tr ++ orphanCloseEntries t) (tr.length + 1) t := by
  have extended := OrphanDeadlineAt.append (more := orphanCloseEntries t) armed (Nat.le_refl _)
  obtain ⟨hj, released, hn, entered, beforeEntry, stays, setting, rto⟩ := extended
  have marker : (tr ++ orphanCloseEntries t)[tr.length]? = some (.orphanTimerExpired t) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp [orphanCloseEntries]
  exact ⟨tr.length, j, n, releaseTime, entry, inResponse_next _ _, marker,
    hj, released, hn, entered, beforeEntry, stays,
    setting.trans elapsed, rto.trans (Rat.natCast_le_natCast.mpr elapsed)⟩

def OrphanCloseOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t, tr[i]? = some (.wire (.closed t .orphanExpired)) → OrphanCloseAt cfg a tr i t

/-- Changing the negotiated options preserves expiry if it preserves the reads used to arm it. -/
theorem OrphanCloseOk.of_same_reads {cfg : EndpointConfig} {a a' : Agreed}
    {tr : List (Entry Message)} (ok : OrphanCloseOk cfg a tr)
    (state : ∀ n, finWait2 a (proj (tr.take n)) = finWait2 a' (proj (tr.take n)))
    (rto : ∀ k j, rtoAtReaction cfg.rto a (tr.take k) j = rtoAtReaction cfg.rto a' (tr.take k) j) :
    OrphanCloseOk cfg a' tr := by
  intro i t closed
  obtain ⟨k, j, n, at_, entry, reacts, marker, hj, release, hn, entered, before, stays, setting, delay⟩ :=
    ok i t closed
  refine ⟨k, j, n, at_, entry, reacts, marker, hj, release, hn, entered, ?_, ?_, setting, ?_⟩
  · rwa [← state n]
  · intro m after beforeExpiry
    rw [← state m]
    exact stays m after beforeExpiry
  · rw [← rto]
    exact delay

/-- Later entries extend the trace without changing the history of any
orphan expiry already in it. -/
theorem OrphanCloseOk.append_of_new {cfg : EndpointConfig} {a : Agreed}
    {tr more : List (Entry Message)} (ok : OrphanCloseOk cfg a tr)
    (newExpiry : ∀ i t, tr.length ≤ i → (tr ++ more)[i]? = some (.wire (.closed t .orphanExpired)) →
      OrphanCloseAt cfg a (tr ++ more) i t) :
    OrphanCloseOk cfg a (tr ++ more) := by
  intro i t closed
  by_cases before : i < tr.length
  · rw [List.getElem?_append_left before] at closed
    obtain ⟨k, j, n, releaseTime, entry, reaction, expires, armed⟩ := ok i t closed
    have hk := Nat.lt_trans (lt_of_inResponse reaction) before
    exact ⟨k, j, n, releaseTime, entry,
      by rwa [inResponse_append _ _ _ _ (Nat.le_of_lt before)],
      by rwa [List.getElem?_append_left hk], armed.append (Nat.le_of_lt hk)⟩
  · exact newExpiry i t (by omega) closed

theorem OrphanCloseOk.append {cfg : EndpointConfig} {a : Agreed} {tr more : List (Entry Message)}
    (ok : OrphanCloseOk cfg a tr)
    (noExpiry : ∀ t, Entry.wire (.closed t .orphanExpired) ∉ more) :
    OrphanCloseOk cfg a (tr ++ more) := by
  apply ok.append_of_new
  intro i t after closed
  rw [List.getElem?_append_right after] at closed
  exact (noExpiry t (List.mem_of_getElem? closed)).elim

theorem OrphanCloseOk.append_expiry {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {t : Nat} (ok : OrphanCloseOk cfg a tr)
    (expired : OrphanCloseAt cfg a (tr ++ orphanCloseEntries t) (tr.length + 1) t) :
    OrphanCloseOk cfg a (tr ++ orphanCloseEntries t) := by
  apply ok.append_of_new
  intro i stamp after closed
  have bound := (List.getElem?_eq_some_iff.1 closed).1
  simp only [List.length_append, orphanCloseEntries, List.length_cons, List.length_nil] at bound
  rw [List.getElem?_append_right after] at closed
  rcases (show i - tr.length = 0 ∨ i - tr.length = 1 by omega) with first | last
  · simp [orphanCloseEntries, first] at closed
  · have atClose : i = tr.length + 1 := by omega
    obtain rfl : stamp = t := by simpa [orphanCloseEntries, last] using closed.symm
    exact atClose.symm ▸ expired

/-- The adjacent expiry marker fixes the prefix whose FIN-WAIT-2 state authorizes deletion. -/
theorem OrphanCloseAt.finWait2_before_expiry {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {t : Nat}
    (expired : OrphanCloseAt cfg a (tr ++ orphanCloseEntries t) (tr.length + 1) t) :
    finWait2 a (proj tr) = true := by
  obtain ⟨k, _, n, _, _, response, _, _, _, entered, _, _, stays, _⟩ := expired
  have before := lt_of_inResponse response
  have atExpiry : k = tr.length := by
    by_contra different
    have earlier : k < tr.length := by omega
    have marker : (tr ++ orphanCloseEntries t)[tr.length]? = some (.orphanTimerExpired t) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [orphanCloseEntries]
    unfold inResponse at response
    simp only [Bool.and_eq_true, List.all_eq_true] at response
    have seen := response.2 tr.length (List.mem_range.mpr (by omega))
    simp [marker, Entry.input, Nat.not_le_of_lt earlier] at seen
  subst k
  have settled := (stays tr.length entered (Nat.le_refl _)).1
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at settled
  exact settled

theorem OrphanCloseOk.snoc {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} (ok : OrphanCloseOk cfg a tr)
    (noExpiry : ∀ t, e ≠ .wire (.closed t .orphanExpired)) :
    OrphanCloseOk cfg a (tr ++ [e]) :=
  ok.append fun t mem => noExpiry t (List.mem_singleton.mp mem).symm

end TcpProtoSpec
