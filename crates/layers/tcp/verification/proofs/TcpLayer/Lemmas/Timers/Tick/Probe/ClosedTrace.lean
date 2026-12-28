import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.CloseRfc.EndpointTraceUntimedAndNoPendingAppendTimerClose
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Rfc
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredReads

/-! # The log of a closed window's probes that reach R2

`probeCloseEntries`: when the probes of a closed window reach R2 without an answer (RFC 9293
section 3.8.6.1 with section 3.8.3), the tick advises IP, reports R1 when that is new, and
closes the connection in answer to the expiry. `window_close_entries_ok`: the log stays
correct and owes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersAuxRfc
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickCloseLog (CloseEntry)
open TcpLayerTopTimersTickCloseR2Rfc (deferredRtoOrigin_snoc_metadata)
open TcpLayerRetransmitTimeout (since r2Due r2Limit zeroWindow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {M Bf Rn : Type}

/-- What R1 adds to the log at `t`: the advice to IP, and its report when `fresh`. -/
def r1Entries (t : Nat) (fresh : Bool) : List (Entry M) :=
  .negativeAdvice t :: (if fresh then [.report t .excessiveRetransmission] else [])

/-- What a tick logs when the probes' timer closes the row at R2. -/
def probeCloseEntries (t : Nat) (fresh : Bool) : List (Entry M) :=
  r1Entries t fresh ++ timerCloseEntries t .probeR2

theorem r1Entries_plain {t : Nat} {fresh : Bool} {e : Entry M} (member : e ∈ r1Entries t fresh) :
    e = .negativeAdvice t ∨ e = .report t .excessiveRetransmission := by
  cases fresh <;> simp [r1Entries] at member <;> tauto

theorem r1Entries_timerOnly {t : Nat} {fresh : Bool} {e : Entry M}
    (member : e ∈ r1Entries t fresh) : TimerOnly e := by
  rcases r1Entries_plain member with rfl | rfl <;> trivial

theorem probeCloseEntries_close (t : Nat) (fresh : Bool) :
    ∀ e ∈ probeCloseEntries t fresh, CloseEntry t e := by
  intro e member
  rcases List.mem_append.mp member with first | last
  · rcases r1Entries_plain first with rfl | rfl <;> simp [CloseEntry]
  · simp only [timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with rfl | rfl | rfl <;> simp [CloseEntry]

theorem proj_probeCloseEntries (t : Nat) (fresh : Bool) :
    proj (probeCloseEntries (M := M) t fresh) = [.closed t .timeout] := by
  cases fresh <;> rfl

theorem r1Entries_inTime {p : RtoProfile} {a : Agreed} {tr : List (Entry M)} {t : Nat} (fresh : Bool)
    (old : TcpLayerExpiryInTime.ExpiryInTime p a tr t) :
    TcpLayerExpiryInTime.ExpiryInTime p a (tr ++ r1Entries t fresh) t := by
  have step {q : List (Entry M)} {e : Entry M} (timer : TimerOnly e) (other : ∀ t, e ≠ .timerExpired t)
      (inTime : TcpLayerExpiryInTime.ExpiryInTime p a q t) :
      TcpLayerExpiryInTime.ExpiryInTime p a (q ++ [e]) t :=
    inTime.snoc (TimerOnly.nonWire timer) (proj_append_timerOnly q _ fun _ one => List.mem_singleton.mp one ▸ timer)
      (deferredRtoOrigin_snoc_metadata a q e (TimerOnly.nonWire timer) (by rintro _ _ _ rfl; exact timer)
        (by rintro _ _ rfl; exact timer)) other (by rintro _ _ rfl; exact timer)
  have advised := step (e := .negativeAdvice t) trivial nofun old
  cases fresh with
  | false => exact advised
  | true => simpa [r1Entries] using step (e := .report t .excessiveRetransmission) trivial nofun advised

/-- The row's R2 at an expiry is the log's R2 at that expiry. -/
theorem probeR2_of_row {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry M)} {now el : U64}
    (stall : ProbeStall row a tr) (closed : zeroWindow row = true) (idle : row.send.max = row.send.una)
    (setting : r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) =
      if row.settings.r2_ms = seq.FAR then none
      else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val))
    (elapsed : seq.sub0 now (since row) = ok el) (began : (since row).val ≤ now.val)
    (reached : r2Due row el = true) :
    windowProbesAnswered a tr = false ∧ 3 ≤ (windowProbes a tr).2.1 ∧
      ∃ f, (windowProbes a tr).2.2 = some f ∧ f + row.settings.r2_ms.val ≤ now.val ∧
        (windowThresholds tcpEndpointConfig tr).2 =
          some (.timeoutsAndElapsed 4 row.settings.r2_ms.val) := by
  have acked : row.incarnation.send.una ≠ row.incarnation.send.iss := by
    intro same
    simp [zeroWindow, same] at closed
  have limit : r2Limit row = row.settings.r2_ms := by
    unfold r2Limit
    rw [ite_eq_right acked]
  have r1v : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  unfold r2Due at reached
  simp only [limit, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, ge_iff_le,
    UScalar.lt_equiv, UScalar.le_equiv, r1v, Bool.not_eq_true] at reached
  obtain ⟨⟨⟨⟨finite, four⟩, limitFinite⟩, late⟩, -⟩ := reached
  have since_ := stall.since closed
  rw [ite_eq_right fun far => by rw [far] at finite; exact Nat.lt_irrefl _ finite] at since_
  have started : (windowProbes a tr).2.2.isSome = true := by rw [since_]; rfl
  have counts := (stall.counted closed idle).1
  rw [ite_eq_left started] at counts
  have elv := TcpEffect.sub0_val elapsed
  refine ⟨windowProbesAnswered_of_some started, by omega, _, since_, ?_, ?_⟩
  · omega
  · change r2AboveR1 _ _ = _
    rw [setting, ite_eq_right]
    intro same
    rw [same] at limitFinite
    exact Nat.lt_irrefl _ limitFinite

/-- The log of a closing row whose probes reached R2 at `t`, at a timeout of their timer or of the retransmission
timer that counts while the layer below has put something off. -/
theorem window_close_entries_ok {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (fresh : Bool) {kind : TimerCloseKind}
    (why : kind = .probeR2 ∧ probePutOff a tr = false ∨ kind = .windowR2 ∧ probePutOff a tr = true ∧
      relistens a (proj tr) = false ∧ EchoesWaited tcpEndpointConfig a tr t ∧
      TcpLayerExpiryInTime.ExpiryInTime tcpEndpointConfig.rto a tr t)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a tr reopened
      staleOffer handedOff cookie)
    (pending : NoPendingEndpointObligations tcpEndpointConfig a tr reopened (cookie := cookie))
    (times : ∀ y ∈ tr, y.time ≤ t)
    (noAbort : tr.any Entry.abortCall = false)
    (valid : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.closed t .timeout]))
    (notExpired : userTimeoutExpiredAt a tr t = false)
    (waits : windowWaits a tr = true) (unanswered : windowProbesAnswered a tr = false)
    (three : 3 ≤ (windowProbes a tr).2.1) {f r2 : Nat}
    (first : (windowProbes a tr).2.2 = some f) (late : f + r2 ≤ t)
    (threshold : (windowThresholds tcpEndpointConfig tr).2 =
      some (.timeoutsAndElapsed 4 r2)) :
    EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a
      (tr ++ (r1Entries t fresh ++ timerCloseEntries t kind)) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations tcpEndpointConfig a
      (tr ++ (r1Entries t fresh ++ timerCloseEntries t kind)) reopened (cookie := cookie) ∧
    RetransmittedOnExpiry a (tr ++ (r1Entries t fresh ++ timerCloseEntries t kind)) ∧
    ActiveOpenSentOk net a (tr ++ (r1Entries t fresh ++ timerCloseEntries t kind)) := by
  have quiet : ∀ b, ∀ e ∈ (r1Entries t b : List (Entry M)), TimerOnly e :=
    fun _ _ member => r1Entries_timerOnly member
  have sameProj : ∀ b, proj (tr ++ r1Entries t b) = proj tr :=
    fun b => proj_append_timerOnly tr _ (quiet b)
  have sameProbes : ∀ b, windowProbes a (tr ++ r1Entries t b) = windowProbes a tr := by
    intro b
    cases b with
    | false => exact windowProbes_snoc a tr (.negativeAdvice t)
    | true =>
      rw [show r1Entries t true = [.negativeAdvice t] ++ [.report t .excessiveRetransmission] from rfl,
        ← List.append_assoc, windowProbes_snoc, windowProbes_snoc]
  have advice : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a
        (tr ++ r1Entries t false) reopened staleOffer handedOff cookie ∧
      NoPendingEndpointObligations tcpEndpointConfig a (tr ++ r1Entries t false) reopened cookie ∧
      NotInRxOrLossReaction (tr ++ r1Entries t false) :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm tcpEndpointConfig a tr
      reopened t .negativeAdvice trace pending times (fun h => by cases h)
      (by
        have same := sameProj false
        change ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ r1Entries t false))
        rw [same]; exact trace.2.2.2.2.1) trivial trivial
  have timed : ∀ b, ∀ y ∈ tr ++ r1Entries t b, y.time ≤ t := by
    intro b y member
    rcases List.mem_append.mp member with old | new
    · exact times y old
    · rcases r1Entries_plain new with rfl | rfl <;> exact Nat.le_refl _
  have before : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a
        (tr ++ r1Entries t fresh) reopened staleOffer handedOff cookie ∧
      NoPendingEndpointObligations tcpEndpointConfig a (tr ++ r1Entries t fresh) reopened
        cookie := by
    cases fresh with
    | false => exact ⟨advice.1, advice.2.1⟩
    | true =>
      have split_ : tr ++ r1Entries t true =
          (tr ++ r1Entries t false) ++ [.report t .excessiveRetransmission] := by
        simp [r1Entries]
      have reported := endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm
        tcpEndpointConfig a (tr ++ r1Entries t false) reopened t .reportR1 advice.1 advice.2.1
        (timed false) (fun _ => advice.2.2)
        (by
          change ValidTraceUntimed cfgOf secret net tolPpm a
            (proj ((tr ++ r1Entries t false) ++ [.report t .excessiveRetransmission]))
          rw [← split_, sameProj]; exact trace.2.2.2.2.1)
        (Or.inr ⟨by rw [windowWaits_append_timerOnly _ _ _ (quiet false)]; exact waits,
          by rw [windowProbesAnswered_append_timerOnly _ _ _ (quiet false)]; exact unanswered,
          by
            change decide (3 ≤ (windowProbes a (tr ++ r1Entries t false)).2.1) = true
            rw [sameProbes]; exact decide_eq_true three⟩) trivial
      rw [split_]
      exact ⟨reported.1, reported.2.1⟩
  have kept : userTimeoutExpiredAt a (tr ++ r1Entries t fresh) t = false :=
    userTimeoutExpiredAt_append_timerOnly a tr _ (quiet fresh) t
      (.inr fun e member => by rcases r1Entries_plain member with rfl | rfl <;> nofun) notExpired
  have putOff : probePutOff a (tr ++ r1Entries t fresh) = probePutOff a tr :=
    probePutOff_append_timerOnly a tr _ (quiet fresh)
  have reached {e : Entry M} (is : Expiry a tr t e) :
      WindowR2Reached tcpEndpointConfig a (tr ++ r1Entries t fresh) t e := by
    have timer : ∀ e' ∈ [e], TimerOnly e' := fun e' member => by
      rw [List.mem_singleton.mp member]
      rcases is with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> trivial
    refine ⟨.timeoutsAndElapsed 4 r2, ?_, ?_, ?_, ?_⟩
    · rw [windowWaits_append_timerOnly _ _ _ timer, windowWaits_append_timerOnly _ _ _ (quiet fresh)]
      exact waits
    · rw [windowProbesAnswered_append_timerOnly _ _ _ timer, windowProbesAnswered_append_timerOnly _ _ _ (quiet fresh)]
      exact unanswered
    · rw [← threshold]
      unfold windowThresholds r2Now settingsNow
      rw [List.append_assoc, Settings.read_append]
      rcases is with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases fresh <;> rfl
    · have reads := windowProbes_expiry a (tr ++ r1Entries t fresh) (t := t) (e := e) (by rwa [Expiry, putOff])
      rw [sameProbes, first] at reads
      simp only [Option.isSome_some, ↓reduceIte] at reads
      simp only [windowProbesReached, reads, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, late⟩
  have cond : TimerCloseCond tcpEndpointConfig a (tr ++ r1Entries t fresh) t kind := by
    rcases why with ⟨rfl, counts⟩ | ⟨rfl, counts, stays, echoes, inTime⟩
    · exact ⟨kept, putOff.trans counts, reached (.inl ⟨rfl, counts⟩)⟩
    · refine ⟨kept, by rw [sameProj]; exact stays, echoes.append (fun x m member => ?_) (fun i x m seen => ?_),
        r1Entries_inTime fresh inTime, putOff.trans counts, reached (.inr ⟨rfl, counts⟩)⟩
      · rcases r1Entries_plain member with same | same <;> cases same
      · exact TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ a tr (.negativeAdvice t) _ rfl
          (List.getElem?_eq_some_iff.mp seen).1
  have cause : timerCloseCause kind = .timeout := by rcases why with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨closed, owes, -, -, -, answered, opened⟩ :=
    endpointTraceUntimed_and_noPending_append_timer_close cfgOf secret net tolPpm tcpEndpointConfig
      a (tr ++ r1Entries t fresh) reopened t kind before.1 before.2 (timed fresh)
      (by
        rw [List.any_append, noAbort, Bool.false_or]
        cases fresh <;> rfl)
      (by rw [proj_timerCloseEntries, sameProj, cause]; exact valid) cond
  rw [← List.append_assoc]
  exact ⟨closed, owes, answered, opened⟩

end TcpLayerTopTimersTickProbe
