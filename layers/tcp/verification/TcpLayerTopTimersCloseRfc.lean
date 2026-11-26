import TcpProtoSpec.Endpoint
import TcpLayerTopDataRfc
import TcpLayerTopHandshakeReclaim
import TcpLayerTopTimersUserTimeout

/-! # Phase 4 pure-RFC timer-close lemmas (`TcpLayerTopTimersCloseRfc`)

Pure `TcpProtoSpec` preservation lemmas for all four timer-driven closure bursts
produced by `Conn::tick` (`time_wait_due`, `idle_due` user timeout, `idle_due`
keep-alive timeout, and `retransmit_timeout` R2 close):

* `validTraceUntimed_snoc_closed`: general `ValidTraceUntimed` preservation for
  appending `.closed t c` (`c = .timeWaitDone` or `.timeout`).
* `endpointTraceUntimed_and_noPending_append_timer_close`: unified preservation of
  `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and all `closed_inc_ended`
  finishing properties (`ended = true`, `owedReplies = []`, `pendingAbort = false`,
  `RetransmittedOnExpiry`, `ActiveOpenSentOk`) across all four timer-close bursts.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc rxs_snoc_closed txs_snoc_closed
  sndState_snoc_closed receiveState_snoc_closed owedReplies_snoc_closed ended_snoc_closed
  pendingAbort_snoc_closed bytesSent_snoc_closed ourSyns_snoc_closed acksSpent_snoc_closed
  timesOk_snoc agreedOk_snoc_closed agreedOk_of_validTraceUntimed)
open TcpLayerTopTimersUserTimeout (inResponse_append_of_lt inResponse_append_next
  inResponse_append_step2 userTimeoutExpiredAt_snoc_nonTxRx)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersCloseRfc

/-! ## 1. General `ValidTraceUntimed` preservation for `p ++ [.closed t c]` -/

theorem validTraceUntimed_snoc_closed {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hla : lastAck a p = true → ourFinAcked a p = true → c = .finished)
    (htw : timeWait a p = true → twAnchor a p + 2 * mslMs ≤ t → c = .timeWaitDone)
    (hclose : CloseOk a p t c) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closed t c]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_closed]; exact hCap cap hc
  · exact timesOk_snoc p (.closed t c) hTimes ht
  · intro hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hany
    have hfn : bytesSent (p ++ [.closed t c]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_closed p t c t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_closed] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [List.take_append_of_le_length hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.closed t c]).take n = p ++ [Event.closed t c] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_closed, rxs_snoc_closed]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · intro pe hpe
      rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨agreedOk_snoc_closed _ _ p t c a hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpa]),
        fun h1 h2 => ⟨t, by rw [hla h1 h2]⟩,
        fun h1 h2 => ⟨t, by rw [htw h1 h2]⟩,
        hclose⟩

/-! ## 2. Append helpers for non-reaction-headed bursts -/

private theorem reactionEnd_append_of_head_nonReaction {M : Type}
    (tr : List (Entry M)) (e0 : Entry M) (rest : List (Entry M))
    (hnr : e0.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ e0 :: rest) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  have hle : j + 1 ≤ tr.length := hj
  rw [List.drop_append_of_le_length hle]
  have htw : ∀ (xs : List (Entry M)),
      (xs ++ e0 :: rest).takeWhile Entry.isReaction = xs.takeWhile Entry.isReaction := by
    intro xs; induction xs with
    | nil => simp [List.takeWhile, hnr]
    | cons x xs ih =>
      simp only [List.cons_append, List.takeWhile]
      cases hx : x.isReaction
      · rfl
      · simp [ih]
  rw [htw]

private theorem reactionEnd_le_length_local {M : Type} (tr : List (Entry M)) {j : Nat}
    (hj : j < tr.length) : reactionEnd tr j ≤ tr.length := by
  unfold reactionEnd; dsimp only
  have hle : ∀ (xs : List (Entry M)), (xs.takeWhile Entry.isReaction).length ≤ xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.takeWhile]
      cases x.isReaction
      · simp
      · simp only [List.length_cons]; omega
  have h1 := hle (tr.drop (j + 1))
  simp only [List.length_drop] at h1
  omega

private theorem rtoAtReaction_append_of_head_nonReaction {M : Type}
    (p : RtoProfile) (a : Agreed) (tr : List (Entry M)) (e0 : Entry M) (rest : List (Entry M))
    (hnr : e0.isReaction = false) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction p a (tr ++ e0 :: rest) j = rtoAtReaction p a tr j := by
  unfold rtoAtReaction
  rw [reactionEnd_append_of_head_nonReaction tr e0 rest hnr hj]
  rw [List.take_append_of_le_length (reactionEnd_le_length_local tr hj)]

private theorem range_filter_append_none (n m : Nat) (p : Nat → Bool)
    (h : ∀ k, n ≤ k → k < n + m → p k = false) :
    (List.range (n + m)).filter p = (List.range n).filter p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : n + (m + 1) = (n + m) + 1 := by omega
    rw [hadd, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
      h (n + m) (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ih (fun k h1 h2 => h k h1 (by omega))

private theorem maxSmssInRange_append_lt {M : Type}
    (tr es : List (Entry M)) {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ es) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  simp only [List.length_append]
  rw [range_filter_append_none tr.length es.length _ (fun k h1 _ => by simp; omega)]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
  rw [List.getElem?_append_left hklt]

private theorem prefixesAux_append {α : Type} (acc xs ys : List α) :
    prefixesAux acc (xs ++ ys) = prefixesAux acc xs ++ prefixesAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixesAux, List.cons_append]
    rw [ih (acc ++ [x])]
    simp [List.append_assoc]

private theorem prefixes_append {α : Type} (xs ys : List α) :
    prefixes (xs ++ ys) = prefixes xs ++ prefixesAux xs ys := by
  simpa [prefixes] using prefixesAux_append [] xs ys

private theorem mem_prefixesAux_snd {α : Type} {acc ys : List α} {pe : List α × α}
    (h : pe ∈ prefixesAux acc ys) : pe.2 ∈ ys := by
  induction ys generalizing acc with
  | nil => cases h
  | cons y ys ih =>
    simp only [prefixesAux, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih h')

private theorem forall_prefixes_append {M : Type} {P : List (Entry M) × Entry M → Prop}
    {tr es : List (Entry M)}
    (h1 : ∀ pe ∈ prefixes tr, P pe)
    (h2 : ∀ pre e, e ∈ es → P (pre, e)) :
    ∀ pe ∈ prefixes (tr ++ es), P pe := by
  intro pe hpe
  rw [prefixes_append, List.mem_append] at hpe
  rcases hpe with h | h
  · exact h1 pe h
  · exact h2 pe.1 pe.2 (mem_prefixesAux_snd h)

private theorem lt_of_getElem?_append_ne {α : Type} {xs ys : List α} {k : Nat} {a : α}
    (h : (xs ++ ys)[k]? = some a) (hne : ∀ y ∈ ys, y ≠ a) : k < xs.length := by
  by_contra hge
  have hle : xs.length ≤ k := Nat.not_lt.mp hge
  rw [List.getElem?_append_right hle] at h
  exact hne a (List.mem_of_getElem? h) rfl

/-! ## 3. The four timer-close bursts -/

/-- The four timer-driven closure bursts emitted by `Conn::tick`. -/
inductive TimerCloseKind where
  /-- `time_wait_due`: `[.wire (.closed t .timeWaitDone), .report t .closedNormally]`. -/
  | timeWaitDone
  /-- `idle_due` user timeout: `[.wire (.closed t .timeout), .report t .userTimeout]`. -/
  | idleUserTimeout
  /-- `idle_due` keep-alive timeout: `[.wire (.closed t .timeout), .report t .aborted]`. -/
  | idleKeepAlive
  /-- `retransmit_timeout` R2 close: `[.timerExpired t, .wire (.closed t .timeout), .report t .aborted]`. -/
  | r2Timeout
  /-- `retransmit_timeout` R2 passive/reopened SYN-RECEIVED return:
  `[.timerExpired t, .wire (.closed t .toListenTimeout)]`. -/
  | r2ToListen
deriving DecidableEq

/-- The entry list appended by a `TimerCloseKind` at time `t`. -/
def timerCloseEntries {M : Type} (t : Nat) : TimerCloseKind → List (Entry M)
  | .timeWaitDone => [.wire (.closed t .timeWaitDone), .report t .closedNormally]
  | .idleUserTimeout => [.wire (.closed t .timeout), .report t .userTimeout]
  | .idleKeepAlive => [.wire (.closed t .timeout), .report t .aborted]
  | .r2Timeout => [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]
  | .r2ToListen => [.timerExpired t, .wire (.closed t .toListenTimeout)]

/-- The `CloseCause` carried by the `.wire (.closed t _)` entry of a `TimerCloseKind`. -/
def timerCloseCause : TimerCloseKind → CloseCause
  | .timeWaitDone => .timeWaitDone
  | .idleUserTimeout => .timeout
  | .idleKeepAlive => .timeout
  | .r2Timeout => .timeout
  | .r2ToListen => .toListenTimeout

theorem proj_timerCloseEntries {M : Type} (tr : List (Entry M)) (t : Nat) (kind : TimerCloseKind) :
    proj (tr ++ timerCloseEntries t kind) = proj tr ++ [.closed t (timerCloseCause kind)] := by
  rw [TcpLayerTopDataRfc.proj_append]
  cases kind <;> rfl

/-- Specific justification side conditions for each `TimerCloseKind` at `(tr, t)`. -/
def TimerCloseCond {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) : TimerCloseKind → Prop
  | .timeWaitDone => True
  | .idleUserTimeout =>
      userTimeoutExpiredAt a tr t = true
  | .idleKeepAlive =>
      earliestOutstanding a (proj tr) = none ∧
      (keepAliveNow cfg tr).1 = true ∧
      2 ≤ keepAlivesUnanswered a (proj tr) ∧
      ∀ tk, lastKeepAliveTime a (proj tr) = some tk →
        (tk : Rat) + (rtoAfter cfg.rto a tr).rto ≤ (t : Rat)
  | .r2Timeout =>
      userTimeoutExpiredAt a tr t = false ∧
      (∃ y r2,
        probesAnswered a (proj tr) = false ∧
        earliestOutstanding a (proj tr) = some y ∧
        (thresholds cfg a tr y).2 = some r2 ∧
        r2ReachedAtTimeout a tr y t r2 = true ∧
        (awaitingSynAck a (proj tr) = true → ∀ f, (transmissions a tr y).2 = some f → f + 180000 ≤ t)) ∧
      (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow a (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True)) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat))
  | .r2ToListen =>
      (userTimeoutExpiredAt a tr t = false ∧
      (∃ y r2,
        probesAnswered a (proj tr) = false ∧
        earliestOutstanding a (proj tr) = some y ∧
        (thresholds cfg a tr y).2 = some r2 ∧
        r2ReachedAtTimeout a tr y t r2 = true ∧
        (awaitingSynAck a (proj tr) = true → ∀ f, (transmissions a tr y).2 = some f → f + 180000 ≤ t)) ∧
      (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow a (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True)) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat))) ∧
      phase a (proj tr) = .synReceived ∧
      passiveOpen (proj tr) = true

private theorem timerClose_proj_take_r2 {M : Type} (tr : List (Entry M)) (t : Nat) :
    (tr ++ timerCloseEntries t .r2Timeout).take (tr.length + 1) = tr ++ [Entry.timerExpired t] := by
  simp only [timerCloseEntries]
  have hsplit : tr ++ [Entry.timerExpired t, Entry.wire (.closed t .timeout), Entry.report t .aborted] =
      (tr ++ [Entry.timerExpired t]) ++ [Entry.wire (.closed t .timeout), Entry.report t .aborted] := by
    simp [List.append_assoc]
  have hlen : (tr ++ [Entry.timerExpired t]).length = tr.length + 1 := by simp
  rw [hsplit, List.take_append_of_le_length (by omega), ← hlen, List.take_length]

private theorem timerClose_proj_take_r2ToListen {M : Type} (tr : List (Entry M)) (t : Nat) :
    (tr ++ timerCloseEntries t .r2ToListen).take (tr.length + 1) = tr ++ [Entry.timerExpired t] := by
  simp only [timerCloseEntries]
  have hsplit : tr ++ [Entry.timerExpired t, Entry.wire (.closed t .toListenTimeout)] =
      (tr ++ [Entry.timerExpired t]) ++ [Entry.wire (.closed t .toListenTimeout)] := by
    simp [List.append_assoc]
  have hlen : (tr ++ [Entry.timerExpired t]).length = tr.length + 1 := by simp
  rw [hsplit, List.take_append_of_le_length (by omega), ← hlen, List.take_length]

private theorem snoc_timerExpired_proj {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [Entry.timerExpired t]) = proj tr := by
  rw [TcpLayerTopDataRfc.proj_append]
  have : proj ([Entry.timerExpired t] : List (Entry M)) = [] := rfl
  rw [this, List.append_nil]

private theorem snoc_timerExpired_r2Now {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    r2Now cfg (tr ++ [Entry.timerExpired t]) = r2Now cfg tr := by
  unfold r2Now lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]

private theorem snoc_timerExpired_thresholds {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    thresholds cfg a (tr ++ [Entry.timerExpired t]) y = thresholds cfg a tr y := by
  unfold thresholds
  rw [snoc_timerExpired_proj, snoc_timerExpired_r2Now]

private theorem prefixes_snoc_local {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  simpa [prefixes, prefixesAux] using prefixesAux_append [] xs [e]

private theorem snoc_timerExpired_transmissions {M : Type} (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    transmissions a (tr ++ [Entry.timerExpired t]) y = transmissions a tr y := by
  unfold transmissions
  rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [snoc_timerExpired_proj, hout]
  simp

private theorem snoc_timerExpired_probeTransmissions {M : Type} (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [Entry.timerExpired t]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [snoc_timerExpired_proj, hout]
  simp

private theorem snoc_timerExpired_reached {M : Type} (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32) (th : Threshold)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    reached a (tr ++ [Entry.timerExpired t]) y t th = r2ReachedAtTimeout a tr y t th := by
  induction th with
  | count n =>
    unfold r2ReachedAtTimeout reached effectiveTransmissions
    rw [snoc_timerExpired_proj, snoc_timerExpired_probeTransmissions a tr t y hout,
      snoc_timerExpired_transmissions a tr t y hout]
  | elapsed ms => exact reached_elapsed_snoc_timeout a tr y t ms hout
  | timeouts _ | timeoutsAndElapsed _ _ => rfl
  | both b c ihb ihc => rw [reached_both, ihb, ihc]; rfl

private theorem outstanding_of_earliest {a : Agreed} {p : List Event} {y : UInt32}
    (hy : earliestOutstanding a p = some y) :
    outstanding (sndState a p) y = true := by
  unfold earliestOutstanding at hy; dsimp only at hy
  split at hy
  · rename_i hcond
    obtain rfl := Option.some.inj hy
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    unfold outstanding; rw [hcond.1, Bool.true_and]
    unfold inRange32
    have hlt : (sndState a p).una.toNat < 2 ^ 32 := (sndState a p).una.toNat_lt
    have hdist : SerialArithmetic.distance SerialArithmetic.tcpBits
        (sndState a p).una.toNat (sndState a p).una.toNat = some 0 := by
      simp [SerialArithmetic.distance, SerialArithmetic.tcpBits, SerialArithmetic.modulus,
        SerialArithmetic.half, SerialArithmetic.Valid]; omega
    rw [hdist]; simp only [Option.any_some, decide_eq_true_eq]
    by_contra hle
    have h0 : ((sndState a p).nxt - (sndState a p).una).toNat = 0 := by omega
    have hsub0 : (sndState a p).nxt - (sndState a p).una = 0 := UInt32.ext h0
    have heq : (sndState a p).una = (sndState a p).nxt := by
      have := congrArg (· + (sndState a p).una) hsub0
      simpa using this.symm
    exact hcond.2 heq
  · cases hy

/-! ## 4. Unified preservation theorem for all four timer-close bursts -/

/-- Unified pure-RFC preservation for all four `TimerCloseKind` bursts:
proves `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and every
`closed_inc_ended` finishing invariant on `tr ++ timerCloseEntries t kind`. -/
theorem endpointTraceUntimed_and_noPending_append_timer_close
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (kind : TimerCloseKind)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hno_abort : tr.any Entry.abortCall = false)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ timerCloseEntries t kind)))
    (hcond : TimerCloseCond cfg a tr t kind) :
    let tr' := tr ++ timerCloseEntries t kind
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened ∧
    NoPendingEndpointObligations cfg a tr' reopened ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧
    ActiveOpenSentOk net a tr' := by
  let es : List (Entry M) := timerCloseEntries t kind
  let tr' : List (Entry M) := tr ++ es
  have hhead : ∃ e0 rest, es = e0 :: rest ∧ e0.isReaction = false := by
    cases kind
    · exact ⟨.wire (.closed t .timeWaitDone), [.report t .closedNormally], rfl, rfl⟩
    · exact ⟨.wire (.closed t .timeout), [.report t .userTimeout], rfl, rfl⟩
    · exact ⟨.wire (.closed t .timeout), [.report t .aborted], rfl, rfl⟩
    · exact ⟨.timerExpired t, [.wire (.closed t .timeout), .report t .aborted], rfl, rfl⟩
    · exact ⟨.timerExpired t, [.wire (.closed t .toListenTimeout)], rfl, rfl⟩
  obtain ⟨e0, erest, hes_cons, he0_nr⟩ := hhead
  have hre_eq : ∀ {j : Nat}, j < tr.length → reactionEnd tr' j = reactionEnd tr j := fun {j} hj => by
    change reactionEnd (tr ++ es) j = reactionEnd tr j
    rw [hes_cons]
    exact reactionEnd_append_of_head_nonReaction tr e0 erest he0_nr hj
  have hrto_re_eq : ∀ {j : Nat}, j < tr.length → rtoAtReaction cfg.rto a tr' j = rtoAtReaction cfg.rto a tr j := fun {j} hj => by
    change rtoAtReaction cfg.rto a (tr ++ es) j = rtoAtReaction cfg.rto a tr j
    rw [hes_cons]
    exact rtoAtReaction_append_of_head_nonReaction cfg.rto a tr e0 erest he0_nr hj
  have hes_time : ∀ x ∈ es, x.time = t := by
    intro x hx; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> rfl)
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    change txs (proj (tr ++ timerCloseEntries t kind)) = _
    rw [proj_timerCloseEntries, txs_snoc_closed]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    change rxs (proj (tr ++ timerCloseEntries t kind)) = _
    rw [proj_timerCloseEntries, rxs_snoc_closed]
  have hended' : ended (proj tr') = true := by
    change ended (proj (tr ++ timerCloseEntries t kind)) = true
    rw [proj_timerCloseEntries]
    exact ended_snoc_closed (proj tr) t (timerCloseCause kind)
  have howed' : owedReplies a (proj tr') = [] := by
    change owedReplies a (proj (tr ++ timerCloseEntries t kind)) = []
    rw [proj_timerCloseEntries]
    exact owedReplies_snoc_closed a (proj tr) t (timerCloseCause kind)
  have hpa' : pendingAbort a (proj tr') = false := by
    change pendingAbort a (proj (tr ++ timerCloseEntries t kind)) = false
    rw [proj_timerCloseEntries]
    exact pendingAbort_snoc_closed a (proj tr) t (timerCloseCause kind)
  have hne_sent : ∀ y ∈ es, ∀ x m, y ≠ .sent x m := by
    intro y hy x m; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_recv : ∀ y ∈ es, ∀ x m, y ≠ .received x m := by
    intro y hy x m; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_user : ∀ y ∈ es, ∀ t0 c, y ≠ .user t0 c := by
    intro y hy t0 c; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_ref : ∀ y ∈ es, ∀ t0 c er, y ≠ .refused t0 c er := by
    intro y hy t0 c er; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_rtt : ∀ y ∈ es, ∀ t0 r, y ≠ .rtt t0 r := by
    intro y hy t0 r; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_cong : ∀ y ∈ es, ∀ t0 c, y ≠ .congestion t0 c := by
    intro y hy t0 c; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_cwnd : ∀ y ∈ es, ∀ t0, y ≠ .wire (.cwndReduced t0) := by
    intro y hy t0; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_icmp : ∀ y ∈ es, ∀ t0 ie, y ≠ .icmp t0 ie := by
    intro y hy t0 ie; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_loss : ∀ y ∈ es, ∀ t0 x, y ≠ .lossDetected t0 x := by
    intro y hy t0 x; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_cl_ab : ∀ y ∈ es, ∀ t0, y ≠ .wire (.closed t0 .abort) := by
    intro y hy t0; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  have hne_cl_uc : ∀ y ∈ es, ∀ t0, y ≠ .wire (.closed t0 .userClose) := by
    intro y hy t0; cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp)
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  have hlen_le : tr.length < (tr ++ timerCloseEntries t kind).length := by
    cases kind <;> simp [timerCloseEntries]
  refine ⟨?_, ?_, hended', howed', hpa',
    (fun _ _ _ _ _ => Or.inr (Or.inr hended')),
    (fun _ _ _ _ _ _ _ => Or.inr hended')⟩
  -- Part 1: EndpointTraceUntimed
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hShape x h
      · cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> trivial)
    -- EntryTimesOk
    · intro i j hij x y hx hy
      by_cases hjlt : j < tr.length
      · rw [List.getElem?_append_left (by omega)] at hx
        rw [List.getElem?_append_left hjlt] at hy
        exact hTimes i j hij x y hx hy
      · rw [List.getElem?_append_right (Nat.not_lt.mp hjlt)] at hy
        have hyt : y.time = t := hes_time y (List.mem_of_getElem? hy)
        rw [hyt]
        by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hx
          exact ht x (List.mem_of_getElem? hx)
        · rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hx
          rw [hes_time x (List.mem_of_getElem? hx)]
    -- RttClearOk, RetransmitTimingOk
    · exact forall_prefixes_append hRttClear (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    · exact forall_prefixes_append hRetxTim (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_append_ne hj (fun y hy => hne_sent y hy x m)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hne hsack
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hlt
      rw [List.take_append_of_le_length (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [List.getElem?_append_left (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_append_ne hk (fun y hy => hne_rtt y hy tk r)
      rw [List.getElem?_append_left hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [List.take_append_of_le_length (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, i, s, n, hij, hi, hr, htsm⟩
      · exact Or.inl ⟨i, s, n, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], hr,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · exact Or.inr ⟨by rwa [List.take_append_of_le_length (by omega)], i, s, n, hij,
          by rwa [List.getElem?_append_left (by omega)], hr, htsm⟩
    -- RttPerRttOk
    · intro i j s n x m hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_append_ne hj (fun y hy => hne_recv y hy x m)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr es i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [hre_eq hjlt], tk, r, by rwa [List.getElem?_append_left hklt]⟩
    -- R1Ok
    · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw z n)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss1
      rw [List.take_append_of_le_length (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [List.getElem?_append_left (by omega)])
            (by rwa [List.take_append_of_le_length (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [List.getElem?_append_left (by omega)]⟩, fun hron => ?_⟩
      rw [List.take_append_of_le_length (by omega)] at hron
      obtain ⟨k2, t2, h2s, h2r, hk2⟩ := hrep hron
      have hk2lt : k2 < tr.length := by have := h2s.1; omega
      refine ⟨k2, t2, ⟨h2s.1, ?_, ?_⟩,
        by rw [List.take_append_of_le_length (by omega : k2 ≤ tr.length)]; exact h2r,
        by rwa [List.getElem?_append_left hk2lt]⟩
      · intro l hkl hlj
        rw [List.take_append_of_le_length (by omega : l ≤ tr.length),
          List.take_append_of_le_length (by omega : j ≤ tr.length)]
        exact h2s.2.1 l hkl hlj
      · intro l r m' hkl hlj hl ha hp
        rw [List.getElem?_append_left (by omega)] at hl
        rw [List.take_append_of_le_length (by omega : l ≤ tr.length),
          List.take_append_of_le_length (by omega : l + 1 ≤ tr.length)]
        exact h2s.2.2 l r m' hkl hlj hl ha hp
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw z n)
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
          have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
          obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
          rcases hk with hk | ⟨hp, hpo, hk⟩
          · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt],
              Or.inl (by rwa [List.getElem?_append_left hklt])⟩
          · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            refine ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], Or.inr ⟨?_, ?_, ?_⟩⟩
            · rw [List.take_append_of_le_length (by omega)]; exact hp
            · rw [List.take_append_of_le_length (by omega)]; exact hpo
            · rwa [List.getElem?_append_left hklt]
        · cases kind with
          | timeWaitDone | idleUserTimeout | idleKeepAlive =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hm := List.mem_of_getElem? hi
            simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h <;> cases h
          | r2Timeout =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries] at hi
                | succ d' =>
                  cases d' with
                  | zero => simp [es, timerCloseEntries] at hi
                  | succ _ => simp [es, timerCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            refine ⟨tr.length + 1, t, inResponse_append_next tr _ _ _, Or.inl ?_⟩
            rw [List.getElem?_append_right (by omega)]; simp [es, timerCloseEntries]
          | r2ToListen =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
            refine ⟨tr.length + 1, t, inResponse_append_next tr _ _ _,
              Or.inr ⟨hcond.2.1, hcond.2.2, ?_⟩⟩
            rw [List.getElem?_append_right (by omega)]; simp [es, timerCloseEntries]
    -- TimeoutCloseOk
    · intro i ti c hc hi
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)]
        rcases hTimClose i ti c hc hi with
          ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
        · have hjlt : j < i := lt_of_inResponse hir
          left
          refine ⟨j, te, y, r2, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], ?_⟩
          rw [List.take_append_of_le_length (by omega)]
          exact ⟨hpa, heo, hr2, hreach, hsyn⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · cases kind with
        | timeWaitDone =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h
          · cases h; rcases hc with h1 | h1 <;> cases h1
          · cases h
        | idleUserTimeout =>
          exact TcpLayerTopTimersUserTimeout.timeoutCloseOk_append_userTimeout hTimClose hcond
            (fun e he _ _ _ => by simp at he; subst he; intro h; cases h) i ti c hc hi
        | idleKeepAlive =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length := by omega
          subst hieq
          simp only [es, timerCloseEntries, List.getElem?_cons_zero, Option.some.injEq,
            Entry.wire.injEq, Event.closed.injEq, Nat.sub_self] at hi
          obtain ⟨rfl, rfl⟩ := hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          exact Or.inr (Or.inr ⟨rfl, hcond⟩)
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ d' =>
                cases d' with
                | zero => simp [es, timerCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq
          rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
          obtain ⟨rfl, _⟩ := hi
          obtain ⟨_, ⟨y, r2, hpa, heo, hr2, hreach, hsyn⟩, _⟩ := hcond
          have hout : outstanding (sndState a (proj tr)) y = true := outstanding_of_earliest heo
          left
          refine ⟨tr.length, t, y, r2, inResponse_append_next tr _ _ _,
            by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [es, timerCloseEntries], ?_⟩
          have htk : tr'.take (tr.length + 1) = tr ++ [Entry.timerExpired t] :=
            timerClose_proj_take_r2 tr t
          dsimp only
          rw [htk, snoc_timerExpired_proj, snoc_timerExpired_thresholds,
            snoc_timerExpired_reached a tr t y r2 hout,
            snoc_timerExpired_transmissions a tr t y hout]
          exact ⟨hpa, heo, hr2, hreach, hsyn⟩
        | r2ToListen =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq
          rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
          obtain ⟨rfl, _⟩ := hi
          obtain ⟨⟨_, ⟨y, r2, hpa, heo, hr2, hreach, hsyn⟩, _⟩, _, _⟩ := hcond
          have hout : outstanding (sndState a (proj tr)) y = true := outstanding_of_earliest heo
          left
          refine ⟨tr.length, t, y, r2, inResponse_append_next tr _ _ _,
            by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [es, timerCloseEntries], ?_⟩
          have htk : tr'.take (tr.length + 1) = tr ++ [Entry.timerExpired t] :=
            timerClose_proj_take_r2ToListen tr t
          dsimp only
          rw [htk, snoc_timerExpired_proj, snoc_timerExpired_thresholds,
            snoc_timerExpired_reached a tr t y r2 hout,
            snoc_timerExpired_transmissions a tr t y hout]
          exact ⟨hpa, heo, hr2, hreach, hsyn⟩
    -- KeepAliveOk
    · exact forall_prefixes_append hKeepAlive (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- CongestionRecordsOk
    · refine ⟨forall_prefixes_append hCongRec.1 (fun pre e he => by
          cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial)),
        fun i ti hi hest hcs heo j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw x m)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hest hcs heo
        rw [List.take_append_of_le_length (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hcwnd,
          fun hnr0 => by rw [List.take_append_of_le_length (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw s n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hacks hrec hlep hpc
        rw [List.take_append_of_le_length (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hle⟩
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw s n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hpc hss
        rw [List.take_append_of_le_length (by omega : i + 1 ≤ tr.length)] at hcap
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
          hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
    -- CaPerRttOk
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_recv w hw x m)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hre := hre_eq hjlt
      have hre_le : reactionEnd tr j ≤ tr.length := reactionEnd_le_length_local tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre, maxSmssInRange_append_lt tr es hhi_lt]
      simp only [tr', List.length_append]
      rw [range_filter_append_none tr.length es.length _ (fun k h1 _ => by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_append hCwndBnd (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- EceTimerOk
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw s n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        rw [List.take_append_of_le_length (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [hrto_re_eq hilt]⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        rw [hrto_re_eq hilt]
        by_cases hklt : k < tr.length
        · rw [List.getElem?_append_left hklt] at hk
          have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
              (match e' with | .timerExpired _ => False | _ => True) :=
            fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
          exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
        · cases kind with
          | timeWaitDone | idleUserTimeout | idleKeepAlive =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hklt)] at hk
            have hm := List.mem_of_getElem? hk
            simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h <;> cases h
          | r2Timeout =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hklt)] at hk
            have hsub0 : k - tr.length = 0 := by
              cases h : k - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hk
                cases d with
                | zero => simp [es, timerCloseEntries] at hk
                | succ d' =>
                  cases d' with
                  | zero => simp [es, timerCloseEntries] at hk
                  | succ _ => simp [es, timerCloseEntries] at hk
            have hkeq : k = tr.length := by omega
            subst hkeq
            simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
              Option.some.injEq, Entry.timerExpired.injEq] at hk
            subst hk
            exact hcond.2.2 i x m hi hact hece hmay hred cv hcv hcwnd
              (fun j hij hjlt e' hj => hmid j hij hjlt e' (by rwa [List.getElem?_append_left hjlt]))
          | r2ToListen =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hklt)] at hk
            have hsub0 : k - tr.length = 0 := by
              cases h : k - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hk
                cases d with
                | zero => simp [es, timerCloseEntries] at hk
                | succ _ => simp [es, timerCloseEntries] at hk
            have hkeq : k = tr.length := by omega
            subst hkeq
            simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
              Option.some.injEq, Entry.timerExpired.injEq] at hk
            subst hk
            exact hcond.1.2.2 i x m hi hact hece hmay hred cv hcv hcwnd
              (fun j hij hjlt e' hj => hmid j hij hjlt e' (by rwa [List.getElem?_append_left hjlt]))
    -- EcnResponseOk
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw s n)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hest hmay hcv hred
      rw [List.take_append_of_le_length (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw x m)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hcv hrec hect
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw x m)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hest hect
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw s n)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hest hmay hect hcv hred
        rw [List.take_append_of_le_length (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cwnd w hw ti)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [List.getElem?_append_left (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [List.getElem?_append_left (by omega)],
            by rwa [List.take_append_of_le_length (by omega)], hlt, by rwa [List.take_append_of_le_length (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [List.getElem?_append_left (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [List.getElem?_append_left (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [List.getElem?_append_left (by omega)], h1, h2,
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]; exact hk⟩
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hi
          have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
          obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt]⟩
        · cases kind with
          | idleUserTimeout | idleKeepAlive | r2ToListen =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hm := List.mem_of_getElem? hi
            simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h <;> (cases h; try (rcases hfin with h' | h' <;> cases h'))
          | r2Timeout =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hm := List.mem_of_getElem? hi
            simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h | h <;> (cases h; try (rcases hfin with h' | h' <;> cases h'))
          | timeWaitDone =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            refine ⟨tr.length + 1, t, inResponse_append_next tr _ _ [], ?_⟩
            rw [List.getElem?_append_right (by omega)]; simp [es, timerCloseEntries]
    -- UrgentReportOk
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_append hSendUrg (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- WindowUpdateBackedOk
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_sent w hw x m)
      have hjlt : j < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hba hwu hall ⊢
      rw [List.take_append_of_le_length (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [List.getElem?_append_left (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact forall_prefixes_append hUserState (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_user w hw ti ci)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append] at hx
            rcases hx with h | h
            · exact hs x m h
            · exact absurd rfl (hne_sent _ h x m)
          · rw [List.mem_append] at hx
            rcases hx with h | h
            · exact hr x m h
            · exact absurd rfl (hne_recv _ h x m)
        · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw x m)
          rw [List.getElem?_append_left hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [List.getElem?_append_left (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
            fun n hjn => haddr n (by rwa [List.getElem?_append_left hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw x m)
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [List.getElem?_append_left (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_append (hPush hnf) (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- IcmpOk and IcmpPathMtuOk
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => by
          cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> simp))
        rw [List.getElem?_append_left hilt] at hi
        exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_icmp w hw ti ie)
        rw [List.getElem?_append_left hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [List.take_append_of_le_length (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [List.getElem?_append_left hi1]⟩
        · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_append_ne hk (fun w hw => hne_sent w hw x m)
            have hi1 : i + 1 < tr.length := by omega
            rw [List.getElem?_append_left hklt] at hk
            rw [List.take_append_of_le_length (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst
          · have hklt := lt_of_getElem?_append_ne hk (fun w hw => hne_cl_ab w hw tk)
            have hi1 : i + 1 < tr.length := by omega
            rw [List.getElem?_append_left hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
      · apply hIcmpPmtu.append_neutral es
        · intro i ti error entry
          exact hne_icmp _ (List.mem_of_getElem? entry) ti error rfl
        · intro i ti lim entry
          have member := List.mem_of_getElem? entry
          cases kind <;> simp [es, timerCloseEntries] at member
    -- IpFieldsOk
    · exact forall_prefixes_append hIpFields (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_loss w hw ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hle⟩
      · exact TcpLayerTopTimersUserTimeout.property_append_of_snoc (P := fun q => RecoveryRoundOk a q cfg.rto) hLossRec.2.1
          (fun _ e member prior => recoveryRoundOk_snoc_nonSend prior (hne_sent e member))
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        have hklt := lt_of_getElem?_append_ne hk (fun w hw => hne_cong w hw tk cv)
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hklt] at hk
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hcub hpc
        have hre_i := hre_eq hilt
        rw [hre_i] at hrek hmid
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' => reactionEnd tr i ≤ j → ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have h0 := hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hle pc' hpc'
            exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
          | _ => exact h0
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_recv w hw x' m')
        have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
        have hi'lt : i' < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hi'lt] at hi'; rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hss
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
        have hre_i := hre_eq hilt
        have hre := hre_eq hjlt
        have hre_le : reactionEnd tr j ≤ tr.length := reactionEnd_le_length_local tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre, hre_i] at hmid
        rw [hre]
        rw [maxSmssInRange_append_lt tr es hhi_lt]
        simp only [tr', List.length_append]
        rw [range_filter_append_none tr.length es.length _ (fun k h1 _ => by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' => reactionEnd tr i ≤ k → ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have h0 := hmid k hik hkh e' (by rwa [List.getElem?_append_left (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hle pc' hpc'
            exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
          | _ => exact h0
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_loss w hw ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq hilt],
          by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_sent w hw s n)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hss hep hmin
        simp only [tr', List.length_append]
        rw [range_filter_append_none tr.length es.length _ (fun k h1 _ => by
          have hkge : tr.length ≤ k := h1
          have hmem : ∀ x' m', (tr ++ es)[k]? ≠ some (.sent x' m') := fun x' m' hk =>
            hne_sent _ (List.mem_of_getElem? (by rwa [List.getElem?_append_right hkge] at hk)) x' m' rfl
          cases hg : (tr ++ es)[k]? with
          | none => simp
          | some e =>
            cases e with
            | sent x' m' => exact absurd hg (hmem x' m')
            | _ => simp)]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
    -- LocalAddressOk
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_sent w hw x m)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [List.getElem?_append_left hilt] at hi),
        fun y n hi => h2 y n (by rwa [List.getElem?_append_left hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x m hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hRetRoute x m h
      · exact absurd rfl (hne_recv _ h x m)
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_append hSendData (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    · exact forall_prefixes_append hSendAfter (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    · exact forall_prefixes_append hFinAfter (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    · intro pe hpe hab
      rw [prefixes_append, List.mem_append] at hpe
      rcases hpe with h | h
      · exact hAbortCall pe h hab
      · have hno_es : es.any Entry.abortCall = false := by
          cases kind <;> rfl
        have hno_pre : pe.1.any Entry.abortCall = false := by
          have hsub : ∀ acc xs (q : List (Entry M) × Entry M), q ∈ prefixesAux acc xs →
              acc.any Entry.abortCall = false → xs.any Entry.abortCall = false →
              q.1.any Entry.abortCall = false := by
            intro acc xs; induction xs generalizing acc with
            | nil => intro _ hq; cases hq
            | cons x xs ih =>
              intro q hq ha hx
              simp only [prefixesAux, List.mem_cons] at hq
              simp only [List.any_cons, Bool.or_eq_false_iff] at hx
              rcases hq with rfl | hq'
              · exact ha
              · exact ih (acc ++ [x]) q hq' (by simp [List.any_append, ha, hx.1]) hx.2
          exact hsub tr es pe h hno_abort hno_es
        rw [hno_pre] at hab; cases hab
    · exact forall_prefixes_append hRecvData (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- AbortCloseOk
    · intro i ti hi
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cl_ab w hw ti)
      rw [List.getElem?_append_left hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [List.getElem?_append_left (by omega)], hrec,
          by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [List.getElem?_append_left (by omega)], hhard,
          by rwa [List.take_append_of_le_length (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [List.getElem?_append_left (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩))))
    -- RefusedOk
    · exact forall_prefixes_append hRefused (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_cl_uc w hw ti)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_user w hw ti .close)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_append hLossDet (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    · exact forall_prefixes_append hSynReq (fun pre e he => by
        cases kind <;> (simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> trivial))
    -- UserTimeoutOk (delegating to `TcpLayerTopTimersUserTimeout`!)
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (by omega)] at hexp
          have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt],
              fun j hij hjk x m => by rw [List.getElem?_append_left (by omega)]; exact hns j hij hjk x m⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_of_lt tr es hklt], by rwa [List.getElem?_append_left hklt]⟩
        · cases kind with
          | timeWaitDone | idleUserTimeout | idleKeepAlive =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hm := List.mem_of_getElem? hi
            simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h <;> cases h
          | r2Timeout =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries] at hi
                | succ d' =>
                  cases d' with
                  | zero => simp [es, timerCloseEntries] at hi
                  | succ _ => simp [es, timerCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
              Option.some.injEq, Entry.timerExpired.injEq] at hi
            subst hi
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1] at hexp
            cases hexp
          | r2ToListen =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
              Option.some.injEq, Entry.timerExpired.injEq] at hi
            subst hi
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1.1] at hexp
            cases hexp
      · by_cases hilt : i < tr.length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (by omega)] at hexp
          obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
          rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
          · exact Or.inl (by rwa [inResponse_append_of_lt tr es hklt])
          · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
              by rwa [inResponse_append_of_lt tr es hilt], by rwa [inResponse_append_of_lt tr es hklt]⟩
        · cases kind with
          | timeWaitDone =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hm := List.mem_of_getElem? hi
            simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h <;> cases h
          | idleUserTimeout =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            refine ⟨tr.length + 1, t, ?_, Or.inl (inResponse_append_next tr _ _ [])⟩
            rw [List.getElem?_append_right (by omega)]; simp [es, timerCloseEntries]
          | idleKeepAlive =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub0 : i - tr.length = 0 := by
              cases h : i - tr.length with
              | zero => rfl
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => simp [es, timerCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries] at hi
            have hieq : i = tr.length := by omega
            subst hieq
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hexp
            rw [TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_none_outstanding a tr ti hcond.1] at hexp
            cases hexp
          | r2Timeout =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub1 : i - tr.length = 1 := by
              cases h : i - tr.length with
              | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => rfl
                | succ d' =>
                  cases d' with
                  | zero => simp [es, timerCloseEntries] at hi
                  | succ _ => simp [es, timerCloseEntries] at hi
            have hieq : i = tr.length + 1 := by omega
            subst hieq
            rw [hsub1] at hi
            simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
            obtain ⟨rfl, _⟩ := hi
            rw [timerClose_proj_take_r2] at hexp
            rw [userTimeoutExpiredAt_snoc_nonTxRx a tr (.timerExpired t) t
              ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
               (fun _ h => by cases h), (fun _ h => by cases h)⟩
              (fun _ _ h => by cases h), hcond.1] at hexp
            cases hexp
          | r2ToListen =>
            rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
            have hsub1 : i - tr.length = 1 := by
              cases h : i - tr.length with
              | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
              | succ d =>
                rw [h] at hi
                cases d with
                | zero => rfl
                | succ _ => simp [es, timerCloseEntries] at hi
            have hieq : i = tr.length + 1 := by omega
            subst hieq
            rw [hsub1] at hi
            simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
            obtain ⟨rfl, _⟩ := hi
            rw [timerClose_proj_take_r2ToListen] at hexp
            rw [userTimeoutExpiredAt_snoc_nonTxRx a tr (.timerExpired t) t
              ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
               (fun _ h => by cases h), (fun _ h => by cases h)⟩
              (fun _ _ h => by cases h), hcond.1.1] at hexp
            cases hexp
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)], hact⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], hact,
            by rwa [List.take_append_of_le_length (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)],
            by rwa [List.take_append_of_le_length (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, x, m, hji, by rwa [hre_eq (by omega)],
            by rwa [List.getElem?_append_left (by omega)], hact,
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
            uOff, by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie, by rwa [inResponse_append_of_lt tr es hilt],
            by rwa [List.getElem?_append_left (by omega)], h1, h2, h3, h4,
            by rwa [List.take_append_of_le_length (by omega)]⟩
        | excessiveRetransmission =>
          rw [List.take_append_of_le_length (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_append_of_lt tr es hilt],
              by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      · cases kind with
        | timeWaitDone =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq; rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact ⟨tr.length, t, .timeWaitDone, inResponse_append_next tr _ _ [],
            by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [es, timerCloseEntries], Or.inr rfl⟩
        | idleUserTimeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq; rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact Or.inr (TcpLayerTopTimersUserTimeout.reportSound_userTimeout_after_close hcond)
        | idleKeepAlive =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq; rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact Or.inr (Or.inr (Or.inl ⟨tr.length, t, inResponse_append_next tr _ _ [],
            by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [es, timerCloseEntries]⟩))
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub2 : i - tr.length = 2 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries] at hi
              | succ d' =>
                cases d' with
                | zero => rfl
                | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length + 2 := by omega
          subst hieq; rw [hsub2] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact Or.inr (Or.inr (Or.inl ⟨tr.length + 1, t, inResponse_next tr' (tr.length + 1),
            by rw [List.getElem?_append_right (by omega)]; simp [es, timerCloseEntries]⟩))
        | r2ToListen =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> cases h
    · exact timestampOfferOk_append
        (fun e member => ⟨fun x m same => (hne_sent e member x m same).elim,
          hne_recv e member⟩) hTsOffer
    · exact TcpLayerTopTimersUserTimeout.property_append_of_snoc hChallenge
        (fun _ e member prior => ChallengeThrottleOk.snoc_nonReceive prior (hne_recv e member))
    · exact TcpLayerTopTimersUserTimeout.property_append_of_snoc (P := fun q => IsnClockDrivenOk net (cfgOf secret) a q reopened) hIsn
        (fun _ e member prior => IsnClockDrivenOk.snoc_nonSend prior (hne_sent e member))
  -- Part 2: NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      have := hNoReset i x m hi hact; have := hlen_le; omega
    · intro i ti cl hi hfin
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        have := hNoClosed i ti cl hi hfin; have := hlen_le; omega
      · cases kind with
        | idleUserTimeout | idleKeepAlive | r2ToListen =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> (cases h; try (rcases hfin with h' | h' <;> cases h'))
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h <;> (cases h; try (rcases hfin with h' | h' <;> cases h'))
        | timeWaitDone =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries] at hi
          simp only [tr', es, timerCloseEntries, List.length_append, List.length_cons, List.length_nil]
          omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_icmp w hw ti ie)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; have := hlen_le; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_user w hw ti .close)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      have := hlen_le
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
        have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; have := hlen_le; omega
      · cases kind with
        | timeWaitDone | idleUserTimeout | idleKeepAlive =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> cases h
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries] at hi
              | succ d' =>
                cases d' with
                | zero => simp [es, timerCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries] at hi
          simp only [tr', es, timerCloseEntries, List.length_append, List.length_cons, List.length_nil]
          omega
        | r2ToListen =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries] at hi
          simp only [tr', es, timerCloseEntries, List.length_append, List.length_cons, List.length_nil]
          omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_loss w hw ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_recv w hw x m)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_eq hilt], by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_append_ne hi (fun w hw => hne_loss w hw ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq hilt],
        by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_append_ne hj (fun w hw => hne_recv w hw x m)
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr es i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [hre_eq hjlt], tk, r, by rwa [List.getElem?_append_left hklt]⟩
    · intro i ti hi hexp
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        have := hNoUtExp i ti hi hexp; have := hlen_le; omega
      · cases kind with
        | timeWaitDone | idleUserTimeout | idleKeepAlive =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> cases h
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries] at hi
              | succ d' =>
                cases d' with
                | zero => simp [es, timerCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length := by omega
          subst hieq
          simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq, Entry.timerExpired.injEq] at hi
          subst hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1] at hexp
          cases hexp
        | r2ToListen =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length := by omega
          subst hieq
          simp only [es, timerCloseEntries, Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq, Entry.timerExpired.injEq] at hi
          subst hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hcond.1.1] at hexp
          cases hexp
    · intro i ti hi hexp
      by_cases hilt : i < tr.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_of_lt tr es hklt])
        · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
            by rwa [inResponse_append_of_lt tr es hilt], by rwa [inResponse_append_of_lt tr es hklt]⟩
      · cases kind with
        | timeWaitDone =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hm := List.mem_of_getElem? hi
          simp only [es, timerCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> cases h
        | idleUserTimeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length := by omega
          subst hieq
          refine ⟨tr.length + 1, t, ?_, Or.inl (inResponse_append_next tr _ _ [])⟩
          rw [List.getElem?_append_right (by omega)]; simp [es, timerCloseEntries]
        | idleKeepAlive =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub0 : i - tr.length = 0 := by
            cases h : i - tr.length with
            | zero => rfl
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => simp [es, timerCloseEntries] at hi
              | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length := by omega
          subst hieq
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hexp
          rw [TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_none_outstanding a tr ti hcond.1] at hexp
          cases hexp
        | r2Timeout =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ d' =>
                cases d' with
                | zero => simp [es, timerCloseEntries] at hi
                | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq
          rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
          obtain ⟨rfl, _⟩ := hi
          rw [timerClose_proj_take_r2] at hexp
          rw [userTimeoutExpiredAt_snoc_nonTxRx a tr (.timerExpired t) t
            ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
             (fun _ h => by cases h), (fun _ h => by cases h)⟩
            (fun _ _ h => by cases h), hcond.1] at hexp
          cases hexp
        | r2ToListen =>
          rw [List.getElem?_append_right (Nat.not_lt.mp hilt)] at hi
          have hsub1 : i - tr.length = 1 := by
            cases h : i - tr.length with
            | zero => rw [h] at hi; simp [es, timerCloseEntries] at hi
            | succ d =>
              rw [h] at hi
              cases d with
              | zero => rfl
              | succ _ => simp [es, timerCloseEntries] at hi
          have hieq : i = tr.length + 1 := by omega
          subst hieq
          rw [hsub1] at hi
          simp only [es, timerCloseEntries, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
          obtain ⟨rfl, _⟩ := hi
          rw [timerClose_proj_take_r2ToListen] at hexp
          rw [userTimeoutExpiredAt_snoc_nonTxRx a tr (.timerExpired t) t
            ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
             (fun _ h => by cases h), (fun _ h => by cases h)⟩
            (fun _ _ h => by cases h), hcond.1.1] at hexp
          cases hexp

#print axioms validTraceUntimed_snoc_closed
#print axioms endpointTraceUntimed_and_noPending_append_timer_close

end TcpLayerTopTimersCloseRfc
