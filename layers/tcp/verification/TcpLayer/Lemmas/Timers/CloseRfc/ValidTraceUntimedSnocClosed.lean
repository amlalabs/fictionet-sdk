import TcpProtoSpec.Endpoint
import RfcFormTcpHost
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc rxs_snoc_closed txs_snoc_closed
  sndState_snoc_closed owedReplies_snoc_closed ended_snoc_closed pendingAbort_snoc_closed
  bytesSent_snoc_closed ourSyns_snoc_closed acksSpent_snoc_closed timesOk_snoc agreedOk_snoc_closed
  agreedOk_of_validTraceUntimed)
open TcpLayerTopTimersUserTimeout (inResponse_append_of_lt inResponse_append_next
  userTimeoutExpiredAt_snoc_nonTxRx)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersCloseRfc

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
  · intro hag hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hag hany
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

theorem reactionEnd_append_of_head_nonReaction {M : Type}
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

theorem reactionEnd_le_length_local {M : Type} (tr : List (Entry M)) {j : Nat}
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

theorem rtoAtReaction_append_of_head_nonReaction {M : Type}
    (p : RtoProfile) (a : Agreed) (tr : List (Entry M)) (e0 : Entry M) (rest : List (Entry M))
    (hnr : e0.isReaction = false) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction p a (tr ++ e0 :: rest) j = rtoAtReaction p a tr j := by
  unfold rtoAtReaction
  rw [reactionEnd_append_of_head_nonReaction tr e0 rest hnr hj]
  rw [List.take_append_of_le_length (reactionEnd_le_length_local tr hj)]

theorem range_filter_append_none (n m : Nat) (p : Nat → Bool)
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

theorem maxSmssInRange_append_lt {M : Type}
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

theorem prefixes_append {α : Type} (xs ys : List α) :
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

theorem forall_prefixes_append {M : Type} {P : List (Entry M) × Entry M → Prop}
    {tr es : List (Entry M)}
    (h1 : ∀ pe ∈ prefixes tr, P pe)
    (h2 : ∀ pre e, e ∈ es → P (pre, e)) :
    ∀ pe ∈ prefixes (tr ++ es), P pe := by
  intro pe hpe
  rw [prefixes_append, List.mem_append] at hpe
  rcases hpe with h | h
  · exact h1 pe h
  · exact h2 pe.1 pe.2 (mem_prefixesAux_snd h)

theorem lt_of_getElem?_append_ne {α : Type} {xs ys : List α} {k : Nat} {a : α}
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
        earliestRtoPosition a tr = some y ∧
        (thresholds cfg a tr y).2 = some r2 ∧
        reached a (tr ++ [.timerExpired t]) y t r2 = true ∧
        (awaitingSynAck a (proj tr) = true → ∀ f,
          ordinaryRtoStallSince a (tr ++ [.timerExpired t]) y = some f → f + 180000 ≤ t)) ∧
      (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow a (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none)) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat))
  | .r2ToListen =>
      (userTimeoutExpiredAt a tr t = false ∧
      (∃ y r2,
        probesAnswered a (proj tr) = false ∧
        earliestRtoPosition a tr = some y ∧
        (thresholds cfg a tr y).2 = some r2 ∧
        reached a (tr ++ [.timerExpired t]) y t r2 = true ∧
        (awaitingSynAck a (proj tr) = true → ∀ f,
          ordinaryRtoStallSince a (tr ++ [.timerExpired t]) y = some f → f + 180000 ≤ t)) ∧
      (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow a (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none)) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat))) ∧
      phase a (proj tr) = .synReceived ∧
      passiveOpen (proj tr) = true

theorem timerClose_proj_take_r2 {M : Type} (tr : List (Entry M)) (t : Nat) :
    (tr ++ timerCloseEntries t .r2Timeout).take (tr.length + 1) = tr ++ [Entry.timerExpired t] := by
  simp only [timerCloseEntries]
  have hsplit : tr ++ [Entry.timerExpired t, Entry.wire (.closed t .timeout), Entry.report t .aborted] =
      (tr ++ [Entry.timerExpired t]) ++ [Entry.wire (.closed t .timeout), Entry.report t .aborted] := by
    simp [List.append_assoc]
  have hlen : (tr ++ [Entry.timerExpired t]).length = tr.length + 1 := by simp
  rw [hsplit, List.take_append_of_le_length (by omega), ← hlen, List.take_length]

theorem timerClose_proj_take_r2ToListen {M : Type} (tr : List (Entry M)) (t : Nat) :
    (tr ++ timerCloseEntries t .r2ToListen).take (tr.length + 1) = tr ++ [Entry.timerExpired t] := by
  simp only [timerCloseEntries]
  have hsplit : tr ++ [Entry.timerExpired t, Entry.wire (.closed t .toListenTimeout)] =
      (tr ++ [Entry.timerExpired t]) ++ [Entry.wire (.closed t .toListenTimeout)] := by
    simp [List.append_assoc]
  have hlen : (tr ++ [Entry.timerExpired t]).length = tr.length + 1 := by simp
  rw [hsplit, List.take_append_of_le_length (by omega), ← hlen, List.take_length]

theorem snoc_timerExpired_proj {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [Entry.timerExpired t]) = proj tr := by
  rw [TcpLayerTopDataRfc.proj_append]
  have : proj ([Entry.timerExpired t] : List (Entry M)) = [] := rfl
  rw [this, List.append_nil]

private theorem snoc_timerExpired_r2Now {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    r2Now cfg (tr ++ [Entry.timerExpired t]) = r2Now cfg tr := by
  unfold r2Now settingsNow
  rw [Settings.read_append]
  rfl

theorem snoc_timerExpired_thresholds {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    thresholds cfg a (tr ++ [Entry.timerExpired t]) y = thresholds cfg a tr y := by
  unfold thresholds
  rw [snoc_timerExpired_proj, snoc_timerExpired_r2Now, deferredRtoOrigin_snoc_timer]

private theorem prefixes_snoc_local {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  simpa [prefixes, prefixesAux] using prefixesAux_append [] xs [e]

theorem snoc_timerExpired_transmissions {M : Type} (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    transmissions a (tr ++ [Entry.timerExpired t]) y = transmissions a tr y := by
  unfold transmissions
  rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [snoc_timerExpired_proj, hout]
  simp

theorem snoc_timerExpired_ordinaryRtoStallSince {M : Type} (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32)
    (outstanding : outstanding (sndState a (proj tr)) y = true) :
    ordinaryRtoStallSince a (tr ++ [.timerExpired t]) y = ordinaryRtoStallSince a tr y := by
  have nonWire : TcpLayerTopTimersUserTimeout.IsNonWireTxRx (Entry.timerExpired (Message := M) t) := by
    simp [TcpLayerTopTimersUserTimeout.IsNonWireTxRx]
  unfold ordinaryRtoStallSince
  rw [deferredRtoOrigin_snoc_timer,
    TcpLayerTopTimersUserTimeout.stalledSince_snoc_nonTxRx a tr (.timerExpired t) y nonWire outstanding]

#print axioms validTraceUntimed_snoc_closed
end TcpLayerTopTimersCloseRfc
