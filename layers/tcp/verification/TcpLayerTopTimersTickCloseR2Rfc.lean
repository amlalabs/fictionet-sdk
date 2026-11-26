import TcpLayerTopTimersCloseRfc
import TcpLayerTopTimersAuxRfc
import TcpLayerTopHandshakeUserTrace

/-! # Phase 4 (`TcpLayerTopTimersTickCloseR2Rfc`): negative advice alone before the R2 close

When one tick of `retransmit_timeout` (`layers/tcp/src/output.rs`) reaches R2, R1 was
reached too (R1 < R2), so the record's log first takes the R1 negative advice
`.negativeAdvice t` (RFC 9293 §3.8.3 (b)). The R1 report `.report t .excessiveRetransmission`
follows only the first time R1 is reached with reports on (§3.8.3 (e)); when it is not
fresh (already advised, or reports off) the negative advice alone comes before the R2
close entries (`timerCloseEntries t .r2Timeout` or `.r2ToListen`).

* `r2_measures_snoc`: metadata other than timer expiry, `setR2` or
  `setUserTimeout` preserves each outstanding position's retry measures and
  the user-timeout verdict.
* `r2_cond_snoc_negAdv`: the R2 close conditions (`TimerCloseCond` `.r2Timeout` and
  `.r2ToListen`) at `t` survive `.negativeAdvice t`.
* `r2_negAdv_rfc`: the log grown by `.negativeAdvice t` is still a valid endpoint trace
  with no pending obligations, the same projection, all entries at most `t`, and the
  R2 close conditions kept.
-/

open TcpProtoSpec
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersAuxRfc
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseR2Rfc

/-- Metadata other than timer expiry or timeout settings preserves the retry measures
of every outstanding position and the user-timeout verdict. -/
theorem r2_measures_snoc {M : Type} (cfg : EndpointConfig) (a : Agreed) (t : Nat)
    (xs : List (Entry M)) (e : Entry M)
    (hnt : IsNonWireTxRx e)
    (hnexp : ∀ te, e ≠ .timerExpired te)
    (hnr2 : ∀ t' r, e ≠ .user t' (.setR2 r))
    (hnut : ∀ t' ms, e ≠ .user t' (.setUserTimeout ms)) :
    (∀ y, outstanding (sndState a (proj xs)) y = true →
      thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y ∧
      transmissions a (xs ++ [e]) y = transmissions a xs y ∧
      ∀ th, reached a (xs ++ [e]) y t th = reached a xs y t th ∧
        r2ReachedAtTimeout a (xs ++ [e]) y t th = r2ReachedAtTimeout a xs y t th) ∧
    userTimeoutExpiredAt a (xs ++ [e]) t = userTimeoutExpiredAt a xs t := by
  have hsnd := TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_sndState a xs e hnt
  have hr2_eq : r2Now cfg (xs ++ [e]) = r2Now cfg xs := by
    unfold r2Now lastCall
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
    cases e with
    | user t' uc => cases uc with | setR2 r => exact absurd rfl (hnr2 t' r) | _ => rfl
    | _ => rfl
  refine ⟨fun y hout => ?_,
    TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_snoc_nonTxRx a xs e t hnt hnut⟩
  have hth : thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y := by
    unfold thresholds; rw [hsnd, hr2_eq]
  have hst := TcpLayerTopTimersUserTimeout.stalledSince_snoc_nonTxRx a xs e y hnt hout
  have hpt : probeTransmissions a (xs ++ [e]) y = probeTransmissions a xs y := by
    unfold probeTransmissions
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    dsimp only; rw [hsnd, hout]
    cases e with
    | sent x m => exact absurd rfl (hnt.1 x m)
    | received r m => exact absurd rfl (hnt.2.1 r m)
    | _ => simp
  have htx : transmissions a (xs ++ [e]) y = transmissions a xs y := by
    unfold transmissions
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    dsimp only; rw [hsnd, hout]
    cases e with
    | sent x m => exact absurd rfl (hnt.1 x m)
    | received r m => exact absurd rfl (hnt.2.1 r m)
    | _ => simp
  have hregime : zeroWindowRegime a (proj (xs ++ [e])) = zeroWindowRegime a (proj xs) := by
    simp only [zeroWindowRegime, adoptedZero, effectiveWindow, hsnd]
  have hpos : earliestOutstanding a (proj (xs ++ [e])) = earliestOutstanding a (proj xs) := by
    unfold earliestOutstanding
    rw [hsnd]
  have htime : retransmissionTimeouts a (xs ++ [e]) y = retransmissionTimeouts a xs y := by
    rw [retransmissionTimeouts_snoc_other a xs y e hnexp hnt.2.1, hpos]
    by_cases hy : earliestOutstanding a (proj xs) = some y
    · simp [hy]
    · have hz : retransmissionTimeouts a xs y = 0 := by
        revert hy
        induction xs using List.reverseRecOn with
        | nil => intro _; rfl
        | append_singleton pre x _ =>
          intro hy
          unfold retransmissionTimeouts
          rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          simp [hy]
      simp [hy, hz]
  have htimeExpiry :
      retransmissionTimeouts a ((xs ++ [e]) ++ [.timerExpired t]) y =
        retransmissionTimeouts a (xs ++ [.timerExpired t]) y := by
    rw [retransmissionTimeouts_snoc_timeout, retransmissionTimeouts_snoc_timeout,
      hpos, hregime, hpt, htime]
  have hcount (n : Nat) : reached a (xs ++ [e]) y t (.count n) = reached a xs y t (.count n) := by
    unfold reached effectiveTransmissions
    rw [hregime, hpt, htx]
  have helapsed (ms : Nat) :
      reached a (xs ++ [e]) y t (.elapsed ms) = reached a xs y t (.elapsed ms) := by
    unfold reached
    rw [hregime, hpt, hst]
  refine ⟨hth, htx, fun th => ?_⟩
  induction th with
  | count n => exact ⟨hcount n, hcount n⟩
  | both b c ihb ihc =>
    exact ⟨by rw [reached_both, reached_both, ihb.1, ihc.1],
      by simp only [r2ReachedAtTimeout, ihb.2, ihc.2]⟩
  | elapsed ms => exact ⟨helapsed ms, helapsed ms⟩
  | timeouts n => exact ⟨by simp only [reached, htime],
      by simp only [r2ReachedAtTimeout, reached, htimeExpiry]⟩
  | timeoutsAndElapsed n ms =>
    constructor
    · rw [reached_timeoutsAndElapsed, reached_timeoutsAndElapsed, helapsed]
      simp only [reached, htime]
    · change reached a ((xs ++ [e]) ++ [.timerExpired t]) y t (.timeoutsAndElapsed n ms) =
        reached a (xs ++ [.timerExpired t]) y t (.timeoutsAndElapsed n ms)
      rw [reached_timeoutsAndElapsed, reached_timeoutsAndElapsed,
        reached_elapsed_snoc_timeout a (xs ++ [e]) y t ms (by rwa [hsnd]),
        reached_elapsed_snoc_timeout a xs y t ms hout, helapsed]
      simp only [reached, htimeExpiry]

theorem negAdv_nonTxRx {M : Type} (t : Nat) : IsNonWireTxRx (.negativeAdvice t : Entry M) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem proj_snoc_negAdv {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [.negativeAdvice t]) = proj tr := by
  rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]

/-- The ECN reaction-timing part shared by both R2 close conditions survives
`.negativeAdvice t` (it is not a reaction entry, so every earlier reaction's RTO is
unchanged, and it is not a timer expiry). -/
private theorem eceCond_snoc_negAdv {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (hece : ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
      reducedThisWindow a (tr.take i) = false →
      ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        (match e' with | .timerExpired _ => False | _ => True)) →
      (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)) :
    ∀ i x m, (tr ++ [Entry.negativeAdvice t])[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((tr ++ [Entry.negativeAdvice t]).take i)) = true →
      reducedThisWindow a ((tr ++ [Entry.negativeAdvice t]).take i) = false →
      ∀ c, congestionNow ((tr ++ [Entry.negativeAdvice t]).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (tr ++ [Entry.negativeAdvice t]).length → ∀ e', (tr ++ [Entry.negativeAdvice t])[j]? = some e' →
        (match e' with | .timerExpired _ => False | _ => True)) →
      (x.t : Rat) + rtoAtReaction cfg.rto a (tr ++ [Entry.negativeAdvice t]) i ≤ (t : Rat) := by
  intro i x m hi ha hece_f hecn hred c hc hcwnd hno_te
  have hilt : i < tr.length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.not_lt.mp hge)] at hi
    have hm := List.mem_of_getElem? hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    cases hm
  rw [List.getElem?_append_left hilt] at hi
  rw [List.take_append_of_le_length (by omega)] at hecn hred hc
  rw [TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction cfg.rto a tr (.negativeAdvice t)
    rfl hilt]
  exact hece i x m hi ha hece_f hecn hred c hc hcwnd (fun j h1 h2 e' hj =>
    hno_te j h1 (by rw [List.length_append, List.length_singleton]; omega) e' (by rw [List.getElem?_append_left h2]; exact hj))

/-- The R2 close conditions at `t` survive `.negativeAdvice t`. -/
theorem r2_cond_snoc_negAdv {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) :
    userTimeoutExpiredAt a (tr ++ [.negativeAdvice t]) t = userTimeoutExpiredAt a tr t ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      TimerCloseCond cfg a tr t kind →
      TimerCloseCond cfg a (tr ++ [.negativeAdvice t]) t kind) := by
  have hproj := proj_snoc_negAdv tr t
  obtain ⟨hinv, hut⟩ := r2_measures_snoc cfg a t tr (.negativeAdvice t) (negAdv_nonTxRx t)
    (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hr2_trans : TimerCloseCond cfg a tr t .r2Timeout →
      TimerCloseCond cfg a (tr ++ [.negativeAdvice t]) t .r2Timeout := by
    intro ⟨hutf, ⟨y, r2, hpa, heo, hth2, hr2, hsyn⟩, hece⟩
    have hout : outstanding (sndState a (proj tr)) y = true :=
      TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding heo
    obtain ⟨hth, htx, hre⟩ := hinv y hout
    exact ⟨by rw [hut, hutf], ⟨y, r2, by rw [hproj]; exact hpa, by rw [hproj]; exact heo,
      by rw [hth, hth2], by rw [(hre r2).2, hr2],
      fun haw f hf => hsyn (by rw [hproj] at haw; exact haw) f (by rw [htx] at hf; exact hf)⟩,
      eceCond_snoc_negAdv cfg a tr t hece⟩
  refine ⟨hut, fun kind hk hcond => ?_⟩
  rcases hk with rfl | rfl
  · exact hr2_trans hcond
  · exact ⟨hr2_trans hcond.1, by rw [hproj]; exact hcond.2.1, by rw [hproj]; exact hcond.2.2⟩

/-- **Negative advice alone before the R2 close.** The endpoint log grown by
`.negativeAdvice t` keeps `EndpointTraceUntimed` and `NoPendingEndpointObligations`,
its projection, the entry times (at most `t`), the user-timeout verdict and the R2
close conditions. -/
theorem r2_negAdv_rfc {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t) :
    let tr1 := tr ++ [.negativeAdvice t]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened ∧
    NoPendingEndpointObligations cfg a tr1 reopened ∧
    proj tr1 = proj tr ∧
    (∀ y ∈ tr1, y.time ≤ t) ∧
    userTimeoutExpiredAt a tr1 t = userTimeoutExpiredAt a tr t ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      TimerCloseCond cfg a tr t kind →
      TimerCloseCond cfg a tr1 t kind) := by
  have hproj := proj_snoc_negAdv tr t
  have hvalid0 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := htr.2.2.2.2.1
  obtain ⟨htr1, hno1, _⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr reopened t
      .negativeAdvice htr hno ht (fun h => by cases h)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj]; exact hvalid0) trivial trivial
  dsimp only [TimerAuxEntry.toEntry] at htr1 hno1
  obtain ⟨hut, hcond⟩ := r2_cond_snoc_negAdv cfg a tr t
  refine ⟨htr1, hno1, hproj, fun y hy => ?_, hut, hcond⟩
  rw [List.mem_append, List.mem_singleton] at hy
  rcases hy with h | rfl
  · exact ht y h
  · exact le_refl _

end TcpLayerTopTimersTickCloseR2Rfc
