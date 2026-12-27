import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.SendStream
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # Phase 4 (`TcpLayerTopTimersTickCloseR2Rfc`): negative advice alone before the R2 close

When one tick of `retransmit_timeout` (`crates/layers/tcp/src/output.rs`) reaches R2, R1 was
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

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersAuxRfc
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseR2Rfc

/-- Metadata that does not change the in-flight segment or close the row keeps the RTO origin. -/
theorem deferredRtoOrigin_snoc_metadata {M : Type} (a : Agreed)
    (xs : List (Entry M)) (e : Entry M) (hnt : IsNonWireTxRx e)
    (hnDef : ∀ t y syn, e ≠ .lowerDeferred t y syn)
    (hnClose : ∀ t c, e ≠ .wire (.closed t c)) :
    deferredRtoOrigin a (xs ++ [e]) = deferredRtoOrigin a xs := by
  unfold deferredRtoOrigin
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  cases e with
  | sent x m => exact (hnt.1 x m rfl).elim
  | received x m => exact (hnt.2.1 x m rfl).elim
  | lowerDeferred t y syn => exact (hnDef t y syn rfl).elim
  | wire ev =>
    cases ev with
    | closed t c => exact (hnClose t c rfl).elim
    | _ => rfl
  | _ => rfl

theorem ordinaryRtoStallSince_snoc_metadata {M : Type} (a : Agreed)
    (xs : List (Entry M)) (e : Entry M) (y : UInt32) (hnt : IsNonWireTxRx e)
    (origin : deferredRtoOrigin a (xs ++ [e]) = deferredRtoOrigin a xs)
    (outstanding : outstanding (sndState a (proj xs)) y = true) :
    ordinaryRtoStallSince a (xs ++ [e]) y = ordinaryRtoStallSince a xs y := by
  unfold ordinaryRtoStallSince
  rw [origin, TcpLayerTopTimersUserTimeout.stalledSince_snoc_nonTxRx a xs e y hnt outstanding]

/-- Metadata other than timer expiry or timeout settings preserves the retry measures
of every outstanding position and the user-timeout verdict. -/
theorem r2_measures_snoc {M : Type} (cfg : EndpointConfig) (a : Agreed) (t : Nat)
    (xs : List (Entry M)) (e : Entry M)
    (hnt : IsNonWireTxRx e)
    (hrel : relistens a (proj (xs ++ [e])) = relistens a (proj xs))
    (hnDef : ∀ t' y syn, e ≠ .lowerDeferred t' y syn)
    (hnClose : ∀ t' c, e ≠ .wire (.closed t' c))
    (hnexp : ∀ te, e ≠ .timerExpired te)
    (hnr2 : ∀ t' r, e ≠ .user t' (.setR2 r))
    (hnut : ∀ t' ms, e ≠ .user t' (.setUserTimeout ms)) :
    (∀ y, outstanding (sndState a (proj xs)) y = true →
      thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y ∧
      transmissions a (xs ++ [e]) y = transmissions a xs y ∧
      ∀ th, reached a (xs ++ [e]) y t th = reached a xs y t th ∧
        r2ReachedAtTimeout a (xs ++ [e]) y t th = r2ReachedAtTimeout a xs y t th) ∧
    (userTimeoutExpiredAt a xs t = false → userTimeoutExpiredAt a (xs ++ [e]) t = false) := by
  have hsnd := TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_sndState a xs e hnt
  have origin := deferredRtoOrigin_snoc_metadata a xs e hnt hnDef hnClose
  have hr2_eq : r2Now cfg (xs ++ [e]) = r2Now cfg xs := by
    unfold r2Now settingsNow
    rw [Settings.read_append]
    cases e with
    | user t' uc => cases uc with | setR2 r => exact absurd rfl (hnr2 t' r) | _ => rfl
    | _ => rfl
  refine ⟨fun y hout => ?_,
    TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_snoc_nonTxRx a xs e t hnt origin hrel (.inr hnexp) hnut⟩
  have hth : thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y := by
    unfold thresholds; rw [hsnd, hr2_eq, origin]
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
  have hpos : earliestRtoPosition a (xs ++ [e]) = earliestRtoPosition a xs := by
    unfold earliestRtoPosition earliestOutstanding
    rw [hsnd, origin]
  have clock : rtoStallSince a (xs ++ [e]) y = rtoStallSince a xs y := by
    simp only [rtoStallSince, ordinaryRtoStallSince, rtoProbeSince, hregime, hst, hpt, origin]
  have qualified : rtoCounts a (xs ++ [e]) y = rtoCounts a xs y := by
    simp only [rtoCounts, clock, hregime,
      TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_probesAnswered a xs e hnt]
  have htime : retransmissionTimeouts a (xs ++ [e]) y = retransmissionTimeouts a xs y := by
    rw [retransmissionTimeouts_snoc_other a xs y e hnexp hnt.2.1, hpos]
    by_cases hy : earliestRtoPosition a xs = some y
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
      hpos, qualified, htime]
  have hcount (n : Nat) : reached a (xs ++ [e]) y t (.count n) = reached a xs y t (.count n) := by
    unfold reached effectiveTransmissions
    rw [hregime, hpt, htx]
  have helapsed (ms : Nat) :
      reached a (xs ++ [e]) y t (.elapsed ms) = reached a xs y t (.elapsed ms) := by
    simp only [reached, clock]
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
private theorem eceCond_snoc_metadata {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (e : Entry M)
    (hneRecv : ∀ x m, e ≠ .received x m)
    (reaction : ∀ i x m, tr[i]? = some (.received x m) →
      rtoAtReaction cfg.rto a (tr ++ [e]) i = rtoAtReaction cfg.rto a tr i)
    (hece : ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
      reducedThisWindow a (tr.take i) = false →
      ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        (e'.ecnHoldExpiry? = none)) →
      (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)) :
    ∀ i x m, (tr ++ [e])[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((tr ++ [e]).take i)) = true →
      reducedThisWindow a ((tr ++ [e]).take i) = false →
      ∀ c, congestionNow ((tr ++ [e]).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (tr ++ [e]).length → ∀ e', (tr ++ [e])[j]? = some e' →
        (e'.ecnHoldExpiry? = none)) →
      (x.t : Rat) + rtoAtReaction cfg.rto a (tr ++ [e]) i ≤ (t : Rat) := by
  intro i x m hi ha hece_f hecn hred c hc hcwnd hno_te
  have hilt : i < tr.length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.not_lt.mp hge)] at hi
    have hm := List.mem_of_getElem? hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hneRecv x m hm.symm
  rw [List.getElem?_append_left hilt] at hi
  rw [List.take_append_of_le_length (by omega)] at hecn hred hc
  rw [reaction i x m hi]
  exact hece i x m hi ha hece_f hecn hred c hc hcwnd (fun j h1 h2 e' hj =>
    hno_te j h1 (by rw [List.length_append, List.length_singleton]; omega) e' (by rw [List.getElem?_append_left h2]; exact hj))

/-- On a physically outstanding position, appending the expiry gives the
same retry evidence used by the timeout decision. -/
theorem snoc_timerExpired_reached {M : Type} (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32) (th : Threshold)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    reached a (tr ++ [.timerExpired t]) y t th = r2ReachedAtTimeout a tr y t th := by
  induction th with
  | count n =>
    have projection : proj (tr ++ [.timerExpired t]) = proj tr := by
      rw [TcpLayerTopDataRfc.proj_append]
      exact List.append_nil _
    have probes : probeTransmissions a (tr ++ [.timerExpired t]) y =
        probeTransmissions a tr y := by
      unfold probeTransmissions
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [projection, hout]
      rfl
    unfold r2ReachedAtTimeout reached effectiveTransmissions
    rw [projection, probes, snoc_timerExpired_transmissions a tr t y hout]
  | elapsed ms => exact reached_elapsed_snoc_timeout a tr y t ms hout
  | timeouts _ | timeoutsAndElapsed _ _ => rfl
  | both left right hl hr => rw [reached_both, hl, hr]; rfl

/-- While a position is outstanding on the wire, it is also the position
observed by the retransmission timer. -/
theorem wirePosition_of_earliestOutstanding {M : Type} (a : Agreed)
    (tr : List (Entry M)) {y : UInt32} (wire : earliestOutstanding a (proj tr) = some y) :
    ∀ selected, earliestRtoPosition a tr = some selected →
      earliestOutstanding a (proj tr) = some selected := by
  intro selected position
  simpa only [earliestRtoPosition, wire, Option.some_or] using position

theorem r2_cond_snoc_metadata {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (e : Entry M)
    (hproj : proj (tr ++ [e]) = proj tr) (hnt : IsNonWireTxRx e)
    (reaction : ∀ i x m, tr[i]? = some (.received x m) →
      rtoAtReaction cfg.rto a (tr ++ [e]) i = rtoAtReaction cfg.rto a tr i)
    (hnDef : ∀ t y syn, e ≠ .lowerDeferred t y syn)
    (hnClose : ∀ t c, e ≠ .wire (.closed t c))
    (hnExp : ∀ te, e ≠ .timerExpired te)
    (hnR2 : ∀ t r, e ≠ .user t (.setR2 r))
    (hnUt : ∀ t ms, e ≠ .user t (.setUserTimeout ms))
    (wirePosition : ∀ y, earliestRtoPosition a tr = some y →
      earliestOutstanding a (proj tr) = some y) :
    (userTimeoutExpiredAt a tr t = false → userTimeoutExpiredAt a (tr ++ [e]) t = false) ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      TimerCloseCond cfg a tr t kind →
      TimerCloseCond cfg a (tr ++ [e]) t kind) := by
  have origin := deferredRtoOrigin_snoc_metadata a tr e hnt hnDef hnClose
  obtain ⟨hinv, hut⟩ := r2_measures_snoc cfg a t tr e hnt (by rw [hproj]) hnDef hnClose hnExp hnR2 hnUt
  have hr2_trans : TimerR2CloseCond cfg a tr t →
      TimerR2CloseCond cfg a (tr ++ [e]) t := by
    intro ⟨hutf, ⟨episode⟩, hece⟩
    let y := episode.sequence
    let r2 := episode.threshold
    have heo := episode.selected_position
    have physical := wirePosition y heo
    have hout := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding physical
    have houtNext : outstanding (sndState a (proj (tr ++ [e]))) y = true := by
      rwa [hproj]
    obtain ⟨hth, _, hre⟩ := hinv y hout
    have position : earliestRtoPosition a (tr ++ [e]) = some y := by
      unfold earliestRtoPosition
      rw [hproj, origin]
      exact heo
    have sameClock : ordinaryRtoStallSince a ((tr ++ [e]) ++ [.timerExpired t]) y =
        ordinaryRtoStallSince a (tr ++ [.timerExpired t]) y := by
      rw [snoc_timerExpired_ordinaryRtoStallSince a _ t y houtNext,
        snoc_timerExpired_ordinaryRtoStallSince a tr t y hout,
        ordinaryRtoStallSince_snoc_metadata a tr e y hnt origin hout]
    have sameHit : reached a ((tr ++ [e]) ++ [.timerExpired t]) y t r2 =
        reached a (tr ++ [.timerExpired t]) y t r2 := by
      rw [snoc_timerExpired_reached a _ t y r2 houtNext,
        snoc_timerExpired_reached a tr t y r2 hout, (hre r2).2]
    exact ⟨hut hutf, ⟨{
      sequence := y, threshold := r2
      probes_unanswered := by rw [hproj]; exact episode.probes_unanswered
      selected_position := position
      selected_threshold := by rw [hth]; exact episode.selected_threshold
      threshold_reached := sameHit.trans episode.threshold_reached
      syn_floor := fun haw f hf =>
        episode.syn_floor (by rwa [hproj] at haw) f (by rwa [sameClock] at hf)
    }⟩, eceCond_snoc_metadata cfg a tr t e hnt.2.1 reaction hece⟩
  refine ⟨hut, fun kind hk hcond => ?_⟩
  rcases hk with rfl | rfl
  · exact ⟨hr2_trans hcond.1, by rw [hproj]; exact hcond.2⟩
  · exact ⟨hr2_trans hcond.1, by rw [hproj]; exact hcond.2⟩

/-- The R2 close conditions at `t` survive `.negativeAdvice t`. -/
theorem r2_cond_snoc_negAdv {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (wirePosition : ∀ y, earliestRtoPosition a tr = some y →
      earliestOutstanding a (proj tr) = some y) :
    (userTimeoutExpiredAt a tr t = false → userTimeoutExpiredAt a (tr ++ [.negativeAdvice t]) t = false) ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      TimerCloseCond cfg a tr t kind →
      TimerCloseCond cfg a (tr ++ [.negativeAdvice t]) t kind) :=
  r2_cond_snoc_metadata cfg a tr t (.negativeAdvice t) (proj_snoc_negAdv tr t)
    (negAdv_nonTxRx t)
    (fun _ _ _ found => TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction cfg.rto a tr
      (.negativeAdvice t) rfl (List.getElem?_eq_some_iff.mp found).1)
    (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    wirePosition

/-- **Negative advice alone before the R2 close.** The endpoint log grown by
`.negativeAdvice t` keeps `EndpointTraceUntimed` and `NoPendingEndpointObligations`,
its projection, the entry times (at most `t`), the user-timeout verdict and the R2
close conditions. -/
theorem r2_negAdv_rfc {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (wirePosition : ∀ y, earliestRtoPosition a tr = some y →
      earliestOutstanding a (proj tr) = some y) :
    let tr1 := tr ++ [.negativeAdvice t]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a tr1 reopened (cookie := cookie) ∧
    proj tr1 = proj tr ∧
    (∀ y ∈ tr1, y.time ≤ t) ∧
    (userTimeoutExpiredAt a tr t = false → userTimeoutExpiredAt a tr1 t = false) ∧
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
  obtain ⟨hut, hcond⟩ := r2_cond_snoc_negAdv cfg a tr t wirePosition
  refine ⟨htr1, hno1, hproj, fun y hy => ?_, hut, hcond⟩
  rw [List.mem_append, List.mem_singleton] at hy
  rcases hy with h | rfl
  · exact ht y h
  · exact le_refl _

end TcpLayerTopTimersTickCloseR2Rfc
