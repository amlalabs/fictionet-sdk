import TcpLayer.Lemmas.Data.AgreedIndep
import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpProtoSpec.ResetProgress
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common

/-! # SYN-SENT `Agreed` independence: retransmission, loss and timer values

Before the peer's SYN is processed (`NoProc`, RFC 9293 §3.10.7.3), the values
of `rfc/tcp` that the retransmission thresholds (RFC 9293 §3.8.3), the user
timeout (§3.10.8), zero-window probing (§3.8.6.1), Karn's rule (RFC 6298 §3)
and loss recovery (RFC 5681 §4.3) read are the same for any two `Agreed`
values: `acksNew`, `outstandingSegments`, `lossEpisode`, `repairs`,
`sentOnce`, `isProbe`, `probesAnswered`, `transmissions`, `stalledSince`,
`probeTransmissions`, `effectiveTransmissions`, `reached`, `thresholds` and
`userTimeoutExpiredAt`. Each proof unfolds the `rfc/tcp` definition and
rewrites its callees with `TcpLayerTopHandshakeSynSentAgreedUserCommon`.
-/

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase TcpLayerTopHandshakeSynSentAgreedUserCommon

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedUserTimers

variable {Message : Type}

theorem filterMap_congr_mem {α β : Type} (f g : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro H
    simp only [List.filterMap_cons]
    rw [H x (by simp), ih (fun y hy => H y (by simp [hy]))]

theorem proj_singleton_received (x : Rx) (m : RecvMore) :
    proj [(Entry.received x m : Entry Message)] = [.received x] := rfl

/-- The protocol log of a prefix that ends in a received segment. -/
theorem noProc_prefix_received {q : List (Entry Message)} {x : Rx} {m : RecvMore}
    (h : NoProc (proj (q ++ [.received x m]))) : NoProc (proj q ++ [.received x]) := by
  rwa [proj_append, proj_singleton_received] at h

theorem acksNew_noProc (a a' : Agreed) {p : List Event} {x : Rx} (h : NoProc (p ++ [.received x])) :
    acksNew a p x = acksNew a' p x := by
  unfold acksNew
  rw [sndState_agreed_noProc a a' p (noProc_append_left h), sndState_agreed_noProc a a' _ h]

theorem outstandingSegments_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) : outstandingSegments a tr = outstandingSegments a' tr := by
  unfold outstandingSegments
  simp only [sndState_agreed_noProc a a' (proj tr) h]
  congr 2
  refine filterMap_congr_mem _ _ _ (fun pe hm => ?_)
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_prefixes h hm).1
  simp only [streamSend_noProc a a' h1]

theorem lossEpisode_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    lossEpisode a tr = lossEpisode a' tr := by
  unfold lossEpisode
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_prefixes h hm
  cases e with
  | received _x _m =>
    simp only [sndState_agreed_noProc a a' _ h1, sndState_agreed_noProc a a' _ h2,
      acksNew_noProc a a' (noProc_prefix_received h2)]
  | _ =>
    simp only [sndState_agreed_noProc a a' _ h1, sndState_agreed_noProc a a' _ h2,
      outstandingSegments_noProc a a' h1, streamSend_noProc a a' h1]

theorem repairs_noProc (a a' : Agreed) {tr : List (Entry Message)} {x : Rx}
    (h : NoProc (proj tr ++ [.received x])) : repairs a tr x = repairs a' tr x := by
  unfold repairs
  simp only [lossEpisode_noProc a a' (noProc_append_left h), sndState_agreed_noProc a a' _ h,
    acksNew_noProc a a' h]

theorem sentOnce_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (i : Nat) (s : Tx) : sentOnce a tr i s = sentOnce a' tr i s := by
  unfold sentOnce
  have hs : ∀ j (g : Segment), streamSend a (proj (tr.take j)) g = streamSend a' (proj (tr.take j)) g :=
    fun j g => streamSend_noProc a a' (noProc_take h j) g
  have ho : ∀ l, sndState a (proj (tr.take l)) = sndState a' (proj (tr.take l)) :=
    fun l => sndState_agreed_noProc a a' _ (noProc_take h l)
  simp only [hs, ho]

theorem isProbe_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    isProbe a p s = isProbe a' p s := by
  unfold isProbe effectiveWindow; rw [sndState_agreed_noProc a a' p h]

theorem probesAnswered_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) :
    probesAnswered a p = probesAnswered a' p := by
  unfold probesAnswered
  rw [adoptedZero_noProc a a' h]
  have opens : ∀ k, ((withPrefix p).drop k).any (fun pe => opensWindow a pe.1 pe.2) =
      ((withPrefix p).drop k).any (fun pe => opensWindow a' pe.1 pe.2) := by
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    have same : ∀ pe ∈ (withPrefix p).drop k, opensWindow a pe.1 pe.2 = opensWindow a' pe.1 pe.2 := by
      rintro ⟨q, e⟩ hm
      cases e <;> simp only [opensWindow]
      rw [adoptedZero_noProc a a' (noProc_mem_withPrefix h (List.mem_of_mem_drop hm)).2]
    constructor
    · rintro ⟨pe, hm, hv⟩; exact ⟨pe, hm, (same pe hm) ▸ hv⟩
    · rintro ⟨pe, hm, hv⟩; exact ⟨pe, hm, (same pe hm).symm ▸ hv⟩
  simp only [opens]
  congr 3
  apply List.filter_congr
  rintro ⟨q, e⟩ hm
  simp only [effectiveProbe_noProc a a' (noProc_mem_withPrefix h hm).1]

theorem transmissions_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (y : UInt32) : transmissions a tr y = transmissions a' tr y := by
  unfold transmissions
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_prefixes h hm
  simp only [streamSend_noProc a a' h1, sndState_agreed_noProc a a' _ h2]

theorem stalledSince_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (y : UInt32) : stalledSince a tr y = stalledSince a' tr y := by
  unfold stalledSince
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_prefixes h hm
  simp only [streamSend_noProc a a' h1, sndState_agreed_noProc a a' _ h1,
    sndState_agreed_noProc a a' _ h2, zeroWindowRegime_agreed_noProc a a' h1, zeroWindowRegime_agreed_noProc a a' h2]

theorem probeTransmissions_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (y : UInt32) : probeTransmissions a tr y = probeTransmissions a' tr y := by
  unfold probeTransmissions
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_prefixes h hm
  simp only [streamSend_noProc a a' h1, sndState_agreed_noProc a a' _ h2,
    zeroWindowRegime_agreed_noProc a a' h1, zeroWindowRegime_agreed_noProc a a' h2]

theorem effectiveTransmissions_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (y : UInt32) :
    effectiveTransmissions a tr y = effectiveTransmissions a' tr y := by
  unfold effectiveTransmissions
  simp only [zeroWindowRegime_agreed_noProc a a' h, probeTransmissions_noProc a a' h,
    transmissions_noProc a a' h]

/-- No window waits for the peer while no segment is processed: our SYN is not
acknowledged, so the closed-window regime has not begun. -/
theorem windowWaits_noProc (a : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    windowWaits a tr = false := by
  simp [windowWaits, zeroWindowRegime, synAcked_noProc a _ h]

theorem isWindowProbe_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (s : Segment) : isWindowProbe a tr s = isWindowProbe a' tr s := by
  simp only [isWindowProbe, windowWaits_noProc a h, windowWaits_noProc a' h, Bool.false_and]

theorem probePutOff_noProc (a : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    probePutOff a tr = false := by
  rw [probePutOff, windowWaits_noProc a h, Bool.false_and]

theorem probeTimedOut_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) (i t : Nat) :
    probeTimedOut a tr i t ↔ probeTimedOut a' tr i t := by
  rw [probeTimedOut, probeTimedOut, probePutOff_noProc a (noProc_take h i), probePutOff_noProc a' (noProc_take h i)]

theorem windowProbes_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    windowProbes a tr = windowProbes a' tr := by
  unfold windowProbes
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  have before := (noProc_mem_prefixes h hm).1
  cases e <;> simp only [isWindowProbe_noProc a a' before, windowWaits_noProc a before, windowWaits_noProc a' before,
    probePutOff_noProc a before, probePutOff_noProc a' before]

theorem windowProbesAnswered_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    windowProbesAnswered a tr = windowProbesAnswered a' tr := by
  simp only [windowProbesAnswered, windowWaits_noProc a h, windowWaits_noProc a' h, Bool.false_and]

theorem windowProbesReached_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) (now : Nat)
    (th : Threshold) : windowProbesReached a tr now th = windowProbesReached a' tr now th := by
  induction th with
  | both b c ihb ihc => simp only [windowProbesReached, ihb, ihc]
  | _ => simp only [windowProbesReached, windowProbes_noProc a a' h]

theorem sameProbeStall_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) (k j : Nat) :
    sameProbeStall a tr k j ↔ sameProbeStall a' tr k j := by
  simp only [sameProbeStall, windowProbes_noProc a a' (noProc_take h k)]

theorem deferredRtoOrigin_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) : deferredRtoOrigin a tr = deferredRtoOrigin a' tr := by
  unfold deferredRtoOrigin
  refine foldl_congr_mem _ _ _ (fun pe hm previous => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨before, after⟩ := noProc_mem_prefixes h hm
  cases e <;> simp only [earliestOutstanding_noProc a a' before,
    earliestOutstanding_noProc a a' after, zeroWindowRegime_agreed_noProc a a' before,
    zeroWindowRegime_agreed_noProc a a' after, isWindowProbe_noProc a a' before]

theorem earliestRtoPosition_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) : earliestRtoPosition a tr = earliestRtoPosition a' tr := by
  simp only [earliestRtoPosition, earliestOutstanding_noProc a a' h, deferredRtoOrigin_noProc a a' h]

theorem ordinaryRtoStallSince_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (y : UInt32) :
    ordinaryRtoStallSince a tr y = ordinaryRtoStallSince a' tr y := by
  simp only [ordinaryRtoStallSince, deferredRtoOrigin_noProc a a' h, stalledSince_noProc a a' h]

theorem rtoStallSince_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (y : UInt32) : rtoStallSince a tr y = rtoStallSince a' tr y := by
  simp only [rtoStallSince, rtoProbeSince, zeroWindowRegime_agreed_noProc a a' h,
    ordinaryRtoStallSince_noProc a a' h, deferredRtoOrigin_noProc a a' h, probeTransmissions_noProc a a' h]

theorem retransmissionTimeouts_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (y : UInt32) :
    retransmissionTimeouts a tr y = retransmissionTimeouts a' tr y := by
  unfold retransmissionTimeouts
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_prefixes h hm
  cases e <;>
    simp only [earliestRtoPosition_noProc a a' h2, rtoCounts, rtoStallSince_noProc a a' h1,
      zeroWindowRegime_agreed_noProc a a' h1, zeroWindowRegime_agreed_noProc a a' h2,
      probesAnswered_noProc a a' h1, earliestOutstanding_noProc a a' h1]
  all_goals rfl

theorem reached_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (y : UInt32) (now : Nat) (th : Threshold) : reached a tr y now th = reached a' tr y now th := by
  induction th with
  | count _ => simp only [reached, effectiveTransmissions_noProc a a' h]
  | elapsed _ =>
    simp only [reached, rtoStallSince_noProc a a' h]
  | timeouts _ => simp only [reached, retransmissionTimeouts_noProc a a' h]
  | timeoutsAndElapsed _ _ =>
    simp only [reached, retransmissionTimeouts_noProc a a' h, rtoStallSince_noProc a a' h]
  | both b c ihb ihc => rw [reached_both, reached_both, ihb, ihc]

theorem thresholds_noProc (cfg : EndpointConfig) (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (y : UInt32) : thresholds cfg a tr y = thresholds cfg a' tr y := by
  simp only [thresholds, sndState_agreed_noProc a a' _ h, deferredRtoOrigin_noProc a a' h]

theorem userTimeoutExpiredAt_noProc (a a' : Agreed) {pre : List (Entry Message)}
    (h : NoProc (proj pre)) (t : Nat) : userTimeoutExpiredAt a pre t = userTimeoutExpiredAt a' pre t := by
  unfold userTimeoutExpiredAt
  simp only [probesAnswered_noProc a a' h, earliestRtoPosition_noProc a a' h,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a' (proj pre),
    retransmissionTimeouts_noProc a a' h, rtoStallSince_noProc a a' h,
    windowWaits_noProc a h, windowWaits_noProc a' h, Bool.false_and]

end TcpLayerTopHandshakeSynSentAgreedUserTimers
