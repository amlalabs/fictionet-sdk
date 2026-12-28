import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common

/-! # Retransmission, loss and timer values under `Same`

The values of `rfc/tcp` that the retransmission thresholds (RFC 9293 section
3.8.3), the user timeout (section 3.10.8), zero-window probing (section
3.8.6.1), Karn's rule (RFC 6298 section 3) and loss recovery (RFC 5681 section
4.3) read are the same under `a` and `a'` on a log they read the same:
`acksNew`, `outstandingSegments`, `lossEpisode`, `repairs`, `sentOnce`,
`isProbe`, `probesAnswered`, `transmissions`, `stalledSince`,
`probeTransmissions`, `effectiveTransmissions`, `reached`, `thresholds` and
`userTimeoutExpiredAt`. Each proof unfolds the `rfc/tcp` definition and
rewrites its callees with `TcpLayerTopAgreedSameUserCommon`.
-/

open TcpProtoSpec TcpLayerTopAgreedSameBase TcpLayerTopAgreedSameUserCommon

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameUserTimers

variable {Message : Type}

variable {a a' : Agreed}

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
theorem same_prefix_received {q : List (Entry Message)} {x : Rx} {m : RecvMore}
    (h : Same a a' (proj (q ++ [.received x m]))) : Same a a' (proj q ++ [.received x]) := by
  rwa [proj_append, proj_singleton_received] at h

theorem acksNew_same (a a' : Agreed) {p : List Event} {x : Rx} (h : Same a a' (p ++ [.received x])) :
    acksNew a p x = acksNew a' p x := by
  unfold acksNew
  rw [sndState_agreed_same a a' p (same_append_left h), sndState_agreed_same a a' _ h]

theorem outstandingSegments_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : outstandingSegments a tr = outstandingSegments a' tr := by
  unfold outstandingSegments
  simp only [sndState_agreed_same a a' (proj tr) h]
  congr 2
  refine filterMap_congr_mem _ _ _ (fun pe hm => ?_)
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_prefixes h hm).1
  simp only [streamSend_same a a' h1]

theorem lossEpisode_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    lossEpisode a tr = lossEpisode a' tr := by
  unfold lossEpisode
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_prefixes h hm
  cases e with
  | received _x _m =>
    simp only [sndState_agreed_same a a' _ h1, sndState_agreed_same a a' _ h2,
      acksNew_same a a' (same_prefix_received h2)]
  | _ =>
    simp only [sndState_agreed_same a a' _ h1, sndState_agreed_same a a' _ h2,
      outstandingSegments_same a a' h1, streamSend_same a a' h1]

theorem repairs_same (a a' : Agreed) {tr : List (Entry Message)} {x : Rx}
    (h : Same a a' (proj tr ++ [.received x])) : repairs a tr x = repairs a' tr x := by
  unfold repairs
  simp only [lossEpisode_same a a' (same_append_left h), sndState_agreed_same a a' _ h,
    acksNew_same a a' h]

theorem sentOnce_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (i : Nat) (s : Tx) : sentOnce a tr i s = sentOnce a' tr i s := by
  unfold sentOnce
  have hs : ∀ j (g : Segment), streamSend a (proj (tr.take j)) g = streamSend a' (proj (tr.take j)) g :=
    fun j g => streamSend_same a a' (same_take h j) g
  have ho : ∀ l, sndState a (proj (tr.take l)) = sndState a' (proj (tr.take l)) :=
    fun l => sndState_agreed_same a a' _ (same_take h l)
  simp only [hs, ho]

theorem isProbe_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    isProbe a p s = isProbe a' p s := by
  unfold isProbe effectiveWindow; rw [sndState_agreed_same a a' p h]

/-- A processed ACK that opens the window does so for both agreements. -/
theorem opensWindow_same (a a' : Agreed) {p : List Event} {e : Event} (h : Same a a' (p ++ [e])) :
    opensWindow a p e = opensWindow a' p e := by
  cases e <;> simp only [opensWindow]
  rw [adoptedZero_same a a' h]

theorem probesAnswered_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    probesAnswered a p = probesAnswered a' p := by
  unfold probesAnswered
  rw [adoptedZero_same a a' h]
  have opens : ∀ k, ((withPrefix p).drop k).any (fun pe => opensWindow a pe.1 pe.2) =
      ((withPrefix p).drop k).any (fun pe => opensWindow a' pe.1 pe.2) := by
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    have same : ∀ pe ∈ (withPrefix p).drop k, opensWindow a pe.1 pe.2 = opensWindow a' pe.1 pe.2 := by
      rintro ⟨q, e⟩ hm
      exact opensWindow_same a a' (same_mem_withPrefix h (List.mem_of_mem_drop hm)).2
    constructor
    · rintro ⟨pe, hm, hv⟩; exact ⟨pe, hm, (same pe hm) ▸ hv⟩
    · rintro ⟨pe, hm, hv⟩; exact ⟨pe, hm, (same pe hm).symm ▸ hv⟩
  simp only [opens]
  congr 3
  apply List.filter_congr
  rintro ⟨q, e⟩ hm
  simp only [effectiveProbe_same a a' (same_mem_withPrefix h hm).1]

/-- Text or the FIN waits for a closed window for both agreements. -/
theorem windowWaits_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    windowWaits a tr = windowWaits a' tr := by
  unfold windowWaits
  simp only [zeroWindowRegime_agreed_same a a' h, earliestOutstanding_same a a' h,
    queued_same a a' h]

theorem isWindowProbe_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (s : Segment) : isWindowProbe a tr s = isWindowProbe a' tr s := by
  unfold isWindowProbe
  rw [windowWaits_same a a' h, sndState_agreed_same a a' _ h]

theorem deferredRtoOrigin_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : deferredRtoOrigin a tr = deferredRtoOrigin a' tr := by
  unfold deferredRtoOrigin
  refine foldl_congr_mem _ _ _ (fun pe hm previous => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨before, after⟩ := same_mem_prefixes h hm
  cases e <;> simp only [earliestOutstanding_same a a' before,
    earliestOutstanding_same a a' after, zeroWindowRegime_agreed_same a a' before,
    zeroWindowRegime_agreed_same a a' after, isWindowProbe_same a a' before]

theorem probePutOff_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    probePutOff a tr = probePutOff a' tr := by
  rw [probePutOff, probePutOff, windowWaits_same a a' h, deferredRtoOrigin_same a a' h]

theorem probeTimedOut_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr)) (i t : Nat) :
    probeTimedOut a tr i t ↔ probeTimedOut a' tr i t := by
  rw [probeTimedOut, probeTimedOut, probePutOff_same a a' (same_take h i)]

theorem windowProbesAnswer_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : windowProbesAnswer a tr = windowProbesAnswer a' tr := by
  unfold windowProbesAnswer
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_prefixes h hm
  cases e with
  | sent x m => simp only [isWindowProbe_same a a' h1]
  | received r m => simp only [opensWindow_same a a' (same_prefix_received h2)]
  | lowerDeferred => simp only [windowWaits_same a a' h1]
  | _ => rfl

theorem windowProbesAnswered_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : windowProbesAnswered a tr = windowProbesAnswered a' tr := by
  unfold windowProbesAnswered
  rw [windowWaits_same a a' h, windowProbesAnswer_same a a' h]

theorem windowProbes_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    windowProbes a tr = windowProbes a' tr := by
  unfold windowProbes
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, -⟩ := same_mem_prefixes h hm
  cases e with
  | sent x m => simp only [isWindowProbe_same a a' h1]
  | lowerDeferred => simp only [windowWaits_same a a' h1]
  | probeExpired | timerExpired => simp only [probePutOff_same a a' h1]
  | _ => rfl

theorem windowProbesReached_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (now : Nat) (th : Threshold) :
    windowProbesReached a tr now th = windowProbesReached a' tr now th := by
  induction th with
  | both b c ihb ihc => simp only [windowProbesReached, ihb, ihc]
  | _ => simp only [windowProbesReached, windowProbes_same a a' h]

theorem sameProbeStall_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (k j : Nat) : sameProbeStall a tr k j ↔ sameProbeStall a' tr k j := by
  unfold sameProbeStall
  rw [windowProbes_same a a' (same_take h k)]

theorem transmissions_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (y : UInt32) : transmissions a tr y = transmissions a' tr y := by
  unfold transmissions
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_prefixes h hm
  simp only [streamSend_same a a' h1, sndState_agreed_same a a' _ h2]

theorem stalledSince_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (y : UInt32) : stalledSince a tr y = stalledSince a' tr y := by
  unfold stalledSince
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_prefixes h hm
  simp only [streamSend_same a a' h1, sndState_agreed_same a a' _ h1,
    sndState_agreed_same a a' _ h2, zeroWindowRegime_agreed_same a a' h1, zeroWindowRegime_agreed_same a a' h2]

theorem probeTransmissions_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (y : UInt32) : probeTransmissions a tr y = probeTransmissions a' tr y := by
  unfold probeTransmissions
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_prefixes h hm
  simp only [streamSend_same a a' h1, sndState_agreed_same a a' _ h2,
    zeroWindowRegime_agreed_same a a' h1, zeroWindowRegime_agreed_same a a' h2]

theorem effectiveTransmissions_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (y : UInt32) :
    effectiveTransmissions a tr y = effectiveTransmissions a' tr y := by
  unfold effectiveTransmissions
  simp only [zeroWindowRegime_agreed_same a a' h, probeTransmissions_same a a' h,
    transmissions_same a a' h]

theorem earliestRtoPosition_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : earliestRtoPosition a tr = earliestRtoPosition a' tr := by
  simp only [earliestRtoPosition, earliestOutstanding_same a a' h, deferredRtoOrigin_same a a' h]

theorem ordinaryRtoStallSince_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (y : UInt32) :
    ordinaryRtoStallSince a tr y = ordinaryRtoStallSince a' tr y := by
  simp only [ordinaryRtoStallSince, deferredRtoOrigin_same a a' h, stalledSince_same a a' h]

theorem rtoStallSince_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (y : UInt32) : rtoStallSince a tr y = rtoStallSince a' tr y := by
  simp only [rtoStallSince, rtoProbeSince, zeroWindowRegime_agreed_same a a' h,
    ordinaryRtoStallSince_same a a' h, deferredRtoOrigin_same a a' h, probeTransmissions_same a a' h]

theorem retransmissionTimeouts_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (y : UInt32) :
    retransmissionTimeouts a tr y = retransmissionTimeouts a' tr y := by
  unfold retransmissionTimeouts
  refine foldl_congr_mem _ _ _ (fun pe hm acc => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_prefixes h hm
  cases e <;>
    simp only [earliestRtoPosition_same a a' h2, rtoCounts, rtoStallSince_same a a' h1,
      zeroWindowRegime_agreed_same a a' h1, zeroWindowRegime_agreed_same a a' h2,
      probesAnswered_same a a' h1, earliestOutstanding_same a a' h1]
  all_goals rfl

theorem reached_same (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (y : UInt32) (now : Nat) (th : Threshold) : reached a tr y now th = reached a' tr y now th := by
  induction th with
  | count _ => simp only [reached, effectiveTransmissions_same a a' h]
  | elapsed _ =>
    simp only [reached, rtoStallSince_same a a' h]
  | timeouts _ => simp only [reached, retransmissionTimeouts_same a a' h]
  | timeoutsAndElapsed _ _ =>
    simp only [reached, retransmissionTimeouts_same a a' h, rtoStallSince_same a a' h]
  | both b c ihb ihc => rw [reached_both, reached_both, ihb, ihc]

theorem thresholds_same (cfg : EndpointConfig) (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (y : UInt32) : thresholds cfg a tr y = thresholds cfg a' tr y := by
  simp only [thresholds, sndState_agreed_same a a' _ h, deferredRtoOrigin_same a a' h]

theorem userTimeoutExpiredAt_same (a a' : Agreed) {pre : List (Entry Message)}
    (h : Same a a' (proj pre)) (t : Nat) : userTimeoutExpiredAt a pre t = userTimeoutExpiredAt a' pre t := by
  unfold userTimeoutExpiredAt
  simp only [probesAnswered_same a a' h, earliestRtoPosition_same a a' h,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a' (proj pre),
    retransmissionTimeouts_same a a' h, rtoStallSince_same a a' h, windowWaits_same a a' h,
    windowProbesAnswered_same a a' h, windowProbes_same a a' h]

end TcpLayerTopAgreedSameUserTimers
