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

theorem probesAnswered_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    probesAnswered a p = probesAnswered a' p := by
  unfold probesAnswered
  rw [adoptedZero_same a a' h]
  have probeFilters :
      (withPrefix p).filter (fun pe => match pe.2 with
        | .sent x => isEffProbe a pe.1 x.seg
        | _ => false) =
      (withPrefix p).filter (fun pe => match pe.2 with
        | .sent x => isEffProbe a' pe.1 x.seg
        | _ => false) := by
    apply List.filter_congr
    intro pe hm
    obtain ⟨q, e⟩ := pe
    have h1 := (same_mem_withPrefix h hm).1
    simp only [effectiveProbe_same a a' h1]
  exact congrArg (fun xs : List (List Event × Event) => adoptedZero a' p &&
    match xs.getLast? with
    | none => false
    | some last => ((withPrefix p).drop (last.1.length + 1)).any fun pe =>
        match pe.2 with
        | .received r => r.seg.header.flags.ack && r.d.action == .process
        | _ => false) probeFilters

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

theorem deferredRtoOrigin_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : deferredRtoOrigin a tr = deferredRtoOrigin a' tr := by
  unfold deferredRtoOrigin
  refine foldl_congr_mem _ _ _ (fun pe hm previous => ?_) _
  obtain ⟨q, e⟩ := pe
  obtain ⟨before, after⟩ := same_mem_prefixes h hm
  cases e <;> simp only [earliestOutstanding_same a a' before,
    earliestOutstanding_same a a' after, zeroWindowRegime_agreed_same a a' before,
    zeroWindowRegime_agreed_same a a' after]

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
      probesAnswered_same a a' h1]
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
    retransmissionTimeouts_same a a' h, ordinaryRtoStallSince_same a a' h]

end TcpLayerTopAgreedSameUserTimers
