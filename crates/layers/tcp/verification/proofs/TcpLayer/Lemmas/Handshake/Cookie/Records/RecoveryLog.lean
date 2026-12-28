import TcpLayer.Lemmas.Handshake.Cookie.TraceBase
import TcpLayer.Lemmas.Handshake.Cookie.TraceState
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx

/-!
# The recovery observers of a cookie connection's log

RFC 4987 section 3.6: the record of a cookie connection logs, after its
listener entries (`ListenEntry`: no protocol event, no timer, no hand-off
below, no loss), the rebuilt <SYN> `r` and the rebuilt <SYN,ACK> `s`. The
loss-recovery observers of `RowRecovery` read that log as follows.

* `quiet_of_listen`: a listener entry is quiet for the recovery observers.
* `deferredRtoOrigin_none_of`: a log with no hand-off held below
  (`lowerDeferred`) has no deferred RTO origin (RFC 6298 section 5).
* `rtoRecoveryPoint_none_of`: a log with no retransmission timeout has no
  post-RTO RecoveryPoint (RFC 6675 section 5.1).
* `newRenoRecoveryEnd_snoc_sent`, `newRenoRecoveryEnd_seated`: NewReno's
  `recover` starts at the ISS (RFC 6582 section 3.2): our first <SYN> (here
  the rebuilt <SYN,ACK>) puts the end of the protected range at ISS + 1.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowRecovery

set_option autoImplicit false

namespace TcpLayerCookieRecords

/-- A listener entry is quiet for the recovery observers. -/
theorem quiet_of_listen {e : Entry Msg} (h : TcpLayerCookieTrace.ListenEntry e) : Quiet e := by
  refine ⟨Or.inl (TcpLayerCookieTrace.ListenEntry.event h), fun t he => ?_, fun t q b he => ?_,
    fun t q he => ?_⟩ <;> subst he <;> exact h

/-- A log with no hand-off held below has no deferred RTO origin. -/
theorem deferredRtoOrigin_none_of (a : Agreed) (tr : List (Entry Msg))
    (h : ∀ e ∈ tr, ∀ t q b, e ≠ .lowerDeferred t q b) : deferredRtoOrigin a tr = none := by
  unfold deferredRtoOrigin
  refine TcpLayerCookieTrace.foldl_inv (fun acc : Option DeferredSend => acc = none) _ _ _ rfl ?_
  rintro ⟨pre, e⟩ he acc hacc
  have hel : e ∈ tr := TcpLayerCookieTrace.prefixes_mem he
  subst hacc
  cases e with
  | lowerDeferred t q b => exact absurd rfl (h _ hel t q b)
  | sent x m => dsimp only; split <;> rfl
  | received r m =>
    dsimp only
    split
    · rfl
    · split
      · split <;> rfl
      · rfl
  | wire w => cases w <;> rfl
  | _ => rfl

/-- A log with no retransmission timeout has no post-RTO RecoveryPoint. -/
theorem rtoRecoveryPoint_none_of (a : Agreed) (tr : List (Entry Msg))
    (h : ∀ e ∈ tr, ∀ t, e ≠ .timerExpired t) : rtoRecoveryPoint a tr = none := by
  unfold rtoRecoveryPoint
  refine TcpLayerCookieTrace.foldl_inv (fun acc : Option UInt32 => acc = none) _ _ _ rfl ?_
  rintro ⟨pre, e⟩ he acc hacc
  have hel : e ∈ tr := TcpLayerCookieTrace.prefixes_mem he
  subst hacc
  cases e with
  | timerExpired t => exact absurd rfl (h _ hel t)
  | received r m => rfl
  | _ => rfl

/-- NewReno's recovery end after one of our segments: our first <SYN> sets it
one past its sequence number. -/
theorem newRenoRecoveryEnd_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (x : Tx)
    (m : SendMore) :
    newRenoRecoveryEnd a (tr ++ [.sent x m]) =
      if (sndState a (proj tr)).iss.isNone && x.seg.isSyn then some (x.seg.header.seq + 1)
      else newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **NewReno's recovery end of the seated log**: the listener's entries and
the rebuilt <SYN> leave none, and the rebuilt <SYN,ACK> sets it to ISS + 1. -/
theorem newRenoRecoveryEnd_seated (a : Agreed) {tr : List (Entry Msg)}
    (clean : ∀ e ∈ tr, TcpLayerCookieTrace.ListenEntry e) {r : Rx} {s : Tx} {y : Rx}
    (sh : TcpLayerCookieTrace.Shape r s y) (rm : RecvMore) (sm : SendMore) :
    newRenoRecoveryEnd a (tr ++ [.received r rm, .sent s sm]) = some (s.seg.header.seq + 1) := by
  have h0 : newRenoRecoveryEnd a tr = none := by
    have h := append_of_snoc Quiet (newRenoRecoveryEnd a)
      (fun tr e q => newRenoRecoveryEnd_snoc_quiet a tr e q) [] tr
      (fun e he => quiet_of_listen (clean e he))
    rw [List.nil_append] at h
    rw [h]
    rfl
  have hp : proj tr = [] := TcpLayerCookieTrace.proj_listen clean
  have h1 : newRenoRecoveryEnd a (tr ++ [.received r rm]) = none := by
    rw [newRenoRecoveryEnd_snoc_received, h0, hp]
    have hack : acksNew a [] r = false := by
      unfold acksNew
      rw [List.nil_append, TcpLayerCookieTrace.sndState_r]
      exact TcpLayerTopHandshakePreEstRxTrace.lt32_self_false _
    have hdup : isDuplicateAck a [] r = false := by
      simp [isDuplicateAck, sh.r_flags, Cookie.synOnly]
    simp [hack, hdup]
  rw [show tr ++ [Entry.received r rm, .sent s sm] = (tr ++ [.received r rm]) ++ [.sent s sm] by
      simp, newRenoRecoveryEnd_snoc_sent, h1]
  have hp1 : proj (tr ++ [Entry.received r rm]) = [.received r] := by
    rw [TcpLayerCookieTrace.proj_listen_append clean]; rfl
  have hsyn : s.seg.isSyn = true := by
    simp [Segment.isSyn, sh.s_flags, Cookie.synAckOnly]
  rw [hp1, TcpLayerCookieTrace.sndState_r, hsyn]
  rfl

#print axioms quiet_of_listen
#print axioms deferredRtoOrigin_none_of
#print axioms rtoRecoveryPoint_none_of
#print axioms newRenoRecoveryEnd_snoc_sent
#print axioms newRenoRecoveryEnd_seated

end TcpLayerCookieRecords
