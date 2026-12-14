import TcpLayer.Lemmas.Row.Path.SizeRefusal.Effect
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Input.Observers

/-! # The congestion record after a lost segment's `.sent`

A size refusal taken as a lost segment logs IP's refusal
`.sizeRefusal t L`, the reduction `.wire (.pathMtuReduced t L)`, the segment
as `.sent tx more`, then the congestion record `.congestion t c` when a
congestion state is in force. The record follows the `.sent`, which is not a
reaction (`Entry.isReaction`), so `.sent` is the record's `lastTrigger` and
`CongestionStepOk` asks only that cwnd and ssthresh are not raised (its last
match arm; RFC 5681 section 3: "a TCP MUST NOT be more aggressive than the
following algorithms allow").

* `smssCap_snoc_sent`: a segment without SYN keeps the SMSS cap.
* `congestion_record_after_send`: the record after any `.sent` is a valid
  congestion step.
* `congestion_record_after_lost_send`: the same after the refusal, the
  reduction and the `.sent`.
* `congestionRecordsOk_after_lost_send`: `CongestionRecordsOk` carries over
  the record.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- A segment sent without SYN keeps the SMSS cap: it is no received segment,
no SYN of ours, no path event and no user call. -/
theorem smssCap_snoc_sent {M : Type} (cfg : LocalConfig) (net : Network) (a : Agreed)
    (tr : List (Entry M)) (tx : Tx) (more : SendMore) (notSyn : tx.seg.isSyn = false) :
    smssCap cfg net a (tr ++ [.sent tx more]) = smssCap cfg net a tr := by
  have projected : proj (tr ++ [.sent tx more]) = proj tr ++ [.sent tx] := by
    unfold proj
    rw [List.filterMap_append]
    rfl
  have rx : rxs (proj tr ++ [.sent tx]) = rxs (proj tr) := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have syns : ourSyns (proj tr ++ [.sent tx]) = ourSyns (proj tr) := by
    simp [ourSyns, txs, List.filterMap_append, Event.tx?, notSyn]
  have peers : peerSyns (proj tr ++ [.sent tx]) = peerSyns (proj tr) := by
    simp [peerSyns, rx, TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.findSome?_append]
  have stamps : tsOkNow a (proj tr ++ [.sent tx]) = tsOkNow a (proj tr) := by
    simp [tsOkNow, handshakeSeen, peerSyn, rx, syns, peers]
  have sendMss : sendMssNow net.version a (proj tr ++ [.sent tx]) =
      sendMssNow net.version a (proj tr) := by
    simp [sendMssNow, peerSyn, rx]
  have path : pathLimit (cfg.pathVersion net.version) (proj tr ++ [.sent tx]) =
      pathLimit (cfg.pathVersion net.version) (proj tr) := by
    simp only [pathLimit, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have route : routeOptionFloor net (tr ++ [.sent tx more]) = routeOptionFloor net tr := by
    simp [routeOptionFloor, userRoute, returnRoutes, lastCall, List.filterMap_append]
  unfold smssCap
  rw [projected, sendMss, stamps, path, route]

/-- The congestion record right after a `.sent` is a valid congestion step:
the `.sent` is its last trigger, so the window and threshold are not raised,
and the SMSS fits the cap and the previous SMSS. -/
theorem congestion_record_after_send {M : Type}
    (cfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry M))
    (tx : Tx) (more : SendMore) (previous current : CongestionVars)
    (before : congestionNow tr = some previous)
    (window : current.cwnd ≤ previous.cwnd) (threshold : current.ssthresh ≤ previous.ssthresh)
    (smssCapOk : current.smss ≤ smssCap cfg net a (tr ++ [.sent tx more]))
    (smss : current.smss ≤ previous.smss) :
    CongestionRecordOk cfg net a (tr ++ [.sent tx more]) current := by
  let sent : Entry M := .sent tx more
  have previousAt : congestionNow (tr ++ [sent]) = some previous := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (fun time fields h => by
        change Entry.sent tx more = Entry.congestion time fields at h
        cases h)
      (fun time fields h => by
        change Entry.sent tx more = Entry.idleRestart time fields at h
        cases h)]
    exact before
  have trigger : lastTrigger (tr ++ [sent]) = some (tr.length, sent) :=
    TcpLayerTopDataProcTail.lastTrigger_append_head_react tr sent [] rfl (fun _ h => by cases h)
  have tail : (tr ++ [sent]).drop (tr.length + 1) = [] :=
    TcpLayerTopDataProcTail.drop_append_head_react tr sent []
  refine ⟨?_, smssCapOk, ?_⟩
  · unfold CongestionStepOk
    rw [previousAt]
    refine ⟨Or.inl threshold, ?_⟩
    rw [trigger]
    dsimp only
    rw [tail]
    exact ⟨window, threshold⟩
  · intro old known
    have same := Option.some.inj (known.symm.trans previousAt)
    subst old
    exact Or.inl smss

/-- The congestion record after IP's refusal, the reduction and the lost
segment's `.sent` is a valid congestion step. -/
theorem congestion_record_after_lost_send {M : Type}
    (cfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry M))
    (t limit : Nat) (tx : Tx) (more : SendMore) (previous current : CongestionVars)
    (before : congestionNow tr = some previous)
    (window : current.cwnd ≤ previous.cwnd) (threshold : current.ssthresh ≤ previous.ssthresh)
    (smssCapOk : current.smss ≤ smssCap cfg net a
      (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more]))
    (smss : current.smss ≤ previous.smss) :
    CongestionRecordOk cfg net a
      (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more]) current := by
  have split : tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more] =
      (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)]) ++ [.sent tx more] := by
    simp
  have reduced : congestionNow (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)]) =
      some previous := by
    rw [show tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)] =
        (tr ++ [.sizeRefusal t limit]) ++ [.wire (.pathMtuReduced t limit)] by simp,
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
        (fun _ _ h => by cases h) (fun _ _ h => by cases h),
      congestionNow_snoc_input]
    exact before
  rw [split] at smssCapOk ⊢
  exact congestion_record_after_send cfg net a _ tx more previous current reduced window
    threshold smssCapOk smss

/-- `CongestionRecordsOk` carries over the congestion record after the lost
segment's `.sent`. -/
theorem congestionRecordsOk_after_lost_send {M : Type}
    (cfg : LocalConfig) (p : RtoProfile) (net : Network) (a : Agreed) (tr : List (Entry M))
    (t limit : Nat) (tx : Tx) (more : SendMore) (current : CongestionVars)
    (records : CongestionRecordsOk cfg p net a
      (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more]))
    (record : CongestionRecordOk cfg net a
      (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more]) current) :
    CongestionRecordsOk cfg p net a
      ((tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more]) ++
        [.congestion t current]) :=
  records.snoc_nonSend (fun _ _ h => by cases h)
    (fun _ _ same => by cases same; exact record)

end TcpLayerSizeRefusal
