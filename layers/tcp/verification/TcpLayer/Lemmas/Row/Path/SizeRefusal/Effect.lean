import FictionetLayerTcp
import RfcFormTcpReading
import Endpoints
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.React.Cong.NoPending
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Rfc.React.Trace.EndpointTraceUntimedSnocNonWireReact
import TcpLayer.Lemmas.Data.Rfc.React.Trace.ReactionEndSnocReactionEqOrEnd
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Write

/-! # The connection's log after a size refusal that lowers its path limit

A `pathLimited` event logs `.wire (.pathMtuReduced t limit)` on the
connection (after `.sent tx more` when the refused segment counts as lost):
IP's MMS_S fell to `limit` (RFC 9293 section 3.7.1; RFC 1191 section 6.4:
"The TCP layer must track the PMTU for the destination of a connection").
The SMSS the cut leaves is recorded by a `.congestion t current` entry
right after it. These lemmas read that log:

* `smssCap_append_size_reduction`: the SMSS cap after the cut.
* `SegmentLimitWrite.congestion_le_smssCap`: the native SMSS after the
  write fits that cap.
* `size_reduction_no_congestion_before_established`: before ESTABLISHED
  there is no congestion record to follow.
* `congestion_record_after_size_reduction`: the congestion record is a
  valid step after the cut.
* `size_reduction_congestion_trace`: the endpoint trace and its pending
  obligations carry over the cut and its record.
* `size_reduction_protocol_fields`: the cut changes no protocol state.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- A path-limit cut caps the SMSS while keeping the handshake and route observations. -/
theorem smssCap_append_size_reduction {M : Type} (cfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) :
    smssCap cfg net a (tr ++ [.wire (.pathMtuReduced t limit)]) =
      min (smssCap cfg net a tr)
        (limit - (fixedHeaderLen + (if tsOkNow a (proj tr) then 12 else 0)) - routeOptionFloor net tr) := by
  let reduction : Event := .pathMtuReduced t limit
  have projected : proj (tr ++ [.wire reduction]) = proj tr ++ [reduction] := by
    unfold proj
    rw [List.filterMap_append]
    rfl
  have rx : rxs (proj tr ++ [reduction]) = rxs (proj tr) := by
    simp [rxs, reduction, List.filterMap_append, Event.rx?]
  have tx : txs (proj tr ++ [reduction]) = txs (proj tr) := by
    simp [txs, reduction, List.filterMap_append, Event.tx?]
  have peers : peerSyns (proj tr ++ [reduction]) = peerSyns (proj tr) := by
    simp [peerSyns, rx, TcpLayerTopHandshakeReclaim.withPrefix_snoc, reduction,
      List.findSome?_append]
  have stamps : tsOkNow a (proj tr ++ [reduction]) = tsOkNow a (proj tr) := by
    simp [tsOkNow, handshakeSeen, peerSyn, ourSyns, rx, tx, peers]
  have sendMss : sendMssNow net.version a (proj tr ++ [reduction]) =
      sendMssNow net.version a (proj tr) := by
    simp [sendMssNow, peerSyn, rx]
  have route : routeOptionFloor net (tr ++ [.wire reduction]) = routeOptionFloor net tr := by
    simp [routeOptionFloor, userRoute, returnRoutes, lastCall_append, lastCall, List.filterMap_append]
  change smssCap cfg net a (tr ++ [.wire reduction]) = _
  unfold smssCap
  rw [projected, sendMss, stamps, route]
  simp only [pathLimit, List.foldl_append, List.foldl_cons, List.foldl_nil, reduction, effSndMss]
  omega

/-- The native SMSS after a written size refusal fits the SMSS cap of the
log with the cut, on a route without options. -/
theorem SegmentLimitWrite.congestion_le_smssCap {B E M : Type} {row after : conn.Conn B E}
    {cap options : Nat} (write : SegmentLimitWrite row after cap options)
    (cfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (oldCap : row.congestion.mss.val ≤ smssCap cfg net a tr)
    (optionBytes : options = if tsOkNow a (proj tr) then 12 else 0)
    (route : routeOptionFloor net tr = 0) :
    after.congestion.mss.val ≤ smssCap cfg net a (tr ++ [.wire (.pathMtuReduced t cap)]) := by
  rw [write.congestion_mss_val, smssCap_append_size_reduction, optionBytes, route, Nat.sub_zero,
    fixedHeaderLen]
  omega

/-- Before ESTABLISHED the log has no congestion record, the cut included. -/
theorem size_reduction_no_congestion_before_established {M Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    {t limit : Nat} {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (preEstablished : established a (proj tr) ≠ true) :
    congestionNow (tr ++ [.wire (.pathMtuReduced t limit)]) = none := by
  have pending : established a (proj tr) = false := Bool.eq_false_iff.mpr preEstablished
  have noneBefore := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
    trace.congestion_records pending tr.length
  rw [List.take_length] at noneBefore
  rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intros; intro h; cases h)
      (by intros; intro h; cases h)]
  exact noneBefore

/-- The congestion record right after the cut is a valid congestion step:
the window and threshold are not raised, and the SMSS fits the new cap. -/
theorem congestion_record_after_size_reduction {M : Type}
    (cfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry M))
    (t limit : Nat) (previous current : CongestionVars)
    (before : congestionNow tr = some previous)
    (window : current.cwnd ≤ previous.cwnd) (threshold : current.ssthresh ≤ previous.ssthresh)
    (smssCapOk : current.smss ≤ smssCap cfg net a (tr ++ [.wire (.pathMtuReduced t limit)]))
    (smss : current.smss ≤ previous.smss) :
    CongestionRecordOk cfg net a (tr ++ [.wire (.pathMtuReduced t limit)]) current := by
  let reduction : Entry M := .wire (.pathMtuReduced t limit)
  have previousAt : congestionNow (tr ++ [reduction]) = some previous := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (fun time fields h => by
        change Entry.wire (.pathMtuReduced t limit) = Entry.congestion time fields at h
        cases h)
      (fun time fields h => by
        change Entry.wire (.pathMtuReduced t limit) = Entry.idleRestart time fields at h
        cases h)]
    exact before
  have trigger : lastTrigger (tr ++ [reduction]) = some (tr.length, reduction) :=
    TcpLayerTopDataProcTail.lastTrigger_append_head_react tr reduction [] rfl (fun _ h => by cases h)
  have tail : (tr ++ [reduction]).drop (tr.length + 1) = [] :=
    TcpLayerTopDataProcTail.drop_append_head_react tr reduction []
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

/-- The endpoint trace and its pending obligations carry over the cut and
its congestion record. -/
theorem size_reduction_congestion_trace {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t limit : Nat)
    (previous current : CongestionVars)
    (before : congestionNow tr = some previous)
    (window : current.cwnd ≤ previous.cwnd)
    (time : ∀ entry ∈ tr, entry.time ≤ t)
    (record : CongestionRecordOk (cfgOf secret) net a
      (tr ++ [.wire (.pathMtuReduced t limit)]) current)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.pathMtuReduced t limit)]) reopened staleOffer handedOff cookie)
    (pending : NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.pathMtuReduced t limit)]) reopened (cookie := cookie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      ((tr ++ [.wire (.pathMtuReduced t limit)]) ++ [.congestion t current]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a
      ((tr ++ [.wire (.pathMtuReduced t limit)]) ++ [.congestion t current]) reopened (cookie := cookie) := by
  let path : List (Entry M) := tr ++ [.wire (.pathMtuReduced t limit)]
  have lastWire : path[tr.length]? = some (.wire (.pathMtuReduced t limit)) := by
    simp [path]
  have earlierBurst (j : Nat) (x : Rx) (m : RecvMore)
      (received : path[j]? = some (.received x m)) : reactionEnd path j < path.length := by
    have index := (List.getElem?_eq_some_iff.mp received).1
    have earlier : j < tr.length := by
      by_contra late
      have same : j = tr.length := by simp [path] at index; omega
      rw [same, lastWire] at received
      cases received
    have stop := TcpLayerTopDataRfcReactTrace.reactionEnd_le_of_nonReaction earlier lastWire rfl
    have pathLength : path.length = tr.length + 1 := by simp [path]
    omega
  have prior : congestionNow path = some previous := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)]
    exact before
  refine ⟨?_, TcpLayerTopDataGeneralGoReactCong.noPending_snoc_reaction pending rfl⟩
  rcases pending with ⟨reset, close, _, report, closeCall, r2, _, _, _, _, userTo, _⟩
  apply TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
    (e := .congestion t current)
  · exact Or.inr (Or.inl ⟨t, current, rfl⟩)
  · exact trace
  · intro entry member
    change entry ∈ path at member
    rcases List.mem_append.mp member with member | member
    · exact time entry member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      exact Nat.le_refl _
  · intro i last
    exact ⟨fun x m found action => False.elim (by have := reset i x m found action; omega),
      fun time cause found finished => False.elim (by have := close i time cause found finished; omega)⟩
  · intro i time ic last found soft flight enabled
    have := report i time ic found soft flight enabled
    omega
  · intro i time last found y earliest retries bound reached unanswered
    have := r2 i time found y earliest retries bound reached unanswered
    omega
  · exact closeCall
  · exact userTo
  · intro i time last found _
    have pathClosed : path[i]? = some (.wire (.closed time .timeout)) := found
    change i + 1 = path.length at last
    have tailIndex : i = tr.length := by simp [path] at last; omega
    rw [tailIndex, lastWire] at pathClosed
    cases pathClosed
  · intro time sample impossible
    cases impossible
  · intro time vars same
    cases same
    exact record
  · intro time vars same i j seg more rx info _ _ _ found endAt _ _
    exact False.elim (Nat.ne_of_lt (earlierBurst j rx info found) endAt)
  · intro time vars same i x m _ _ _ _ _ _ old known
    cases same
    have eq := Option.some.inj (known.symm.trans prior)
    subst old
    exact Nat.le_trans window (Nat.le_add_right _ _)
  · intro time vars same i j seg more rx info _ _ _ k _ _ _ _ _ x m found endAt _ _
    exact False.elim (Nat.ne_of_lt (earlierBurst j x m found) endAt)
  · intro time ipv6 kind code impossible
    cases impossible
  · intro time kind impossible
    cases impossible

/-- The cut changes no protocol state: send and receive state, SYNs, FINs,
TIME-WAIT, owed replies and the phase read as before it. -/
theorem size_reduction_protocol_fields {M : Type}
    (a : Agreed) (tr tail : List (Entry M)) (t limit : Nat)
    (neutral : proj tail = []) :
    let p := proj tr
    let q := proj (tr ++ [.wire (.pathMtuReduced t limit)] ++ tail)
    sndState a q = sndState a p ∧
      receiveState a q = receiveState a p ∧
      ourSyns q = ourSyns p ∧ peerSyns q = peerSyns p ∧
      ourFinAcked a q = ourFinAcked a p ∧ peerFinSeq a q = peerFinSeq a p ∧
      lastAck a q = lastAck a p ∧ timeWait a q = timeWait a p ∧
      ended q = ended p ∧ owedReplies a q = owedReplies a p ∧ pendingAbort a q = false ∧
      phase a q = phase a p := by
  let event : Event := .pathMtuReduced t limit
  have projection : proj (tr ++ [.wire event] ++ tail) = proj tr ++ [event] := by
    change tail.filterMap Entry.event? = [] at neutral
    unfold proj
    rw [List.filterMap_append, List.filterMap_append, neutral, List.append_nil]
    rfl
  have quiet : TcpProtoSpec.Progress.Quiet event := ⟨rfl, rfl⟩
  dsimp only
  rw [projection]
  refine ⟨TcpProtoSpec.Progress.sndState_quiet quiet _ _,
    TcpProtoSpec.Progress.receiveState_quiet quiet _ _,
    TcpProtoSpec.Progress.ourSyns_quiet quiet _, TcpProtoSpec.Progress.peerSyns_quiet quiet _,
    TcpProtoSpec.Progress.ourFinAcked_quiet quiet _ _, TcpProtoSpec.Progress.peerFinSeq_quiet quiet _ _,
    TcpProtoSpec.Progress.lastAck_quiet quiet _ _, TcpProtoSpec.Progress.timeWait_quiet quiet _ _,
    ?_, ?_, TcpProtoSpec.SendStream.pendingAbort_notSent _ event rfl, ?_⟩
  · rw [TcpProtoSpec.ResetProgress.ended_append]
    exact Bool.or_false _
  · rw [TcpProtoSpec.ResetProgress.owedReplies_append]
    rfl
  · unfold phase established
    rw [TcpProtoSpec.Progress.peerSyn_quiet quiet, TcpProtoSpec.Progress.sndState_quiet quiet,
      TcpProtoSpec.Progress.ourFinSeq_quiet quiet, TcpProtoSpec.Progress.ourSyns_quiet quiet]

end TcpLayerSizeRefusal
