import TcpLayer.Lemmas.Row.Path.SizeRefusal.Effect

/-! # The endpoint trace across the congestion record after a lost segment

A size refusal taken as a lost segment logs IP's refusal, the reduction, the
segment as `.sent`, then the congestion record when one is in force. These
lemmas carry `EndpointTraceUntimed` and `NoPendingEndpointObligations` from
the log ending in the `.sent` to the log with the record after it:

* `send_congestion_trace`: after any log ending in `.sent`;
* `lost_send_congestion_trace`: after IP's refusal, the reduction and the
  `.sent`.

The `.sent` is not a reaction, so no reaction burst of an earlier received
segment reaches the record, and the obligations that read the last entry of
the log (a reset, a close, a soft ICMP error, a user timeout) do not apply. -/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- The endpoint trace and its pending obligations carry over a congestion
record appended right after a `.sent`. -/
theorem send_congestion_trace {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (pre : List (Entry M)) (tx : Tx) (more : SendMore) (reopened : Bool) (t : Nat)
    (previous current : CongestionVars)
    (before : congestionNow pre = some previous)
    (window : current.cwnd ≤ previous.cwnd)
    (time : ∀ entry ∈ pre ++ [.sent tx more], entry.time ≤ t)
    (record : CongestionRecordOk (cfgOf secret) net a (pre ++ [.sent tx more]) current)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (pre ++ [.sent tx more]) reopened staleOffer handedOff cookie)
    (pending : NoPendingEndpointObligations cfg a
      (pre ++ [.sent tx more]) reopened (cookie := cookie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      ((pre ++ [.sent tx more]) ++ [.congestion t current]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a
      ((pre ++ [.sent tx more]) ++ [.congestion t current]) reopened (cookie := cookie) := by
  let path : List (Entry M) := pre ++ [.sent tx more]
  have lastSent : path[pre.length]? = some (.sent tx more) := by
    simp [path]
  have earlierBurst (j : Nat) (x : Rx) (m : RecvMore)
      (received : path[j]? = some (.received x m)) : reactionEnd path j < path.length := by
    have index := (List.getElem?_eq_some_iff.mp received).1
    have earlier : j < pre.length := by
      by_contra late
      have same : j = pre.length := by simp [path] at index; omega
      rw [same, lastSent] at received
      cases received
    have stop := TcpLayerTopDataRfcReactTrace.reactionEnd_le_of_nonReaction earlier lastSent rfl
    have pathLength : path.length = pre.length + 1 := by simp [path]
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
  · exact time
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
    have tailIndex : i = pre.length := by simp [path] at last; omega
    rw [tailIndex, lastSent] at pathClosed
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

/-- The endpoint trace and its pending obligations carry over the congestion
record after IP's refusal, the reduction and the lost segment's `.sent`. -/
theorem lost_send_congestion_trace {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t limit : Nat) (tx : Tx) (more : SendMore)
    (previous current : CongestionVars)
    (before : congestionNow tr = some previous)
    (window : current.cwnd ≤ previous.cwnd)
    (time : ∀ entry ∈ tr, entry.time ≤ t) (sentTime : tx.t ≤ t)
    (record : CongestionRecordOk (cfgOf secret) net a
      (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more]) current)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more])
      reopened staleOffer handedOff cookie)
    (pending : NoPendingEndpointObligations cfg a
      (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more])
      reopened (cookie := cookie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      ((tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more]) ++
        [.congestion t current]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a
      ((tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more]) ++
        [.congestion t current]) reopened (cookie := cookie) := by
  have split : tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more] =
      (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)]) ++ [.sent tx more] := by
    simp
  have reduced : congestionNow (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)]) =
      some previous := by
    rw [show tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)] =
        ((tr ++ [.sizeRefusal t limit]) ++ [.wire (.pathMtuReduced t limit)]) by simp,
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
        (fun _ _ h => by cases h) (fun _ _ h => by cases h),
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    exact before
  have allTime : ∀ entry ∈ (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)]) ++
      [Entry.sent tx more], entry.time ≤ t := by
    intro entry member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (old | rfl | rfl) | rfl
    · exact time entry old
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact sentTime
  rw [split] at record trace pending ⊢
  exact send_congestion_trace cfgOf secret net tolPpm cfg a _ tx more reopened t previous current
    reduced window allTime record trace pending

end TcpLayerSizeRefusal
