import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Handshake.Icmp.Trace.EndpointTraceUntimedAndNoPendingAppend2Icmp
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpTrace

/-! ## Public ICMP trace preservation theorems -/

/-- Appending `[.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)]` (for a
non-Source-Quench, sequence-validated ICMP error) preserves `EndpointTraceUntimed`
and `NoPendingEndpointObligations`. -/
theorem endpointTraceUntimed_and_noPending_snoc_icmp_report
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (ie : IcmpError M)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnq : ie.sourceQuench = false)
    (hinf : ie.seqInFlight a (proj tr) = true)
    (pmtu : IcmpPathMtuOk (cfgOf secret) a
      (tr ++ [.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)]) reopened offer handed cookie ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)]) reopened (cookie := cookie) :=
  endpointTraceUntimed_and_noPending_append2_icmp cfgOf secret net tolPpm cfg a tr reopened t ie none
    (.report t (.icmp ie.ipv6 ie.type ie.code)) htr hno ht (Or.inl rfl)
    (by rw [proj_append2_icmp_report]; exact htr.2.2.2.2.1)
    (by rw [proj_append2_icmp_report])
    (by rw [proj_append2_icmp_report])
    (fun _ => ⟨hnq, hinf⟩)
    (fun h => by cases h)
    (fun _ h => by cases h) (fun _ _ _ h => by cases h) pmtu

/-- Appending `[.icmp t ie, .wire (.closed t .abort)]` on a `SYN-SENT` connection
(for a hard, sequence-validated ICMP error) yields a cleanly ended incarnation
satisfying every untimed field of `RowsInv.closed_inc_ended`. -/
theorem endpointTraceUntimed_snoc_icmp_closed_abort
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (ie : IcmpError M)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hhard : ie.hard = true)
    (hinf : ie.seqInFlight a (proj tr) = true)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hphase : phase a (proj tr) = .synSent)
    (hnla : lastAck a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (pmtu : IcmpPathMtuOk (cfgOf secret) a (tr ++ [.icmp t ie, .wire (.closed t .abort)])) :
    let tr' : List (Entry M) := tr ++ [.icmp t ie, .wire (.closed t .abort)]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened offer handed cookie ∧
    NoPendingEndpointObligations cfg a tr' reopened (cookie := cookie) ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧
    ActiveOpenSentOk net a tr' := by
  have habort_false : abortMayRst a (proj tr) = false := by
    unfold abortMayRst synced
    simp [hphase]
  have hvalid2 : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.icmp t ie, .wire (.closed t .abort)])) := by
    rw [proj_append2_icmp_closed]
    exact validTraceUntimed_snoc_closed_abort cfgOf secret net tolPpm a (proj tr) t
      htr.2.2.2.2.1 (entry_time_le_of_proj ht) hne hnrst
      (fun h => by rw [habort_false] at h; cases h)
      (fun ⟨h, _⟩ => by rw [hnla] at h; cases h)
      (fun ⟨h, _⟩ => by rw [hntw] at h; cases h)
  have hpair := endpointTraceUntimed_and_noPending_append2_icmp cfgOf secret net tolPpm cfg a tr reopened t ie none
    (.wire (.closed t .abort)) htr hno ht (Or.inr (Or.inl rfl)) hvalid2
    (by rw [proj_append2_icmp_closed, txs_snoc_closed])
    (by rw [proj_append2_icmp_closed, rxs_snoc_closed])
    (fun h => by cases h)
    (fun _ => ⟨hhard, hinf⟩)
    (fun _ h => by cases h) (fun _ _ _ h => by cases h) pmtu
  have hend : ended (proj (tr ++ [.icmp t ie, .wire (.closed t .abort)])) = true := by
    rw [proj_append2_icmp_closed]; exact ended_snoc_closed _ _ _
  have howed : owedReplies a (proj (tr ++ [.icmp t ie, .wire (.closed t .abort)])) = [] := by
    rw [proj_append2_icmp_closed]; exact owedReplies_snoc_closed _ _ _ _
  have hpab : pendingAbort a (proj (tr ++ [.icmp t ie, .wire (.closed t .abort)])) = false := by
    rw [proj_append2_icmp_closed]; exact pendingAbort_snoc_closed _ _ _ _
  exact ⟨hpair.1, hpair.2, hend, howed, hpab,
    fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩

/-- An in-flight hard ICMP error ends an opening incarnation with its typed close
cause. A passive close can then restore the listener at the host level. -/
theorem endpointTraceUntimed_snoc_hard_icmp_close
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (ie : IcmpError M) (passive : Bool)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hhard : ie.hard = true)
    (hinf : ie.seqInFlight a (proj tr) = true)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnabort : pendingAbort a (proj tr) = false)
    (hnoabort : tr.any Entry.abortCall = false)
    (hphase : phase a (proj tr) = .synSent ∨ phase a (proj tr) = .synReceived)
    (hnla : lastAck a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (pmtu : IcmpPathMtuOk (cfgOf secret) a
      (tr ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))])) :
    let tr' := tr ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened offer handed cookie ∧
    NoPendingEndpointObligations cfg a tr' reopened (cookie := cookie) ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧ ActiveOpenSentOk net a tr' := by
  have hvalid : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))])) := by
    rw [proj_append2_icmp_closed]
    exact TcpLayerTopCloseUserRfc.validTraceUntimed_snoc_closed cfgOf secret net tolPpm a
      (proj tr) t (.hardIcmp passive) htr.2.2.2.2.1 (entry_time_le_of_proj ht) hne hnrst
      (fun h => by rw [hnabort] at h; cases h)
      (fun h _ => by rw [hnla] at h; cases h)
      (fun h _ => by rw [hntw] at h; cases h) hphase
  have hpair := endpointTraceUntimed_and_noPending_append2_icmp cfgOf secret net tolPpm cfg
    a tr reopened t ie (some passive) (.wire (.closed t (.hardIcmp passive)))
    htr hno ht (Or.inr (Or.inl rfl)) hvalid
    (by rw [proj_append2_icmp_closed, txs_snoc_closed])
    (by rw [proj_append2_icmp_closed, rxs_snoc_closed])
    (fun h => by cases h) (fun _ => ⟨hhard, hinf⟩)
    (fun _ _ => hnoabort) (fun _ _ _ h => by cases h) pmtu
  have hend : ended (proj (tr ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))])) = true := by
    rw [proj_append2_icmp_closed]
    exact ended_snoc_closed _ _ _
  refine ⟨hpair.1, hpair.2, hend, ?_, ?_,
    fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩
  · rw [proj_append2_icmp_closed]
    exact owedReplies_snoc_closed _ _ _ _
  · rw [proj_append2_icmp_closed]
    exact pendingAbort_snoc_closed _ _ _ _

/-- Appending `[.icmp t ie, .congestion t { pc with smss := smss' }]` (for a
TooBig / non-Source-Quench, non-soft ICMP error on an established connection)
preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`. -/
theorem endpointTraceUntimed_and_noPending_snoc_icmp_congestion
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (ie : IcmpError M)
    (pc : CongestionVars) (smss' : Nat)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hpc : congestionNow tr = some pc)
    (hnq : ie.sourceQuench = false)
    (hns : ie.soft = false)
    (hsmss_cap : smss' ≤ smssCap (cfgOf secret) net a (tr ++ [.icmp t ie]))
    (hsmss_le : smss' ≤ pc.smss)
    (pmtu : IcmpPathMtuOk (cfgOf secret) a (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }]) reopened offer handed cookie ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }]) reopened (cookie := cookie) :=
  endpointTraceUntimed_and_noPending_append2_icmp cfgOf secret net tolPpm cfg a tr reopened t ie none
    (.congestion t { pc with smss := smss' }) htr hno ht
    (Or.inr (Or.inr (Or.inl ⟨pc, smss', hpc, hnq, hns, rfl⟩)))
    (by rw [proj_append2_icmp_cong]; exact htr.2.2.2.2.1)
    (by rw [proj_append2_icmp_cong])
    (by rw [proj_append2_icmp_cong])
    (fun h => by cases h)
    (fun h => by cases h)
    (fun _ h => by cases h)
    (fun previous newSmss known h => by
      have hsm := congrArg (fun e => match e with | .congestion _ c => c.smss | _ => 0) h
      dsimp only at hsm
      have previousEq : previous = pc := Option.some.inj (known.symm.trans hpc)
      subst previous
      rw [← hsm]
      exact ⟨hsmss_cap, Or.inl hsmss_le⟩)
    pmtu

/-- Record an ICMP path reduction while preserving the endpoint history obligations. -/
theorem endpointTraceUntimed_and_noPending_snoc_icmp_path_reduction     {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t limit : Nat) (ie : IcmpError M)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (before : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (pending : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (time : ∀ entry ∈ tr, entry.time ≤ t)
    (kind : ie.soft = false)
    (wire : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)])))
    (path : IcmpPathMtuOk (cfgOf secret) a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) reopened (cookie := cookie) := by
  let reduction : Event := .pathMtuReduced t limit
  have projection : proj (tr ++ [.icmp t ie, .wire reduction]) = proj tr ++ [reduction] := by
    unfold proj
    rw [List.filterMap_append]
    rfl
  refine endpointTraceUntimed_and_noPending_append2_icmp cfgOf secret net tolPpm cfg a
    tr reopened t ie none (.wire reduction) before pending time
    (Or.inr (Or.inr (Or.inr ⟨limit, kind, rfl⟩))) wire ?_ ?_
    (fun h => by cases h) (fun h => by dsimp [reduction] at h; cases h) (fun _ h => by cases h)
    (fun _ _ _ h => by cases h) path
  · simp [projection, txs, List.filterMap_append, reduction, Event.tx?]
  · simp [projection, rxs, List.filterMap_append, reduction, Event.rx?]

end TcpLayerTopHandshakeIcmpTrace
