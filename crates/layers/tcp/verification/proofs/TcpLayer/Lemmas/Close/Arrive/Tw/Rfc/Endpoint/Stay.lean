import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.Endpoint.Core.EndpointSnocTwCore
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.Endpoint.Core.ForallPrefixesSnocTw
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Log.ProbeTimedOut

/-! # TcpLayerTopCloseArriveTwRfc: EndpointTraceUntimed when the row stays in TIME-WAIT -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopCloseArriveRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

/-- Non-reset `TIME-WAIT` arrival (`x.d.action ∈ { .dropSilent, .replyAck, .process }`):
preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`. -/
theorem endpoint_snoc_tw_stay {cookie : Bool} {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (x : Rx) (m : RecvMore)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hports : ∀ y ∈ (proj tr).filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ ev ∈ tr, ev.time ≤ x.t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (htw : timeWait a (proj tr) = true)
    (hph_sync : phase a (proj tr) = .synchronized)
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (htw_lt : x.t < twAnchor a (proj tr) + 2 * mslMs)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hCap' : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → (sndState a (proj tr ++ [.received x])).maxWnd ≤ cap)
    (hAg' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (proj tr ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a (proj tr) x)
    (hnabort : tr.any Entry.abortCall = false)
    (hm_loc : m.localAddress = net.localAddress)
    (hm_rr : x.arrival.returnRoute = none)
    (offer : if isTwSynDrop a (proj tr) x then
        match staleOffer tr.length with
        | [] => x.d.timestampOffer = tsOfferSetting a tr reopened
        | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting a tr reopened)
      else x.d.timestampOffer = tsOfferSetting a tr reopened)
    (challenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened staleOffer handedOff (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened (cookie := cookie) := by
  have het' := endpoint_snoc_tw_core cfgOf secret net tolPpm cfg a tr reopened x m het hno
    hports ht hne hnrst hnpab htw hph_sync hiss huna_nxt htw_lt hnsyn hCap' hAg' hrecv hnabort hm_loc hm_rr offer challenge
  have htw0 := htw
  unfold timeWait at htw0
  simp only [Bool.and_eq_true] at htw0
  have hpf_some := htw0.2
  have hpf_not_none : (peerFinSeq a (proj tr)).isNone = false := by
    cases h : peerFinSeq a (proj tr) with
    | none => rw [h] at hpf_some; cases hpf_some
    | some _ => rfl
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h => by unfold Segment.isSyn at h; unfold Segment.isInitialSyn; simp [h]) id
  have hne_reset : x.d.action ≠ .reset := by
    rcases hact_stay with h | h | h <;> rw [h] <;> intro h0 <;> cases h0
  rcases hno with ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoProbe, hNoLoss1,
    hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtCl⟩
  set e : Entry M := .received x m
  set tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have hno_closed_in_tr := no_closed_of_not_ended_tw hne
  have hnot_last_recv_eq : ∀ i xr mr, tr'[i]? = some (.received xr mr) → i = tr.length → xr = x ∧ mr = m := by
    intro i xr mr hi hieq; subst hieq
    simp only [tr', e, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq, Entry.received.injEq] at hi
    exact ⟨hi.1.symm, hi.2.symm⟩
  have hnot_out_end : ∀ (s : Tx) (n : SendMore) (xr : Rx) (mr : RecvMore) (i : Nat),
      tr'[tr.length]? = some (.received xr mr) →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState a (proj (tr'.take tr.length))) y = true ∧
        lt32 y (sndState a (proj (tr'.take (tr.length + 1)))).una = true) → False := by
    intro s n xr mr i _ ⟨y, _, hout, _⟩
    rw [take_snoc_le_tw tr e (le_refl _), List.take_length] at hout
    unfold outstanding inRange32 at hout
    rw [huna_nxt, UInt32.sub_self, UInt32.toNat_zero] at hout
    cases h : SerialArithmetic.distance SerialArithmetic.tcpBits (sndState a (proj tr)).nxt.toNat y.toNat <;>
      simp [h] at hout
  refine ⟨het', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i xr mr hi hact
    have hi_le : i < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
    by_cases hieq : i = tr.length
    · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq; exact absurd hact hne_reset
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      have := hNoReset i xr mr hi hact; simp [tr']; omega
  · intro i ti cl hi hcl
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti cl)).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    have := hNoClosed i ti cl hi hcl; simp [tr']; omega
  · intro i xr mr hi hact
    dsimp only
    intro hest hfin uOff huo hcu hup
    have hi_le : i < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
    by_cases hieq : i = tr.length
    · subst hieq; rw [take_snoc_le_tw tr e (le_refl _), List.take_length, hpf_not_none] at hfin; cases hfin
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i xr mr hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hn⟩
  · intro i ti ic hi hsoft hinf hron
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_icmp_of_received x m ti ic).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hinf hron
    have := hNoIcmp i ti ic hi hsoft hinf hron; simp [tr']; omega
  · intro i ti hi hlv hph
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_user_of_received x m ti .close).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hlv hph ⊢
    obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
    exact ⟨by simp [tr']; omega, fun hq => by have := h2 hq; simp [tr']; omega⟩
  · intro i ti hi y heo r2 hr2 hreach hpa
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_tim_of_received x m ti).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at heo hr2 hreach hpa
    have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp [tr']; omega
  · intro i ti hi r2 hr2 hreach hpa
    have hilt := hi.expired.elim (fun hi => lt_of_getElem?_snoc_ne_tw hi (by simp [e]))
      fun hi => lt_of_getElem?_snoc_ne_tw hi (by simp [e])
    rw [probeTimedOut_append hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hr2 hpa
    rw [take_snoc_le_tw tr e (by omega)] at hreach
    have := hNoProbe i ti hi r2 hr2 hreach hpa; simp [tr']; omega
  · intro i ti y hi hep
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_loss_of_received x m ti y).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hep ⊢
    obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
      by rwa [getElem?_snoc_lt_tw hklt], hle⟩
  · intro i xr mr hi hrep
    have hi_le : i < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
    by_cases hieq : i = tr.length
    · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
      rw [hieq, take_snoc_le_tw tr e (le_refl _), List.take_length,
        repairs_tw_false hiss huna_nxt hnsyn_i] at hrep
      cases hrep
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i xr mr hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hle⟩
  · intro i ti y hi
    dsimp only; intro hdisj
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_loss_of_received x m ti y).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hdisj ⊢
    obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
      by rwa [getElem?_snoc_lt_tw hklt], hpc, h1, h2, h3, h4⟩
  · intro i j s n xr mr hij hi hj hck hss hso hocc hsamp
    have hj_le : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hocc)
    · have hjlt : j < tr.length := by omega
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hss
      rw [take_snoc_le_tw tr e (by omega)] at hso
      rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)] at hocc
      have hsamp' := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsamp
      obtain ⟨k, hik, hkre, tk, rk, hk⟩ := hNoRtt i j s n xr mr hij hi hj hck hss hso hocc hsamp'
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hjlt], tk, rk,
        by rwa [getElem?_snoc_lt_tw hklt]⟩
  · intro i ti hi hexp
    have hilt : i < tr.length := by
      rcases hi with hi | hi
      · exact lt_of_getElem?_snoc_ne_tw hi (entry_not_tim_of_received x m ti).symm
      · exact lt_of_getElem?_snoc_ne_tw hi (by simp [e])
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hexp
    have := hNoUtExp i ti hi hexp; simp [tr']; omega
  · intro i ti hi hexp
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti .timeout)).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    exact False.elim (hno_closed_in_tr i ti .timeout hi)

end TcpLayerTopCloseArriveTwRfc
