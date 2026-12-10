import TcpSerialEquivalence
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.EndpointReopenSettingsReceived
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.ReopenCarriedTransport
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.EndpointTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveReopenRfc

private theorem txs_snoc_received (p : List Event) (r : Rx) :
    txs (p ++ [.received r]) = txs p := by
  unfold txs; rw [List.filterMap_append]; simp [Event.tx?]

private theorem ourSyns_snoc_received (p : List Event) (r : Rx) :
    ourSyns (p ++ [.received r]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_received]

private theorem bytesSent_snoc_received (p : List Event) (r : Rx) (t : Nat) :
    bytesSent (p ++ [.received r]) t = bytesSent p t := by
  unfold bytesSent; rw [txs_snoc_received]

private theorem agreedOk_snoc_reopen (v : IpVersion) (rShift : Nat) (p : List Event) (x : Rx)
    (a : Agreed) (hreop : x.d.action = .reopen) (hAg : AgreedOk v rShift p a) :
    AgreedOk v rShift (p ++ [.received x]) a := by
  have hps := peerSyn_snoc_reopen p x hreop
  have hpss := peerSyns_snoc_reopen p x hreop
  have hos := ourSyns_snoc_received p x
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hcs : crossingSyns (p ++ [.received x]) = crossingSyns p := by
    unfold crossingSyns
    rw [hos, hrxs, List.any_append, List.any_cons, List.any_nil]
    have hreop_ne : (RxAction.reopen == RxAction.process) = false := rfl
    simp [hreop, hreop_ne]
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  have hcas : crossingAckSeen (p ++ [.received x]) = crossingAckSeen p :=
    TcpProtoSpec.Progress.crossingAckSeen_snoc_np p x (by rw [hreop]; decide)
  have hco : crossingOptionsSettled (p ++ [.received x]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hpss, hos]
  unfold AgreedOk at hAg ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hco]
  exact hAg

theorem validTraceUntimed_snoc_reopen {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (x : Rx)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hports : ∀ y ∈ p.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ ev ∈ p, ev.time ≤ x.t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpab : pendingAbort a p = false)
    (hnla : lastAck a p = false)
    (htw_lt : x.t < twAnchor a p + 2 * mslMs)
    (hreop : x.d.action = .reopen)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    intro u hu v hv
    simp only [List.filterMap_cons, List.filterMap_nil, List.mem_append, List.mem_singleton] at hu hv
    rcases hu with hu | rfl <;> rcases hv with hv | rfl
    · exact hPorts u hu v hv
    · exact hports u hu
    · exact (hports v hv).symm
    · rfl
  · intro cap hc; rw [sndState_snoc_reopen a p x hreop]; exact hCap cap hc
  · exact timesOk_snoc p (.received x) hTimes ht
  · intro hag hany
    rw [txs_snoc_received] at hany
    have h1 := hTsClk hag hany
    have hfn : bytesSent (p ++ [.received x]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_received p x t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_received] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [TcpLayerTopDataRfc.take_snoc_of_le hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.received x]).take n = p ++ [Event.received x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_received]
        have hrxs : (rxs (p ++ [.received x])).length = (rxs p).length + 1 := by
          simp [rxs, List.filterMap_append, Event.rx?]
        rw [hrxs]
        have h0 := hAckCnt.1 p.length
        rw [List.take_length] at h0; omega
    · intro pe hpe
      rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨agreedOk_snoc_reopen _ _ p x a hreop hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h _ => absurd h (by simp [hnla]),
        fun _ hge => by simp [Event.time] at hge; omega,
        hrecv⟩

private theorem proj_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    proj (tr ++ [Entry.received x m]) = proj tr ++ [.received x] := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

/-- Complete endpoint-trace and finished-obligation proof for the ended `TIME-WAIT`
incarnation `tr ++ [.received x m]` on RFC 6191 §2 reopen. -/
theorem endpoint_snoc_reopen_old {cookie : Bool}{Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (x : Rx) (m : RecvMore)
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hports : ∀ y ∈ (proj tr).filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (hnla : lastAck a (proj tr) = false)
    (htw_lt : x.t < twAnchor a (proj tr) + 2 * mslMs)
    (hreop : x.d.action = .reopen)
    (hrecv : RecvOk net (cfgOf secret) a (proj tr) x)
    (hsnd_le : le32 (sndState a (proj tr)).una (sndState a (proj tr)).nxt = true)
    (hnabort : tr.any Entry.abortCall = false)
    (hm_loc : m.localAddress = net.localAddress)
    (hm_rr : x.arrival.returnRoute = none)
    (htstamp : timeWait a (proj tr) = true → x.d.timestampOffer = tsOfferSetting a tr reopened)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened (cookie := cookie) ∧
    owedReplies a (proj (tr ++ [.received x m])) = [] ∧
    pendingAbort a (proj (tr ++ [.received x m])) = false ∧
    ended (proj (tr ++ [.received x m])) = true ∧
    RetransmittedOnExpiry a (tr ++ [.received x m]) ∧
    ActiveOpenSentOk net a (tr ++ [.received x m]) := by
  let e : Entry M := .received x m
  let tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have hproj_eq : proj tr' = proj tr ++ [.received x] := proj_snoc_received tr x m
  have hend' : ended (proj tr') = true := by
    rw [hproj_eq]; unfold ended
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [hreop]
  have howed' : owedReplies a (proj tr') = [] := by
    rw [hproj_eq]; unfold owedReplies
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold owedStep; simp [hreop]
  have hpab' : pendingAbort a (proj tr') = false := by
    rw [hproj_eq]; unfold pendingAbort
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hne_sent : ∀ s n, e ≠ Entry.sent s n := fun _ _ h => by dsimp [e] at h; cases h
  have hne_tim : ∀ t, e ≠ Entry.timerExpired t := fun _ h => by dsimp [e] at h; cases h
  have hne_cl : ∀ t c, e ≠ Entry.wire (.closed t c) := fun _ _ h => by dsimp [e] at h; cases h
  have hne_icmp : ∀ t ie, e ≠ Entry.icmp t ie := fun _ _ h => by dsimp [e] at h; cases h
  have hne_loss : ∀ t y, e ≠ Entry.lossDetected t y := fun _ _ h => by dsimp [e] at h; cases h
  have hne_user : ∀ t c, e ≠ Entry.user t c := fun _ _ h => by dsimp [e] at h; cases h
  have hno_closed_in_tr : ∀ (i : Nat) t c, tr[i]? = some (Entry.wire (.closed t c)) → False := by
    intro i t c hi
    have hmem : Entry.wire (.closed t c) ∈ tr := List.mem_of_getElem? hi
    have hmem_p : Event.closed t c ∈ proj tr := List.mem_filterMap.mpr ⟨_, hmem, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem_p
    have hwp := withPrefix_take_snoc (proj tr) k (.closed t c) hk
    have hend_t : ended (proj tr) = true := by
      unfold ended; exact List.any_eq_true.mpr ⟨_, hwp, rfl⟩
    rw [hne] at hend_t; cases hend_t
  have ht_ev : ∀ ev ∈ proj tr, ev.time ≤ x.t := by
    intro ev hev
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    have hteq : ev.time = en.time := by
      cases en with
      | sent _ _ => simp [Entry.event?] at hpr; subst hpr; rfl
      | received _ _ => simp [Entry.event?] at hpr; subst hpr; rfl
      | wire w => simp [Entry.event?] at hpr; subst hpr; rfl
      | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; rfl
      | _ => simp [Entry.event?] at hpr
    rw [hteq]; exact ht en hen
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr') := by
    rw [hproj_eq]
    exact validTraceUntimed_snoc_reopen cfgOf secret net tolPpm a (proj tr) x het.2.2.2.2.1
      hports ht_ev hne hnrst hnpab hnla htw_lt hreop hrecv
  have hnot_out_end : ∀ (s : Tx) (n : SendMore) x' m' (i : Nat),
      tr'[tr.length]? = some (.received x' m') →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState a (proj (tr'.take tr.length))) y = true ∧
        lt32 y (sndState a (proj (tr'.take (tr.length + 1)))).una = true) → False := by
    intro s n x' m' _ hget ⟨y, _, hout, hlt⟩
    have hxeq : x' = x := by
      have : some e = some (.received x' m') := by simpa [tr'] using hget
      exact (Entry.received.inj (Option.some.inj this)).1.symm
    have htk1 : tr'.take tr.length = tr := by simp [tr']
    have htk2 : tr'.take (tr.length + 1) = tr' := List.take_of_length_le (by simp [tr'])
    rw [htk1] at hout
    rw [htk2, hproj_eq, sndState_snoc_reopen a (proj tr) x hreop] at hlt
    exact not_outstanding_lt32_self hsnd_le hout hlt
  have hnot_last_recv_eq : ∀ j x' m', tr'[j]? = some (.received x' m') →
      j = tr.length → x' = x ∧ m' = m := by
    intro j x' m' hj hjeq
    subst hjeq
    have : some e = some (.received x' m') := by simpa [tr'] using hj
    have h1 := Entry.received.inj (Option.some.inj this)
    exact ⟨h1.1.symm, h1.2.symm⟩
  refine ⟨?_, ?_, howed', hpab', hend',
    fun _ _ _ _ _ => Or.inr (Or.inr hend'),
    fun _ _ _ _ _ _ _ => Or.inr hend'⟩
  · have hvalid : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x]) := by
      rwa [hproj_eq] at hvalid'
    have hnoAck : ¬ ∃ y, outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [.received x])).una = true := by
      rw [sndState_snoc_reopen a (proj tr) x hreop]
      rintro ⟨y, hout, hlt⟩
      exact not_outstanding_lt32_self hsnd_le hout hlt
    have hnp : NoPendingEndpointObligations cfg a tr reopened cookie :=
      ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
        hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
    refine TcpLayerTopDataRfcRx.endpointTraceUntimed_snoc_received het (by exact_flag hnp) ?_ hchallenge
      hne ht hvalid hm_loc (by simp [hm_rr]) hnabort ?_ ?_ ?_ ?_
    · rintro (waiting | ⟨_, _, reset⟩)
      · exact htstamp waiting
      · rw [hreop] at reset
        cases reset
    · intro _ ha
      rw [hreop] at ha
      cases ha
    · intro _ _ ha
      rw [hreop] at ha
      cases ha
    · rintro i s n hi _ _ ⟨y, _, hout, hlt⟩
      exact (hnoAck ⟨y, (by have h := hout tr.length hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h), hlt⟩).elim
    · rintro i s n x0 m0 _ _ _ i' _ hi' _ _ ⟨y, _, hout, hlt⟩
      exact (hnoAck ⟨y, (by have h := hout tr.length hi' (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h), hlt⟩).elim
  · -- NoPendingEndpointObligations
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i xr mr hi hact
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hreop] at hact; cases hact
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi
        have := hNoReset i xr mr hi hact; simp [tr']; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti cl).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      exact False.elim (hno_closed_in_tr i ti cl hi)
    · intro i xr mr hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hreop] at hact; cases hact
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
        obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i xr mr hi hact hest hfin uOff huo hcu hup
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
          by rwa [getElem?_snoc_lt_local hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; simp [tr']; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_user ti .close).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      exact ⟨by simp [tr']; omega, fun hq => by have := h2 hq; simp [tr']; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp [tr']; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
        by rwa [getElem?_snoc_lt_local hklt], hle⟩
    · intro i xr mr hi hrep
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨hxr, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hxr, repairs_reopen a _ x hreop] at hrep; cases hrep
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i xr mr hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
          by rwa [getElem?_snoc_lt_local hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
        by rwa [getElem?_snoc_lt_local hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n xr mr hij hi hj hck hss honce hout hsamp
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hout)
      · have hjlt : j < tr.length := by omega
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss honce
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        have hsamp' := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsamp
        obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n xr mr hij hi hj hck hss honce hout hsamp'
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, hik, by rwa [reactionEnd_snoc_local tr e hnr hjlt],
          tk, r, by rwa [getElem?_snoc_lt_local hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; simp [tr']; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti .timeout).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      exact False.elim (hno_closed_in_tr i ti .timeout hi)

/-- The actual carried log preserves old setting times and adds the accepted SYN. -/
theorem endpoint_reopen_carried {cookie : Bool}{Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (old : List (Ev M)) (y : Rx) (m : RecvMore)
    (hcfg : cfg.Valid) (hts : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (hempty : ValidTraceUntimed cfgOf secret net tolPpm a [])
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a [.received y])
    (htimes : EntryTimesOk (entries old)) (hwhen : ∀ e ∈ entries old, e.time ≤ y.t)
    (hprocess : y.d.action = .process) (hactive : y.d.activeOpen = false)
    (hreopen : y.d.reopen = true)
    (hestablished : established a [.received y] = false)
    (hlocal : m.localAddress = net.localAddress) (hroute : y.arrival.returnRoute = none)
    (hthrottle : y.d.throttled = false) (hhost : y.d.hostThrottled = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (entries (reopenCarried old y m)) true (cookie := cookie) ∧
      NoPendingEndpointObligations cfg a (entries (reopenCarried old y m)) true (cookie := cookie) := by
  let l := (entries old).filter Entry.setting
  have horiginal : (entries old).Pairwise (fun x z => x.time ≤ z.time) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    exact htimes i j hij _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  have hsorted : l.Pairwise (fun x z => x.time ≤ z.time) :=
    horiginal.sublist List.filter_sublist
  have htimes' : EntryTimesOk l := by
    intro i j hij x z hi hz
    obtain ⟨hiBound, hiVal⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hzBound, hzVal⟩ := List.getElem?_eq_some_iff.mp hz
    rw [← hiVal, ← hzVal]
    exact List.pairwise_iff_getElem.mp hsorted i j hiBound hzBound hij
  have hmem : ∀ e ∈ l, e ∈ entries old := fun _ he => (List.mem_filter.mp he).1
  have hsetting : ∀ e ∈ l, e.setting = true := fun _ he => (List.mem_filter.mp he).2
  rw [reopenCarried, HostCalls.Uniq.entries_append, entries_settingsCarried]
  exact endpoint_reopen_settings_received cfgOf secret net tolPpm cfg a l y m hcfg hts hempty
    hvalid hsetting htimes' (fun e he => hwhen e (hmem e he)) hprocess hactive hreopen hestablished
    hlocal hroute hthrottle hhost

/-- The reopened trace carries the settings and starts its protocol log with the accepted SYN. -/
theorem endpoint_reopen_new {cookie : Bool}{Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (aNew : Agreed) (old : List (Ev M)) (y : Rx) (m : RecvMore)
    (htimes : EntryTimesOk (entries old)) (hwhen : ∀ e ∈ entries old, e.time ≤ y.t)
    (hCfgV : cfg.Valid)
    (hTsEq : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (hMms1 : fixedHeaderLen ≤ (cfgOf secret).mmsR)
    (hMms2 : (cfgOf secret).mmsR ≤ maxSegmentLen net)
    (hCap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → cap ≤ 65535 * 2 ^ maxShift)
    (hPl1 : fixedHeaderLen ≤ ((cfgOf secret).pathVersion net.version).initialPathLimit)
    (hPl2 : ((cfgOf secret).pathVersion net.version).initialPathLimit ≤ maxSegmentLen net)
    (hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted [.received y] aNew)
    (hrecv : RecvOk net (cfgOf secret) aNew [] y)
    (hy_proc : y.d.action = .process)
    (hy_active : y.d.activeOpen = false)
    (hy_reopen : y.d.reopen = true)
    (hy_syn : y.seg.isSyn = true)
    (hy_fin : y.seg.header.flags.fin = false)
    (hy_q : y.d.queued = [])
    (hy_rr : y.arrival.returnRoute = none) (hm_loc : m.localAddress = net.localAddress)
    (hthrottle : y.d.throttled = false) (hhost : y.d.hostThrottled = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg aNew (entries (reopenCarried old y m)) true (cookie := cookie) ∧
    NoPendingEndpointObligations cfg aNew (entries (reopenCarried old y m)) true (cookie := cookie) ∧
    owedReplies aNew [.received y] = [.synAck] ∧
    ended [.received y] = false ∧
    awaitingRstClose [.received y] = false ∧
    pendingAbort aNew [.received y] = false ∧
    phase aNew [.received y] = .synReceived ∧
    established aNew [.received y] = false ∧
    ourSyns [.received y] = [] ∧
    peerSyn [.received y] = some y ∧
    receiveState aNew [.received y] =
      some { next := y.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
  have hps : peerSyn [.received y] = some y := by
    simp [peerSyn, rxs, Event.rx?, hy_syn, hy_proc]
  have hos : ourSyns [.received y] = [] := by
    simp [ourSyns, txs, Event.tx?]
  have hsnd : sndState aNew [.received y] = { iss := none, una := 0, nxt := 0, wnd := none, maxWnd := 0 } := by
    simp [sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  have hest : established aNew [.received y] = false := by
    unfold established; rw [hps, hsnd]; rfl
  have hof : ourFinSeq [.received y] = none := by
    simp [ourFinSeq, txs, Event.tx?]
  have hph : phase aNew [.received y] = .synReceived := by
    unfold phase; simp [hest, hps, hof]
  have hend : ended [.received y] = false := by
    simp [ended, withPrefix, withPrefixAux, hy_proc]
  have hnrst : awaitingRstClose [.received y] = false := by
    simp [awaitingRstClose, lastRxTx, hy_proc]
  have hpab : pendingAbort aNew [.received y] = false := by
    simp [pendingAbort]
  have howed : owedReplies aNew [.received y] = [.synAck] := by
    simp [owedReplies, withPrefix, withPrefixAux, owedStep, hy_proc, demandedReply, phase,
      established, peerSyn, rxs, ourSyns, txs, queueDemand_ordinary]
  have hy_verd : y.d.verdict = .accept := by
    rcases hrecv.2.2.2.1 with h1 | ⟨_, hmiss⟩
    · rw [h1]; unfold rxEffect; simp [peerSyn, rxs, hy_syn, hy_proc]
    · unfold missingTs tsOkNow handshakeSeen at hmiss; simp [peerSyn, rxs] at hmiss
  have hy_tk : y.taken = true := by unfold Rx.taken; simp [hy_verd, hy_proc]
  have hrcv : receiveState aNew [.received y] =
      some { next := y.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
    simp [receiveState, withPrefix, withPrefixAux, receiveStep, receiveArrival, hy_tk, hy_fin, hest, hy_q,
      ourFinSeq, txs]
  have hValid : ValidTraceUntimed cfgOf secret net tolPpm aNew [.received y] := by
    refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ConnectionPortsOk; simp
    · intro cap hc; rw [hsnd]; exact ⟨Nat.zero_le _, hCap cap hc⟩
    · simp [TimesOk]
    · simp [txs, Event.tx?]
    · simp [hos]
    · refine ⟨fun n => ?_, fun pe hpe => by simp [withPrefix, withPrefixAux] at hpe; subst hpe; trivial⟩
      cases n with
      | zero => simp [acksSpent, withPrefix, withPrefixAux]
      | succ _ => simp [acksSpent, withPrefix, withPrefixAux, rxs, Event.rx?]
    · intro pe hpe
      simp [withPrefix, withPrefixAux] at hpe
      subst hpe
      refine ⟨hAg, by simp [ended, withPrefix, withPrefixAux],
        by simp [awaitingRstClose, lastRxTx],
        by simp [pendingAbort],
        by simp [lastAck, ourFinSeq, txs],
        by simp [timeWait, peerFinSeq, receiveState, withPrefix, withPrefixAux],
        hrecv⟩
  have hempty : ValidTraceUntimed cfgOf secret net tolPpm aNew [] := by
    refine ⟨by simp [ConnectionPortsOk], hMms1, hMms2,
      fun cap hc => ⟨by simp [sndState, withPrefix, withPrefixAux, SndState.init], hCap cap hc⟩,
      hPl1, hPl2, trivial, by simp [txs], by simp [ourSyns, txs],
      ⟨fun k => by simp [acksSpent, rxs, withPrefix, withPrefixAux],
        fun pe hpe => by simp [withPrefix, withPrefixAux] at hpe⟩,
      fun pe hpe => by simp [withPrefix, withPrefixAux] at hpe⟩
  obtain ⟨hendpt, hpending⟩ := endpoint_reopen_carried cfgOf secret net tolPpm cfg aNew old y m
    hCfgV hTsEq hempty hValid htimes hwhen hy_proc hy_active hy_reopen hest hm_loc hy_rr hthrottle hhost
  exact ⟨hendpt, hpending, howed, hend, hnrst, hpab, hph, hest, hos, hps, hrcv⟩

#print axioms TcpLayerTopCloseArriveReopenRfc.endpoint_snoc_reopen_old
#print axioms TcpLayerTopCloseArriveReopenRfc.endpoint_reopen_new
end TcpLayerTopCloseArriveReopenRfc
