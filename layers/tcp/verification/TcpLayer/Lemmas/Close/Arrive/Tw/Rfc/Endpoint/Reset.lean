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
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.Endpoint.Core.EndpointSnocTwCore
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.Endpoint.Core.ForallPrefixesSnocTw
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # TcpLayerTopCloseArriveTwRfc: EndpointTraceUntimed when the arrival resets the row -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopCloseArriveRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

/-- Exact-seq `<RST>` `TIME-WAIT` arrival (`x.d.action = .reset`), followed immediately by
`.report x.t .aborted`: closes the incarnation with `EndpointTraceUntimed`,
`NoPendingEndpointObligations`, `owedReplies = []`, `pendingAbort = false`, `ended = true`,
`RetransmittedOnExpiry`, and `ActiveOpenSentOk`! -/
theorem endpoint_snoc_tw_reset {cookie : Bool} {Secret M : Type}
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
    (hact_rst : x.d.action = .reset)
    (hAg' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (proj tr ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a (proj tr) x)
    (hnabort : tr.any Entry.abortCall = false)
    (hm_loc : m.localAddress = net.localAddress)
    (hm_rr : x.arrival.returnRoute = none)
    (offer : x.d.timestampOffer = tsOfferSetting a tr reopened)
    (challenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x) :
    let tr2 := tr ++ [.received x m, .report x.t .aborted]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a tr2 reopened (cookie := cookie) ∧
    owedReplies a (proj tr2) = [] ∧
    pendingAbort a (proj tr2) = false ∧
    ended (proj tr2) = true ∧
    RetransmittedOnExpiry a tr2 ∧
    ActiveOpenSentOk net a tr2 := by
  intro tr2
  have hnp : x.d.action ≠ .process := by rw [hact_rst]; intro h; cases h
  have htw0 := htw
  unfold timeWait at htw0
  simp only [Bool.and_eq_true] at htw0
  obtain ⟨⟨hac, hofa⟩, hpf_some⟩ := htw0
  have hpf_not_none : (peerFinSeq a (proj tr)).isNone = false := by
    cases h : peerFinSeq a (proj tr) with
    | none => rw [h] at hpf_some; cases hpf_some
    | some _ => rfl
  have hCap' : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → (sndState a (proj tr ++ [.received x])).maxWnd ≤ cap := by
    intro cap hcap
    have hst := sndState_snoc_tw hiss huna_nxt (Or.inr hnp)
    have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hnp
    rw [hst.2.2.2.2]; simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (het.2.2.2.2.1.2.2.2.1 cap hcap).1
  -- Step 1: `tr1 := tr ++ [.received x m]` satisfies `EndpointTraceUntimed`
  set tr1 : List (Entry M) := tr ++ [.received x m]
  have het1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened staleOffer handedOff cookie :=
    endpoint_snoc_tw_core cfgOf secret net tolPpm cfg a tr reopened x m het hno
      hports ht hne hnrst hnpab htw hph_sync hiss huna_nxt htw_lt (Or.inr hnp) hCap' hAg' hrecv hnabort hm_loc hm_rr
      (by simpa [isTwSynDrop, hact_rst] using offer) challenge
  have htr2_eq : tr2 = tr1 ++ [.report x.t .aborted] := by simp [tr2, tr1]
  have hproj1 : proj tr1 = proj tr ++ [.received x] := by
    simp [tr1, proj, List.filterMap_append, Entry.event?]
  have hproj2 : proj tr2 = proj tr1 := by
    rw [htr2_eq]; simp [proj, List.filterMap_append, Entry.event?]
  have hre_barrier : ∀ j, j < tr.length → reactionEnd tr2 j = reactionEnd tr1 j := by
    intro j hj
    unfold reactionEnd
    have hdrop : tr2.drop (j + 1) = tr1.drop (j + 1) ++ [.report x.t .aborted] := by
      rw [htr2_eq, List.drop_append_of_le_length (by simp [tr1]; omega)]
    rw [hdrop]
    have hsplit : tr1.drop (j + 1) = tr.drop (j + 1) ++ [Entry.received x m] := by
      simp only [tr1]; rw [List.drop_append_of_le_length (by omega)]
    rw [hsplit]
    have htw_app : ∀ (xs ys : List (Entry M)),
        ((xs ++ [Entry.received x m]) ++ ys).takeWhile Entry.isReaction =
        (xs ++ [Entry.received x m]).takeWhile Entry.isReaction := by
      intro xs ys; induction xs with
      | nil => simp [List.takeWhile, Entry.isReaction]
      | cons u v ih =>
        simp only [List.cons_append, List.takeWhile]
        cases u.isReaction
        · rfl
        · exact congrArg (u :: ·) ih
    dsimp only; rw [htw_app]
  have hre_lt1 : ∀ j, j < tr.length → reactionEnd tr1 j < tr1.length := fun j hj => by
    have h1 : reactionEnd tr1 j = reactionEnd tr j := reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hj
    have h2 := TcpLayerTopDataRfc.reactionEnd_le_length tr j hj
    rw [h1]; simp only [tr1, List.length_append, List.length_singleton]; omega
  have hre_last : reactionEnd tr2 tr.length = tr.length + 2 := by
    unfold reactionEnd
    have hdrop : tr2.drop (tr.length + 1) = [.report x.t .aborted] := by
      rw [htr2_eq, List.drop_append_of_le_length (by simp [tr1])]
      simp [tr1]
    rw [hdrop]; simp [List.takeWhile, Entry.isReaction]
  -- Helper lemmas for `tr2 = tr1 ++ [.report x.t .aborted]`
  set er : Entry M := .report x.t .aborted
  have hne_r_rtt : ∀ t r, er ≠ Entry.rtt t r := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_sent : ∀ s ms, er ≠ Entry.sent s ms := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_recv : ∀ xr mr, er ≠ Entry.received xr mr := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_user : ∀ t c, er ≠ Entry.user t c := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_tim : ∀ t, er ≠ Entry.timerExpired t := fun _ h => by dsimp only [er] at h; cases h
  have hne_r_icmp : ∀ t ic, er ≠ Entry.icmp t ic := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_loss : ∀ t y, er ≠ Entry.lossDetected t y := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_cong : ∀ t c, er ≠ Entry.congestion t c := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_wire : ∀ ev, er ≠ Entry.wire ev := fun _ h => by dsimp only [er] at h; cases h
  have hht1 : ∀ ev ∈ tr1, ev.time ≤ x.t := by
    intro ev hev; simp only [tr1, List.mem_append, List.mem_singleton] at hev
    rcases hev with h | rfl; exact ht ev h; exact le_refl _
  have hno_closed_tr1 : ∀ (k : Nat) t c, tr1[k]? ≠ some (Entry.wire (.closed t c)) := by
    intro k t c hk
    have hklt := lt_of_getElem?_snoc_ne_tw hk (entry_not_wire_of_received x m (.closed t c)).symm
    rw [getElem?_snoc_lt_tw hklt] at hk
    exact no_closed_of_not_ended_tw hne k t c hk
  have htr1_len : tr1.length = tr.length + 1 := by simp [tr1]
  have hno1_reset : ∀ i xr mr, tr1[i]? = some (.received xr mr) → xr.d.action = .reset → i < tr1.length := by
    intro i xr mr hi _; exact (List.getElem?_eq_some_iff.mp hi).1
  -- Extract `het1` components and `hno` components
  rcases het1 with
    ⟨hShape1, hTimes1, hCfgV1, hTsEq1, hVu1,
     hRttClear1, hRetxTim1, hTimResend1, hRttSamp1, hRttP1,
     hR1_1, hR2_1, hTimCl1, hKeepAlive1, hCongRec1,
     hCaPerRtt1, hCwndBnd1, hEceTim1, hEcnResp1, hCwndRed1,
     hCloseRep1, hUrgRep1, hSendUrg1, hWinUpd1, hUserState1,
     hOpen1, hPush1, hIcmp1, hIpFields1, hLossRec1,
     hLocAddr1, hRetRoute1, hSendData1, hSendAfter1, hFinAfter1,
     hAbortCall1, hRecvData1, hAbortClose1, hRefused1, hCloseCall1,
     hLossDet1, hSynReq1, hUserTim1, hRepSound1, hTsOffer1, hChallenge1, hIsn1⟩
  rcases hno with ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoLoss1,
    hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtCl⟩
  -- For any `j < tr1.length` that is NOT `tr.length`, `j < tr.length` so `reactionEnd tr2 j = reactionEnd tr1 j`!
  have hre_tr1 : ∀ j, j < tr.length → reactionEnd (tr1 ++ [er]) j = reactionEnd tr1 j := fun j hj => by
    rw [← htr2_eq]; exact hre_barrier j hj
  have hlt_tr_of_not_recv : ∀ j (en : Entry M), tr1[j]? = some en →
      (∀ xr mr, en ≠ .received xr mr) → j < tr.length := by
    intro j en hj hne_rx
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rw [htr1_len] at this; exact this
    by_cases hjeq : j = tr.length
    · subst hjeq
      simp only [tr1, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hj
      exact absurd hj.symm (hne_rx x m)
    · omega
  have hlt_tr_of_recv_proc : ∀ j xr mr, tr1[j]? = some (.received xr mr) → xr.d.action = .process → j < tr.length := by
    intro j xr mr hj hact
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rw [htr1_len] at this; exact this
    by_cases hjeq : j = tr.length
    · subst hjeq
      simp only [tr1, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq, Entry.received.injEq] at hj
      rw [← hj.1, hact_rst] at hact; cases hact
    · omega
  have hlt_tr_of_repairs : ∀ j xr mr, tr1[j]? = some (.received xr mr) →
      repairs a (tr1.take j) xr = true → j < tr.length := by
    intro j xr mr hj hrep
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rw [htr1_len] at this; exact this
    by_cases hjeq : j = tr.length
    · subst hjeq
      simp only [tr1, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq, Entry.received.injEq] at hj
      rw [← hj.1, take_snoc_le_tw tr (.received x m) (le_refl _), List.take_length,
        repairs_tw_false hiss huna_nxt (Or.inr hnp)] at hrep
      cases hrep
    · omega
  have hlt_tr_of_out : ∀ (s : Tx) (xr : Rx) (mr : RecvMore) (j : Nat),
      tr1[j]? = some (.received xr mr) →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState a (proj (tr1.take j))) y = true ∧
        lt32 y (sndState a (proj (tr1.take (j + 1)))).una = true) → j < tr.length := by
    intro s xr mr j hj ⟨y, _, hout, _⟩
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rw [htr1_len] at this; exact this
    by_cases hjeq : j = tr.length
    · subst hjeq
      rw [take_snoc_le_tw tr (.received x m) (le_refl _), List.take_length] at hout
      unfold outstanding inRange32 at hout
      rw [huna_nxt, UInt32.sub_self, UInt32.toNat_zero] at hout
      cases h : SerialArithmetic.distance SerialArithmetic.tcpBits (sndState a (proj tr)).nxt.toNat y.toNat <;>
        simp [h] at hout
    · omega
  -- Prove `EndpointTraceUntimed` on `tr2 = tr1 ++ [er]`
  have het2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened staleOffer handedOff cookie := by
    rw [htr2_eq]
    refine ⟨?_, ?_, hCfgV1, hTsEq1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev; rw [List.mem_append, List.mem_singleton] at hev
      rcases hev with h | rfl; exact hShape1 ev h; trivial
    · -- EntryTimesOk
      intro i j hij u v hu hv
      have hjlt : j < tr1.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hv).1; simpa using this
      by_cases hjeq : j = tr1.length
      · subst hjeq
        have hv' : v = er := Option.some.inj (by simpa using hv.symm)
        subst hv'
        rw [getElem?_snoc_lt_tw (by omega)] at hu
        exact hht1 u (List.mem_of_getElem? hu)
      · rw [getElem?_snoc_lt_tw (by omega)] at hu hv
        exact hTimes1 i j hij u v hu hv
    · rw [← htr2_eq, hproj2]; exact hVu1
    · exact forall_prefixes_snoc_tw hRttClear1 trivial
    · exact forall_prefixes_snoc_tw hRetxTim1 trivial
    · -- TimeoutResendOk
      intro i j t0 hij hi hne0
      dsimp only
      intro s ms hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
      have hilt : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hne0 hsack
      rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)] at hlt
      rw [take_snoc_le_tw tr1 er (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr1[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_snoc_lt_tw (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend1 i j t0 hij hi hne0 s ms hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
        by rwa [take_snoc_le_tw tr1 er (by omega)], hocc⟩
    · -- RttSamplesOk
      intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne_tw hk (hne_r_rtt tk r).symm
      rw [getElem?_snoc_lt_tw hklt] at hk
      obtain ⟨j, xr, mr, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp1 k tk r hk
      refine ⟨j, xr, mr, hjk, by rwa [take_snoc_le_tw tr1 er (by omega)],
        by rwa [take_snoc_le_tw tr1 er (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)], ?_⟩
      rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ |
        ⟨hts_on, hticks⟩
      · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt_tw (by omega)],
          by rwa [take_snoc_le_tw tr1 er (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)], hr,
          by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
      · exact Or.inr ⟨by rwa [take_snoc_le_tw tr1 er (by omega)], hticks⟩
    · -- RttPerRttOk
      intro i j s n xr mr hij _ hi hj hck hss hso hocc hsamp
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_recv xr mr).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hss
      rw [take_snoc_le_tw tr1 er (by omega)] at hso
      rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)] at hocc
      have hjlt := hlt_tr_of_out s xr mr j hj hocc
      have hsamp1 := (rttSamplingPossible_append a tr1 [er] i j hjlt1).mp hsamp
      have hsamp0 := (rttSamplingPossible_append a tr [.received x m] i j hjlt).mp hsamp1
      obtain ⟨k, hik, hkre, tk, rk, hk⟩ := hNoRtt i j s n xr mr hij
        (by rw [← getElem?_snoc_lt_tw (x := Entry.received x m) (by omega)]; exact hi)
        (by rw [← getElem?_snoc_lt_tw (x := Entry.received x m) hjlt]; exact hj) hck
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := i) (by omega)]; exact hss)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := j) (by omega)]; exact hso)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := j) (by omega),
              ← take_snoc_le_tw tr (Entry.received x m) (k := j + 1) (by omega)]; exact hocc) hsamp0
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre0 : reactionEnd tr1 j = reactionEnd tr j :=
        reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hjlt
      refine ⟨k, hik, by rw [hre_tr1 j hjlt, hre0]; exact hkre, tk, rk, ?_⟩
      rw [getElem?_snoc_lt_tw (by omega)]
      show (tr ++ [Entry.received x m])[k]? = _
      rw [getElem?_snoc_lt_tw hklt]; exact hk
    · exact r1Ok_snoc_nonSend cfg a tr1 er hne_r_sent hR1_1
    · -- R2Ok
      refine ⟨fun j z n hj hss y hocc hout hsa r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_, ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent z n).symm
        rw [getElem?_snoc_lt_tw hjlt] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hss hout hsa hr2 ⊢
        exact hR2_1.1 j z n hj hss y hocc hout hsa r2 hr2
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_tim ti).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.timerExpired ti) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr1.length := by rw [htr1_len]; omega
        obtain ⟨k, tk, hir, hk⟩ := hR2_1.2.1 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hk⟩
        · have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            Or.inl (by rwa [getElem?_snoc_lt_tw hklt])⟩
        · have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            Or.inr ⟨by rwa [take_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw hklt]⟩⟩
      · exact forall_prefixes_snoc_tw hR2_1.2.2 trivial
    · intro i ti c' hc' hi
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti c')).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti c' hi)
    · exact forall_prefixes_snoc_tw hKeepAlive1 trivial
    · -- CongestionRecordsOk
      exact hCongRec1.snoc_nonSend_nonRecord hne_r_sent hne_r_cong
        (fun _ _ h => by dsimp only [er] at h; cases h)
    · -- CaPerRttOk
      intro i j s n xr mr hij hi hj hss hout
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_recv xr mr).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_append hjlt1] at hout
      have hjlt := hlt_tr_of_out s xr mr j hj
        (by obtain ⟨y, h1, h2, h3⟩ := hout; exact ⟨y, h1, h2 j hij (Nat.le_refl _), h3⟩)
      have hre_eq := hre_tr1 j hjlt
      have hre_le : reactionEnd tr1 j ≤ tr.length := by
        rw [reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hjlt]
        exact TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
      have hhi_lt : reactionEnd tr1 j - 1 < tr1.length := by
        have : j + 1 ≤ reactionEnd tr1 j := TcpLayerTopDataRfc.reactionEnd_gt tr1 j
        rw [htr1_len]; omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_lt_tw tr1 er hhi_lt]
      simp only [List.length_append, List.length_singleton]
      rw [range_filter_snoc_tw (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt1 i j s n xr mr hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr1.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr1 er (by omega)]
    · exact forall_prefixes_snoc_tw hCwndBnd1 trivial
    · -- EceTimerOk
      refine ⟨fun i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s n).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        have hilt := hlt_tr_of_recv_proc i xr mr hi hact
        rw [take_snoc_le_tw tr1 er (by omega)] at hmay hred hcv
        rw [take_snoc_le_tw tr1 er (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim1.1 i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        have hrto_eq : rtoAtReaction cfg.rto a (tr1 ++ [er]) i = rtoAtReaction cfg.rto a tr1 i := by
          unfold rtoAtReaction; rw [hre_tr1 i hilt]
          have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr1 i hilt1
          rw [take_snoc_le_tw tr1 er hre_le]
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)], by rwa [hrto_eq]⟩
      · have hklt1 := ecnHoldExpiry_snoc_lt hk rfl
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hklt1] at hk
        have hilt := hlt_tr_of_recv_proc i xr mr hi hact
        rw [take_snoc_le_tw tr1 er (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr1[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt_tw (by omega)])
        have hrto_eq : rtoAtReaction cfg.rto a (tr1 ++ [er]) i = rtoAtReaction cfg.rto a tr1 i := by
          unfold rtoAtReaction; rw [hre_tr1 i hilt]
          have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr1 i hilt1
          rw [take_snoc_le_tw tr1 er hre_le]
        rw [hrto_eq]
        exact hEceTim1.2 i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    · -- EcnResponseOk
      intro i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s n).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hest hmay hcv hred
      rw [take_snoc_le_tw tr1 er (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp1 i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
        by rwa [take_snoc_le_tw tr1 er (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
    · -- CwndReducedOk
      refine ⟨fun i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j s ms hij hj hnsyn hnd hnp => ?_,
        fun i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hcv hrec hect
        rw [take_snoc_le_tw tr1 er (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed1.1 i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hest hect hflight hprobe
        rw [take_snoc_le_tw tr1 er (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed1.2.1 i ti hi hest hect hflight hprobe j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s n).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hest hmay hect hcv hred
        rw [take_snoc_le_tw tr1 er (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed1.2.2.1 i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.cwndReduced ti)).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed1.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt_tw (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨xr, mr, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt_tw (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)], hlt, by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt_tw (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt_tw (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨xr, mr, by rwa [getElem?_snoc_lt_tw (by omega)], h1, h2,
            by rwa [take_snoc_le_tw tr1 er (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)]⟩))
    · -- CloseReportOk: handles `i = tr.length` via `k = tr.length + 1` (`er = .report x.t .aborted`, `resetReport` in TIME-WAIT)!
      intro i hi_lt
      refine ⟨fun xr mr hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        by_cases hieq : i = tr.length
        · subst hieq
          refine ⟨tr.length + 1, x.t, ?_, ?_⟩
          · unfold inResponse; simp; intro k hk; exact Or.inl hk
          · rw [List.getElem?_append_right (by rw [htr1_len])]
            simp [htr1_len, er, tr1, List.take_left, resetReport, hph_sync]
        · have hi1 : i + 1 < tr1.length := by rw [htr1_len]; omega
          obtain ⟨k, tk, hir, hk⟩ := (hCloseRep1 i hi1).1 xr mr hi hact
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr1 er (by omega)]; exact hk⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti cl)).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        exact False.elim (hno_closed_tr1 i ti cl hi)
    · -- UrgentReportOk
      intro i xr mr hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_recv_proc i xr mr hi hact
      rw [take_snoc_le_tw tr1 er (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ :=
        hUrgRep1 i xr mr hi (hre_lt1 i hilt) hact hest hfin uOff huo hcu hup
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hn⟩
    · exact forall_prefixes_snoc_tw hSendUrg1 trivial
    · -- WindowUpdateBackedOk
      intro i s ms hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_sent s ms).symm
      have hjlt1 : j < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hba hwu hall ⊢
      rw [take_snoc_le_tw tr1 er (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr1[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt_tw (by omega)])
      exact hWinUpd1 i s ms hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    · exact forall_prefixes_snoc_tw hUserState1 trivial
    · -- OpenOk
      refine ⟨fun i ti ci hi => ?_, fun i ti ci er0 hi l b r hci hbad j s ms hij hj hsyn => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_user ti ci).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen1.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j s ms hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun s ms hmem => ?_, fun xr mr hmem => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h | h; exact hs s ms h; exact absurd h.symm (hne_r_sent s ms)
          · rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h | h; exact hr xr mr h; exact absurd h.symm (hne_r_recv xr mr)
        · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
          rw [getElem?_snoc_lt_tw hjlt1] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr1[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt_tw (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j s ms hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt_tw hjlt1] at hjn)⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen1.2 i ti ci er0 hi l b r hci hbad j s ms hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
    · intro hnf; exact forall_prefixes_snoc_tw (hPush1 hnf) trivial
    · -- IcmpOk
      obtain ⟨hIcmp1, hPmtu1⟩ := hIcmp1
      refine ⟨?_, hPmtu1.append_neutral [er]
        (fun i ts ic => by cases i <;> simp [er])
        (fun i ts limit => by cases i <;> simp [er])⟩
      refine ⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩
      · have hi_le : i < tr1.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
        by_cases hieq : i = tr1.length
        · subst hieq; simp [er] at hi
        · have hilt1 : i < tr1.length := by omega
          rw [getElem?_snoc_lt_tw hilt1] at hi; exact hIcmp1.1 i ti ci hi
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_icmp ti ie).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.icmp ti ie) hi (fun _ _ h => by cases h)
        have hi1 : i + 1 < tr1.length := by rw [htr1_len]; omega
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le_tw tr1 er (by omega)] at hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp1.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt_tw hi1]⟩
        · refine ⟨fun s ms hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt1 := lt_of_getElem?_snoc_ne_tw hk (hne_r_sent s ms).symm
            rw [getElem?_snoc_lt_tw hklt1] at hk
            rw [take_snoc_le_tw tr1 er (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr1[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt_tw (by omega)] at hj⟩
            exact ((hIcmp1.2 i ti ie hi hi1).2 hsoft k hik hrep').1 s ms hk hrst
          · have hklt1 := lt_of_getElem?_snoc_ne_tw hk (hne_r_wire (.closed tk .abort)).symm
            rw [getElem?_snoc_lt_tw hklt1] at hk
            exact False.elim (hno_closed_tr1 k tk .abort hk)
    · exact forall_prefixes_snoc_tw hIpFields1 trivial
    · -- LossRecoveryOk
      refine ⟨fun i ti y hi _ hep => ?_, recoveryRoundOk_snoc_nonSend hLossRec1.2.1 hne_r_sent,
        fun i xr mr hi hrep _ => ?_, fun i xr mr hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr hlen7 => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_loss ti y).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.lossDetected ti y) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hLossRec1.1 i ti y hi (hre_lt1 i hilt) hep
        have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hle⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        rw [take_snoc_le_tw tr1 er (by omega)] at hrep
        have hilt := hlt_tr_of_repairs i xr mr hi hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hLossRec1.2.2.1 i xr mr hi hrep (hre_lt1 i hilt)
        have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hle⟩
      · have hklt1 := lt_of_getElem?_snoc_ne_tw hk (hne_r_cong tk cv).symm
        have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hklt1] at hk
        rw [take_snoc_le_tw tr1 er (by omega)] at hrep
        have hilt := hlt_tr_of_repairs i xr mr hi hrep
        rw [take_snoc_le_tw tr1 er (by omega)] at hcub hpc
        rw [hre_tr1 i hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr1[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr1 i ≤ j →
                 ∀ pc', congestionNow (tr1.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hbj e' hj
          have hm := hmid j hij hbj e' (by rwa [getElem?_snoc_lt_tw (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [hre_tr1 i hilt]; exact hre) pc'
              (by rwa [take_snoc_le_tw tr1 er (by omega)])
          | _ => exact hm
        exact hLossRec1.2.2.2.1 i xr mr hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_recv x' m').symm
        have hi'lt1 : i' < tr1.length := by omega
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hi'lt1] at hi'
        rw [getElem?_snoc_lt_tw hjlt1] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hrep
        rw [take_snoc_le_tw tr1 er (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append hjlt1] at hout
        have hjlt := hlt_tr_of_out s x' m' j hj
          (by obtain ⟨y, h1, h2, h3⟩ := hout; exact ⟨y, h1, h2 j hi'j (Nat.le_refl _), h3⟩)
        have hre_eq := hre_tr1 j hjlt
        have hre_le : reactionEnd tr1 j ≤ tr.length := by
          rw [reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hjlt]
          exact TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
        have hhi_lt : reactionEnd tr1 j - 1 < tr1.length := by
          have : j + 1 ≤ reactionEnd tr1 j := TcpLayerTopDataRfc.reactionEnd_gt tr1 j
          rw [htr1_len]; omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_lt_tw tr1 er hhi_lt]
        simp only [List.length_append, List.length_singleton]
        rw [range_filter_snoc_tw (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr1 j - 1 → ∀ e', tr1[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr1 i ≤ k →
                 ∀ pc', congestionNow (tr1.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hbk e' hk
          have hm := hmid k hik hbk e' (by rwa [getElem?_snoc_lt_tw (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [hre_tr1 i (by omega)]; exact hre) pc'
              (by rwa [take_snoc_le_tw tr1 er (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec1.2.2.2.2.1 i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr1.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr1 er (by omega)]
      · dsimp only; intro hdisj
        have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_loss ti y).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.lossDetected ti y) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ :=
          hLossRec1.2.2.2.2.2.1 i ti y hi (hre_lt1 i hilt) hdisj
        have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt],
          hpc, h1, h2, h3, h4⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_sent s n).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        rw [take_snoc_le_tw tr1 er (by omega)] at hss hep hr
        refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_snoc_noStreamSend hilt1 ?_))
          (hLossRec1.2.2.2.2.2.2 i s n ep r hi hss hep hr hlen7)
        intro s0 n0 h0
        exact absurd h0 (hne_r_sent s0 n0)
    · -- LocalAddressOk
      intro i j s ms hij hj
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hjlt1] at hj
      obtain ⟨h1, h2⟩ := hLocAddr1 i j s ms hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt_tw hilt1] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt_tw hilt1] at hi)⟩
    · intro xr mr hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h; exact hRetRoute1 xr mr h; exact absurd h.symm (hne_r_recv xr mr)
    · exact forall_prefixes_snoc_tw hSendData1 trivial
    · exact forall_prefixes_snoc_tw hSendAfter1 trivial
    · exact forall_prefixes_snoc_tw hFinAfter1 trivial
    · exact forall_prefixes_snoc_tw hAbortCall1 (fun _ => trivial)
    · exact forall_prefixes_snoc_tw hRecvData1 trivial
    · intro i ti hi
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti .abort)).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti .abort hi)
    · exact forall_prefixes_snoc_tw hRefused1 trivial
    · -- CloseCallOk
      refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti .userClose)).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti .userClose hi)
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_user ti .close).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.user ti .close) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at hlv hph ⊢
        have hi_tr : tr[i]? = some (.user ti .close) := by rwa [getElem?_snoc_lt_tw hilt] at hi
        have hlv_tr : connectionLive a (tr.take i) reopened = true := by
          rwa [take_snoc_le_tw tr (.received x m) (by omega)] at hlv
        have hph_tr : phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent := by
          rwa [take_snoc_le_tw tr (.received x m) (by omega)] at hph
        obtain ⟨hnc1, hnc2⟩ := hNoClose i ti hi_tr hlv_tr hph_tr
        have hi1 : i + 1 < tr1.length := by rw [htr1_len]; omega
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall1.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
        · have hq_tr : 0 < queued a (tr.take i) := by
            rwa [take_snoc_le_tw tr (.received x m) (by omega)] at hq
          have hi2 : i + 2 < tr1.length := by have := hnc2 hq_tr; rw [htr1_len]; omega
          obtain ⟨k, tk, hir, hk⟩ := (hCloseCall1.2 i ti hi hlv hph).2 hq hi2
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
    · exact forall_prefixes_snoc_tw hLossDet1 trivial
    · exact forall_prefixes_snoc_tw hSynReq1 trivial
    · -- UserTimeoutOk
      refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_tim ti).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.timerExpired ti) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at hexp
        have hi2 : i + 2 < tr1.length := by
          rw [getElem?_snoc_lt_tw hilt] at hi
          rw [take_snoc_le_tw tr (.received x m) (by omega)] at hexp
          have := hNoUtExp i ti hi hexp; rw [htr1_len]; omega
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim1.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)], by rwa [getElem?_snoc_lt_tw hklt],
            fun j hij hjk s ms => by rw [getElem?_snoc_lt_tw (by omega)]; exact hns j hij hjk s ms⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim1.1 i ti hi hexp).2 hi2
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti .timeout)).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti .timeout hi)
    · -- ReportSoundOk: `i = tr1.length` (`er = .report x.t .aborted`) points to `j = tr.length` (`received x m`)!
      refine ⟨?_, ?_, ?_, ?_⟩
      rotate_left
      · exact timestampOfferOkWith_snoc (fun s n eq => (hne_r_sent s n eq).elim)
          (fun _ _ eq _ => by simp [er] at eq) hTsOffer1
      · exact hChallenge1.snoc_nonReceive (fun _ _ eq => by simp [er] at eq)
      · exact ⟨hIsn1.1.snoc_nonSend hne_r_sent,
          hIsn1.2.snoc (fun t => hne_r_wire (.closed t .orphanExpired))⟩
      intro i ti r hi
      have hi_le : i < tr1.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      by_cases hieq : i = tr1.length
      · subst hieq
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          er, Option.some.injEq, Entry.report.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        left
        refine ⟨tr.length, x, m, ?_, ?_, hact_rst⟩
        · unfold inResponse; simp [htr1_len]; intro k hk; exact Or.inl hk
        · rw [getElem?_snoc_lt_tw (by rw [htr1_len]; omega)]
          simp [tr1]
      · have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hrs := hRepSound1 i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse_tw hir
          exact ⟨j, tc, cl, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rwa [getElem?_snoc_lt_tw (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, xr, mr, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inl ⟨j, xr, mr, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)], hact⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)]⟩)
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)]⟩))
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)]⟩)))
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse_tw hir
          exact ⟨j, x, m, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rwa [getElem?_snoc_lt_tw (by omega)], hact,
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse_tw hir
          exact ⟨j, tu, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rwa [getElem?_snoc_lt_tw (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, ti', ie, hir, hj, h1, h2, h3, h4, hinf⟩ := hrs
          have hji := lt_of_inResponse_tw hir
          exact ⟨j, ti', ie, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rwa [getElem?_snoc_lt_tw (by omega)], h1, h2, h3, h4,
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | excessiveRetransmission =>
          obtain ⟨y, ho, hreach, hpa⟩ := hrs
          exact ⟨y, by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | userTimeout =>
          rcases hrs with ⟨j, tc, hir, hj, hexp⟩ | ⟨j, te, hir, hj, hexp⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)],
              by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr ⟨j, te, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)],
              by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | abandoned n =>
          rcases hrs with ⟨j, x, m, hir, hj, hact, hposq, hleq⟩ |
              ⟨j, tc, c, hir, hj, hc, hposq, hleq⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)], hact,
              by rwa [take_snoc_le_tw tr1 er (by omega)],
              by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr ⟨j, tc, c, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)], hc,
              by rwa [take_snoc_le_tw tr1 er (by omega)],
              by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | urgent n =>
          obtain ⟨j, xr, mr, hji, hre, hj, hact, hest, hfin, uOff, huo, hlt, hup, hn⟩ := hrs
          have hjlt := hlt_tr_of_recv_proc j xr mr hj hact
          exact ⟨j, xr, mr, hji, by rwa [hre_tr1 j hjlt],
            by rwa [getElem?_snoc_lt_tw (by omega)], hact,
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)], uOff,
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
  -- Prove `NoPendingEndpointObligations` on `tr2`
  have hno2 : NoPendingEndpointObligations cfg a tr2 reopened cookie := by
    rw [htr2_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i xr mr hi _
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
      simp; omega
    · intro i ti cl hi _
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti cl)).symm
      simp; omega
    · intro i xr mr hi hact
      dsimp only; intro hest hfin uOff huo hcu hup
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_recv_proc i xr mr hi hact
      rw [take_snoc_le_tw tr1 er (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ :=
        hUrgRep1 i xr mr hi (hre_lt1 i hilt) hact hest hfin uOff huo hcu hup
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hn⟩
    · intro i ti ic hi _ _ _; have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_icmp ti ic).symm; simp; omega
    · intro i ti hi _ _
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_user ti .close).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_not_recv i (.user ti .close) hi (fun _ _ h => by cases h)
      exact ⟨by simp; omega, fun _ => by simp [htr1_len]; omega⟩
    · intro i ti hi _ _ _ _ _ _; have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_tim ti).symm; simp; omega
    · intro i ti y hi hep
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_loss ti y).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_not_recv i (.lossDetected ti y) hi (fun _ _ h => by cases h)
      rw [take_snoc_le_tw tr1 er (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hLossRec1.1 i ti y hi (hre_lt1 i hilt) hep
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hle⟩
    · intro i xr mr hi hrep
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      rw [take_snoc_le_tw tr1 er (by omega)] at hrep
      have hilt := hlt_tr_of_repairs i xr mr hi hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hLossRec1.2.2.1 i xr mr hi hrep (hre_lt1 i hilt)
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hle⟩
    · intro i ti y hi
      dsimp only; intro hdisj
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_loss ti y).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_not_recv i (.lossDetected ti y) hi (fun _ _ h => by cases h)
      rw [take_snoc_le_tw tr1 er (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ :=
        hLossRec1.2.2.2.2.2.1 i ti y hi (hre_lt1 i hilt) hdisj
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt],
        hpc, h1, h2, h3, h4⟩
    · intro i j s n xr mr hij hi hj hck hss hso hocc hsamp
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_recv xr mr).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hss
      rw [take_snoc_le_tw tr1 er (by omega)] at hso
      rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)] at hocc
      have hjlt := hlt_tr_of_out s xr mr j hj hocc
      have hsamp1 := (rttSamplingPossible_append a tr1 [er] i j hjlt1).mp hsamp
      have hsamp0 := (rttSamplingPossible_append a tr [.received x m] i j hjlt).mp hsamp1
      obtain ⟨k, hik, hkre, tk, rk, hk⟩ := hNoRtt i j s n xr mr hij
        (by rw [← getElem?_snoc_lt_tw (x := Entry.received x m) (by omega)]; exact hi)
        (by rw [← getElem?_snoc_lt_tw (x := Entry.received x m) hjlt]; exact hj) hck
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := i) (by omega)]; exact hss)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := j) (by omega)]; exact hso)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := j) (by omega),
              ← take_snoc_le_tw tr (Entry.received x m) (k := j + 1) (by omega)]; exact hocc) hsamp0
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre0 : reactionEnd tr1 j = reactionEnd tr j :=
        reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hjlt
      refine ⟨k, hik, by rw [hre_tr1 j hjlt, hre0]; exact hkre, tk, rk, ?_⟩
      rw [getElem?_snoc_lt_tw (by omega)]
      show (tr ++ [Entry.received x m])[k]? = _
      rw [getElem?_snoc_lt_tw hklt]; exact hk
    · intro i ti hi hexp
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_tim ti).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_not_recv i (.timerExpired ti) hi (fun _ _ h => by cases h)
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr (.received x m) (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; simp [htr1_len]; omega
    · intro i ti hi _
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti .timeout)).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti .timeout hi)
  have howed2 : owedReplies a (proj tr2) = [] := by
    rw [hproj2, hproj1, owedReplies_snoc_tw hph_sync, hact_rst]
  have hpab2 : pendingAbort a (proj tr2) = false := by
    rw [hproj2, hproj1]; exact pendingAbort_snoc_tw a (proj tr) x
  have hend2 : ended (proj tr2) = true := by
    rw [hproj2, hproj1]; exact ended_snoc_tw_reset hact_rst
  have hret2 : RetransmittedOnExpiry a tr2 := fun _ _ _ _ _ => Or.inr (Or.inr hend2)
  have hact2 : ActiveOpenSentOk net a tr2 := fun _ _ _ _ _ _ _ => Or.inr hend2
  exact ⟨het2, (by exact_flag hno2), howed2, hpab2, hend2, hret2, hact2⟩

end TcpLayerTopCloseArriveTwRfc
