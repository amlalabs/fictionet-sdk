import TcpProtoSpec.Endpoint
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc)
open TcpLayerTopTimersUserTimeout (inResponse_append_of_lt)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersSendEndpoint

/-! ## 3. Main preservation theorem -/

/-- Preservation of `EndpointTraceUntimed` and `NoPendingEndpointObligations` when
appending an `Entry.sent x m` (either non-RST, or an owed-reply RST) to a live
(`ended = false`, `abortCall = false`) trace. -/
theorem endpointTraceUntimed_and_noPending_snoc_sent
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (x : Tx) (m : SendMore)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ y ∈ tr, y.time ≤ x.t)
    (hrst_owed : x.seg.header.flags.rst = true → owedReplies a (proj tr) ≠ [])
    (hne : ended (proj tr) = false)
    (hno_abort : tr.any Entry.abortCall = false)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [Entry.sent x m])))
    (hobl : SentEndpointObl net (cfgOf secret) cfg a tr x m (handedOff || reopened))
    (timestamp : x.seg.isSynAck = true → !(ourSyns (proj tr)).any (·.isInitialSyn) = true →
      ∀ syn, peerInitialSyn (proj tr) = some syn →
        (!x.seg.tsValues.isEmpty) =
          (match (txs (proj tr)).find? (fun tx => tx.seg.isSynAck) with
          | some first => !first.seg.tsValues.isEmpty
          | none => passiveSynOffer a tr reopened && !syn.tsValues.isEmpty))
    (hopened : x.seg.isInitialSyn = true → openedActively tr = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.sent x m]) reopened
      staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ [Entry.sent x m]) reopened (cookie := cookie) := by
  let e : Entry M := Entry.sent x m
  let tr' : List (Entry M) := tr ++ [e]
  have hne_recv : ∀ y n, e ≠ .received y n := fun _ _ h => by simp [e] at h
  have hne_user : ∀ t0 c, e ≠ .user t0 c := fun _ _ h => by simp [e] at h
  have hne_ref : ∀ t0 c er, e ≠ .refused t0 c er := fun _ _ _ h => by simp [e] at h
  have hne_tim : ∀ t0, e ≠ .timerExpired t0 := fun _ h => by simp [e] at h
  have hne_rtt : ∀ t0 r, e ≠ .rtt t0 r := fun _ _ h => by simp [e] at h
  have hne_cong : ∀ t0 c, e ≠ .congestion t0 c := fun _ _ h => by simp [e] at h
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := fun _ h => by simp [e] at h
  have hne_rep : ∀ t0 r, e ≠ .report t0 r := fun _ _ h => by simp [e] at h
  have hne_icmp : ∀ t0 ie, e ≠ .icmp t0 ie := fun _ _ h => by simp [e] at h
  have hne_loss : ∀ t0 y, e ≠ .lossDetected t0 y := fun _ _ h => by simp [e] at h
  have hne_cl : ∀ t0 c, e ≠ .wire (.closed t0 c) := fun _ _ h => by simp [e] at h
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  constructor
  -- Part 1: EndpointTraceUntimed
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro y hy
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl
      · exact hShape y h
      · trivial
    · exact entryTimesOk_snoc_sent hTimes ht
    -- RttClearOk
    · exact forall_prefixes_snoc hRttClear trivial
    -- RetransmitTimingOk
    · exact forall_prefixes_snoc hRetxTim hobl.retxTim_new
    -- TimeoutResendOk
    · intro i j t0 hij hi hne_o
      dsimp only
      intro y n hj hsack hmid hlt hdata hretx z hz
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hne_o hsack
      by_cases hjeq : j = tr.length
      · subst hjeq
        simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
          List.take_append_of_le_length (by omega)] at hlt
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hretx hz
        have hmid' : ∀ k, i < k → k < tr.length → ∀ r m', tr[k]? = some (.received r m') →
            r.d.action = .process → r.seg.sackValues = [] :=
          fun k hik hkj r m' hk => hmid k hik hkj r m' (by rwa [List.getElem?_append_left (by omega)])
        obtain ⟨k, w, o, hik, hkj, hk, hss, hocc⟩ :=
          hobl.timResend_new i t0 hilt hi hne_o hsack hmid' hlt hdata hretx z hz
        exact ⟨k, w, o, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], hocc⟩
      · have hjlt : j < tr.length := by omega
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hlt
        rw [List.take_append_of_le_length (by omega)] at hretx hz
        have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
            r.d.action = .process → r.seg.sackValues = [] :=
          fun k hik hkj r m' hk => hmid k hik hkj r m' (by rwa [List.getElem?_append_left (by omega)])
        obtain ⟨k, w, o, hik, hkj, hk, hss, hocc⟩ :=
          hTimResend i j t0 hij hi hne_o y n hj hsack hmid' hlt hdata hretx z hz
        exact ⟨k, w, o, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r)
      rw [List.getElem?_append_left hklt] at hk
      obtain ⟨j, y, n, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, y, n, hjk, by rwa [List.take_append_of_le_length (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, o, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · exact Or.inl ⟨i, s, o, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], hr,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · exact Or.inr ⟨by rwa [List.take_append_of_le_length (by omega)], hticks⟩
    -- RttPerRttOk
    · intro i j s n r m' hij _ hi hj hck hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, rv, hk⟩ := hNoRtt i j s n r m' hij hi hj hck hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_sent tr x m hjlt], tk, rv, by rwa [List.getElem?_append_left hklt]⟩
    -- R1Ok
    · exact hobl.r1_ok
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout hsa r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_,
        forall_prefixes_snoc hR2.2.2 hobl.retry_ack_threshold⟩
      · have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss hout hsa hr2 ⊢
          exact hobl.r2_new hss y hocc hout hsa r2 hr2
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hss hout hsa hr2 ⊢
          exact hR2.1 j z n hj hss y hocc hout hsa r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2.1 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hp, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt],
            Or.inl (by rwa [List.getElem?_append_left hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], Or.inr ⟨?_, ?_⟩⟩
          · rw [List.take_append_of_le_length (by omega)]; exact hp
          · rwa [List.getElem?_append_left hklt]
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti c)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)]
      rcases hTimClose i ti c hc hi with ⟨j, te, y, r2, hir, hj, hrest⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], ?_⟩
        rw [List.take_append_of_le_length (by omega)]
        exact hrest
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact forall_prefixes_snoc hKeepAlive hobl.keepAlive_new
    -- CongestionRecordsOk
    · refine ⟨forall_prefixes_snoc hCongRec.1 trivial,
        fun i ti hi hest hcs heo hprobe j y n hij hj hss hdata => ?_,
        fun i r m' hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hest hcs heo hprobe
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
            hobl.congRec_new_tim i ti hilt hi hest hcs heo hprobe hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hcwnd,
            fun hnr0 => by rw [List.take_append_of_le_length (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
            hCongRec.2.1 i ti hi hest hcs heo hprobe j y n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hcwnd,
            fun hnr0 => by rw [List.take_append_of_le_length (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hacks hrec hlep hpc
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
            hobl.congRec_new_ack i r m' hilt hi hacks hrec hlep pc hpc hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hle⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
            hCongRec.2.2.1 i r m' hi hacks hrec hlep pc hpc j s n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hpc
        rw [List.take_append_of_le_length (by omega : i + 1 ≤ tr.length)] at hcap
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :
            ∃ k tk cv, i < k ∧ k < j ∧ tr[k]? = some (.congestion tk cv) := by
          by_cases hjeq : j = tr.length
          · subst j
            simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
            exact hobl.congRec_new_pmtu i ti lim hilt hi pc hpc hcap hss hdata
          · rw [List.getElem?_append_left (by omega)] at hj
            rw [List.take_append_of_le_length (by omega)] at hss
            exact hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
    -- CaPerRttOk
    · intro i j s n r m' hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
      have hre_eq := reactionEnd_snoc_sent tr x m hjlt
      have hre_le := reactionEnd_le_length_local tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_lt_local tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc_false tr.length _ (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n r m' hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_snoc hCwndBnd hobl.cwndBnd_new
    -- EceTimerOk
    · refine ⟨fun i r m' hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i r m' hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hnew
          obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
            hobl.eceTim_new i r m' hilt hi hact hece hmay hred cv hcv hcwnd hnew
          exact ⟨k, tk, hik, hkj, by rw [List.getElem?_append_left hkj]; exact hk,
            by rwa [rtoAtReaction_snoc_sent cfg.rto a tr x m hilt]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hnew
          obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
            hEceTim.1 i r m' hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
            by rwa [rtoAtReaction_snoc_sent cfg.rto a tr x m hilt]⟩
      · have hklt := ecnHoldExpiry_snoc_lt hk rfl
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hklt] at hk
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
        rw [rtoAtReaction_snoc_sent cfg.rto a tr x m hilt]
        exact hEceTim.2 i r m' hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i r m' pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hmay hcv hred
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
          hobl.ecnResp_new i r m' pc hilt hi hact hece hest hmay hcv hred hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hjlt : j < tr.length := by omega
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
          hEcnResp i r m' pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j y n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect heo hprobe j y n hij hj hnsyn hnd hnp => ?_,
        fun i r m' pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cong ti cv)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hcv hrec hect
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hobl.cwndRed_new_cong i ti cv pc hilt hi hcv hlt hrec hect hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j y n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hest hect heo hprobe
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hobl.cwndRed_new_tim i ti hilt hi hest hect heo hprobe hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hCwndRed.2.1 i ti hi hest hect heo hprobe j y n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hest hmay hect hcv hred
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hobl.cwndRed_new_ece i r m' pc hilt hi hact hece hest hmay hect hcv hcwnd hred hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hCwndRed.2.2.1 i r m' pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [List.getElem?_append_left (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨r, m', hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [List.getElem?_append_left (by omega)],
            by rwa [List.take_append_of_le_length (by omega)], hlt, by rwa [List.take_append_of_le_length (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [List.getElem?_append_left (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [List.getElem?_append_left (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨r, m', by rwa [List.getElem?_append_left (by omega)], h1, h2,
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun r m' hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i r m' hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 r m' hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl)
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
    -- UrgentReportOk
    · intro i r m' hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i r m' hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_snoc hSendUrg hobl.sendUrg_new
    -- WindowUpdateBackedOk
    · intro i y n hi
      dsimp only
      intro hba hwu hall j tj o hji hj hack hnsyn hnrst_t hmid
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      have hjlt : j < tr.length := by omega
      rw [List.getElem?_append_left hjlt] at hj
      have hmid' : ∀ k, j < k → k < i → ∀ w p0, tr[k]? = some (.sent w p0) →
          !(w.seg.header.flags.ack && !w.seg.header.flags.syn && !w.seg.header.flags.rst) :=
        fun k hjk hki w p0 hk => hmid k hjk hki w p0 (by rwa [List.getElem?_append_left (by omega)])
      by_cases hieq : i = tr.length
      · subst hieq
        simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hba hwu hall ⊢
        rw [List.take_append_of_le_length (by omega)]
        exact hobl.winUpd_new hba hwu hall j tj o hjlt hj hack hnsyn hnrst_t hmid'
      · have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hba hwu hall ⊢
        rw [List.take_append_of_le_length (by omega)]
        exact hWinUpd i y n hi hba hwu hall j tj o hji hj hack hnsyn hnrst_t hmid'
    -- UserCallsStateOk
    · exact forall_prefixes_snoc hUserState trivial
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j y n hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti ci)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j y n hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun y n hy => ?_, fun y n hy => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with h | h
            · exact hs y n h
            · obtain ⟨rfl, rfl⟩ := Entry.sent.inj h
              rw [hobl.open_local_addr]; exact hla
          · rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with h | h
            · exact hr y n h
            · exact absurd h.symm (hne_recv y n)
        · have hj_le : j < tr.length + 1 := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
          have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
              w.seg.header.flags.syn = false :=
            fun k hik hkj w o hk => hmid k hik hkj w o (by rwa [List.getElem?_append_left (by omega)])
          by_cases hjeq : j = tr.length
          · subst hjeq
            simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            subst hci
            obtain ⟨k, sk, addr, hik, hkl, hk, hma⟩ :=
              hobl.open_source_sel i ti b r hilt hi hb hval hsyn hmid'
            refine ⟨k, sk, addr, hik, hkl, by rwa [List.getElem?_append_left (by omega)], fun o hjo => ?_⟩
            simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hjo
            rw [← hjo.2]; exact hma
          · have hjlt : j < tr.length := by omega
            rw [List.getElem?_append_left hjlt] at hj
            obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j y n hij hj hsyn hmid'
            exact ⟨k, sk, addr, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
              fun o hjn => haddr o (by rwa [List.getElem?_append_left hjlt] at hjn)⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_ref ti ci er)
        rw [List.getElem?_append_left hilt] at hi
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          subst hci
          obtain ⟨k, tk, l', b', r', hkl, hk⟩ := hobl.open_refused i ti l b r er hilt hi hbad hsyn
          exact ⟨k, tk, l', b', r', hkl, by rwa [List.getElem?_append_left hkl]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j y n hij hj hsyn
          exact ⟨k, tk, l', b', r', hkj, by rwa [List.getElem?_append_left (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_snoc (hPush hnf) (hobl.push_new hnf)
    -- IcmpOk
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti _)
        rw [List.getElem?_append_left hilt] at hi
        exact hIcmp.1.1 i ti ci hi
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie)
        rw [List.getElem?_append_left hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [List.take_append_of_le_length (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.1.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [List.getElem?_append_left hi1]⟩
        · refine ⟨fun y n hk hrst => ?_, fun tk hk => ?_⟩
          · have hk_le : k < tr.length + 1 := by
              have := (List.getElem?_eq_some_iff.mp hk).1; simpa [tr'] using this
            by_cases hkeq : k = tr.length
            · subst hkeq
              simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hk
              obtain ⟨rfl, rfl⟩ := hk
              rw [show tr'.take tr.length = tr from List.take_left]
              exact hrst_owed hrst
            · have hklt : k < tr.length := by omega
              have hi1 : i + 1 < tr.length := by omega
              rw [List.getElem?_append_left hklt] at hk
              rw [List.take_append_of_le_length (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
              exact ((hIcmp.1.2 i ti ie hi hi1).2 hsoft k hik hrep').1 y n hk hrst
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_cl tk .abort)
            have hi1 : i + 1 < tr.length := by omega
            rw [List.getElem?_append_left hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
            exact ((hIcmp.1.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
      · apply hIcmp.2.append_neutral [e]
        · intro k t0 ic
          cases k <;> simp [e]
        · intro k t0 n
          cases k <;> simp [e]
    -- IpFieldsOk
    · exact forall_prefixes_snoc hIpFields hobl.ipFields_new
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, hobl.recovery_round_ok,
        fun i r m' hi hrep _ => ?_, fun i r m' hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n r m' hi hrep i' hii' hi'j hi' hss r' m'' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, hobl.lossRec7_ok⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
          by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
          by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv)
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hklt] at hk
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hcub hpc
        have hre_i := reactionEnd_snoc_sent tr x m hilt
        rw [hre_i] at hrek hmid
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' => reactionEnd tr i ≤ j → ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have h0 := hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hle pc' hpc'
            exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
          | _ => exact h0
        exact hLossRec.2.2.2.1 i r m' hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r' m'')
        have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        have hi'lt : i' < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hi'lt] at hi'
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
        have hre_i := reactionEnd_snoc_sent tr x m hilt
        have hre_eq := reactionEnd_snoc_sent tr x m hjlt
        have hre_le := reactionEnd_le_length_local tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq, hre_i] at hmid
        rw [hre_eq]
        rw [maxSmssInRange_snoc_lt_local tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_false tr.length _ (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' => reactionEnd tr i ≤ k → ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have h0 := hmid k hik hkh e' (by rwa [List.getElem?_append_left (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hle pc' hpc'
            exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
          | _ => exact h0
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n r m' hi hrep i' hii' hi'j hi' hss r' m'' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
          by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
    -- LocalAddressOk
    · intro i j y n hij hj
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      have hilt : i < tr.length := by omega
      by_cases hjeq : j = tr.length
      · subst hjeq
        simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact ⟨fun w o hi => hobl.locAddr_new.1 i w o hilt (by rwa [List.getElem?_append_left hilt] at hi),
          fun w o hi => hobl.locAddr_new.2 i w o hilt (by rwa [List.getElem?_append_left hilt] at hi)⟩
      · have hjlt : j < tr.length := by omega
        rw [List.getElem?_append_left hjlt] at hj
        obtain ⟨h1, h2⟩ := hLocAddr i j y n hij hj
        exact ⟨fun w o hi => h1 w o (by rwa [List.getElem?_append_left hilt] at hi),
          fun w o hi => h2 w o (by rwa [List.getElem?_append_left hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro r m' hr
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with h | h
      · exact hRetRoute r m' h
      · exact absurd h.symm (hne_recv r m')
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_snoc hSendData hobl.sendData_new
    · exact forall_prefixes_snoc hSendAfter trivial
    · exact forall_prefixes_snoc hFinAfter hobl.finAfter_new
    · exact forall_prefixes_snoc hAbortCall (fun hab => by rw [hno_abort] at hab; cases hab)
    · exact forall_prefixes_snoc hRecvData trivial
    -- AbortCloseOk (vacuous since ended = false)
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .abort)
      rw [List.getElem?_append_left hilt] at hi
      exact absurd hi (no_closed_abort_of_not_ended hne i ti)
    -- RefusedOk
    · exact forall_prefixes_snoc hRefused trivial
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .userClose)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_snoc hLossDet trivial
    · exact forall_prefixes_snoc hSynReq hopened
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt],
            fun j hij hjk y n => by rw [List.getElem?_append_left (by omega)]; exact hns j hij hjk y n⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_of_lt tr [e] hklt])
        · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
            by rwa [inResponse_append_of_lt tr [e] hilt], by rwa [inResponse_append_of_lt tr [e] hklt]⟩
    -- ReportSoundOk
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti r)
      rw [List.getElem?_append_left hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tc, cl, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, y, n, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, y, n, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], hact⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩)
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩)))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], hact,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tu, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
      | urgent n =>
        obtain ⟨j, y, o, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, y, o, hji, by rwa [reactionEnd_snoc_sent tr x m (by omega)],
          by rwa [List.getElem?_append_left (by omega)], hact,
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
          uOff, by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, t0, ie, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], h1, h2, h3, h4,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      | excessiveRetransmission =>
        rw [List.take_append_of_le_length (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, te, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      | abandoned n =>
        rcases hrs with ⟨j, x, m, hir, hj, hact, hposq, hleq⟩ |
            ⟨j, tc, c, hir, hj, hc, hposq, hleq⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, x, m, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], hact,
            by rwa [List.take_append_of_le_length (by omega)],
            by rwa [List.take_append_of_le_length (by omega)]⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr ⟨j, tc, c, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], hc,
            by rwa [List.take_append_of_le_length (by omega)],
            by rwa [List.take_append_of_le_length (by omega)]⟩
    · refine ⟨?_, ?_⟩
      · intro j sent more entry synAck passive syn initial
        by_cases before : j < tr.length
        · rw [List.getElem?_append_left before] at entry
          rw [List.take_append_of_le_length (Nat.le_of_lt before)] at passive initial ⊢
          exact hTsOffer.1 j sent more entry synAck passive syn initial
        · have atEnd : j = tr.length := by
            have bound := (List.getElem?_eq_some_iff.mp entry).1
            simp only [List.length_append, List.length_singleton] at bound
            omega
          subst j
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at entry
          obtain ⟨rfl, rfl⟩ := entry
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at passive initial ⊢
          exact timestamp synAck passive syn initial
      · intro i received more entry waiting
        have before := lt_of_getElem?_snoc_ne entry (hne_recv received more)
        rw [List.getElem?_append_left before] at entry
        rw [List.take_append_of_le_length (Nat.le_of_lt before)] at waiting ⊢
        exact hTsOffer.2 i received more entry waiting
    · exact hChallenge.snoc_nonReceive hne_recv
    · exact ⟨fun handed ck fresh => forall_prefixes_snoc (hIsn.1 handed ck fresh) (hobl.isn_new (by rw [handed, fresh]; rfl)),
        hIsn.2.snoc (fun _ same => nomatch same)⟩
  -- Part 2: NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r m' hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      have := hNoReset i r m' hi hact; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl)
      rw [List.getElem?_append_left hilt] at hi
      have := hNoClosed i ti cl hi hfin; simp only [List.length_append, List.length_singleton]; omega
    · intro i r m' hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i r m' hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i r m' hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n r m' hij hi hj hck hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, rv, hk⟩ := hNoRtt i j s n r m' hij hi hj hck hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_sent tr x m hjlt], tk, rv, by rwa [List.getElem?_append_left hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_append_of_lt tr [e] hklt])
      · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
          by rwa [inResponse_append_of_lt tr [e] hilt], by rwa [inResponse_append_of_lt tr [e] hklt]⟩

#print axioms endpointTraceUntimed_and_noPending_snoc_sent

end TcpLayerTopTimersSendEndpoint
