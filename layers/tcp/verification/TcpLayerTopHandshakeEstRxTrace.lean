import TcpLayerTopHandshakePreEstRxTrace

/-! # Pure `TcpProtoSpec` endpoint-trace preservation for `SYN-SENT` / `SYN-RECEIVED` → `ESTABLISHED`

100% pure `TcpProtoSpec` (ZERO dependence on Aeneas or `TcpLayerTopInv`):
Covers handshake completion (`established a (proj tr) = false` → `established a (proj tr ++ [.received x]) = true`)
with burst:
  `estBurst M x m rtt cg urg = [.received x m] ++ rtt? ++ [.congestion x.t cg] ++ urg?`
* `endpointTraceUntimed_and_noPending_est_rx`: proves `EndpointTraceUntimed` and
  `NoPendingEndpointObligations` on `tr ++ estBurst M x m rtt cg urg`.
* `RowMatchesInc` trace-update equations (`proj`, `congestionNow`, `dupAcks`, `inRecovery`,
  `lossEpisode`, `rtoAfter`, `lastCall`, `sendStream`, `receivedStream`, `written`, `sentNew`,
  `any closeCall/abortCall`, `sentOnce`).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeTickTrace
open TcpLayerTopHandshakePreEstRxTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeEstRxTrace

/-! ## Burst definition and structural helpers -/

def estBurst (M : Type) (x : Rx) (m : RecvMore) (rtt : Option Nat)
    (cg : CongestionVars) (urg : Option Nat) : List (Entry M) :=
  [.received x m] ++
  (match rtt with | none => [] | some r => [.rtt x.t r]) ++
  [.congestion x.t cg] ++
  (match urg with | none => [] | some n => [.report x.t (.urgent n)])

def estTail (M : Type) (t : Nat) (rtt : Option Nat) (cg : CongestionVars)
    (urg : Option Nat) : List (Entry M) :=
  (match rtt with | none => [] | some r => [.rtt t r]) ++
  [.congestion t cg] ++
  (match urg with | none => [] | some n => [.report t (.urgent n)])

theorem estBurst_eq_cons (M : Type) (x : Rx) (m : RecvMore) (rtt : Option Nat)
    (cg : CongestionVars) (urg : Option Nat) :
    estBurst M x m rtt cg urg = .received x m :: estTail M x.t rtt cg urg := by
  unfold estBurst estTail
  cases rtt <;> cases urg <;> rfl

theorem estTail_all_reaction {M : Type} (t : Nat) (rtt : Option Nat) (cg : CongestionVars)
    (urg : Option Nat) :
    ∀ e ∈ estTail M t rtt cg urg, e.isReaction = true := by
  intro e he
  unfold estTail at he
  cases rtt <;> cases urg <;>
    simp only [List.nil_append, List.cons_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he
  · subst he; rfl
  · rcases he with rfl | rfl <;> rfl
  · rcases he with rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl <;> rfl

theorem takeWhile_eq_self_of_forall {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true) :
    xs.takeWhile p = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.takeWhile, h a List.mem_cons_self]
    congr 1
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem reactionEnd_estBurst_at_rx {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    reactionEnd (tr ++ estBurst M x m rtt cg urg) tr.length =
      (tr ++ estBurst M x m rtt cg urg).length := by
  unfold reactionEnd
  rw [estBurst_eq_cons]
  have hdrop : (tr ++ Entry.received x m :: estTail M x.t rtt cg urg).drop (tr.length + 1) =
      estTail M x.t rtt cg urg := by
    have h1 : tr ++ Entry.received x m :: estTail M x.t rtt cg urg =
        (tr ++ [.received x m]) ++ estTail M x.t rtt cg urg := by simp
    rw [h1, List.drop_append_of_le_length (by simp)]
    simp
  dsimp only
  rw [hdrop, takeWhile_eq_self_of_forall Entry.isReaction _ (estTail_all_reaction x.t rtt cg urg)]
  simp only [List.length_append, List.length_cons]
  omega

theorem estBurst_forall_mem {M : Type} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {urg : Option Nat} {P : Entry M → Prop}
    (h1 : P (.received x m))
    (h2 : ∀ r, rtt = some r → P (.rtt x.t r))
    (h3 : P (.congestion x.t cg))
    (h4 : ∀ n, urg = some n → P (.report x.t (.urgent n))) :
    ∀ e ∈ estBurst M x m rtt cg urg, P e := by
  intro e he
  unfold estBurst at he
  cases rtt with
  | none =>
    cases urg with
    | none =>
      simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact h1
      · exact h3
    | some n =>
      simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact h1
      · exact h3
      · exact h4 n rfl
  | some r =>
    cases urg with
    | none =>
      simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact h1
      · exact h2 r rfl
      · exact h3
    | some n =>
      simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2 r rfl
      · exact h3
      · exact h4 n rfl

theorem estBurst_mem_time {M : Type} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {urg : Option Nat} {e : Entry M}
    (he : e ∈ estBurst M x m rtt cg urg) : e.time = x.t :=
  estBurst_forall_mem (P := fun z => z.time = x.t) rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) e he

theorem estBurst_not_mem_misc {M : Type} (x : Rx) (m : RecvMore) (rtt : Option Nat)
    (cg : CongestionVars) (urg : Option Nat) :
    (∀ s n, Entry.sent s n ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti c, Entry.user ti c ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti c er, Entry.refused ti c er ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti ie, Entry.icmp ti ie ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti, Entry.timerExpired ti ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti y, Entry.lossDetected ti y ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti, Entry.rttCleared ti ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti, Entry.wire (.cwndReduced ti) ∉ estBurst M x m rtt cg urg) ∧
    (∀ ti cl, Entry.wire (.closed ti cl) ∉ estBurst M x m rtt cg urg) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    cases rtt <;> cases urg <;> simp [estBurst]

theorem estBurst_proj {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    proj (tr ++ estBurst M x m rtt cg urg) = proj tr ++ [.received x] := by
  cases rtt <;> cases urg <;>
    simp [estBurst, proj, List.filterMap_append, Entry.event?, List.filterMap]

/-! ## Absence of `.lossDetected` implies `lossEpisode.1 = none` -/

theorem lossEpisode_none_of_no_lossDetected {M : Type} {a : Agreed} {tr : List (Entry M)}
    (hno : ∀ e ∈ tr, ∀ ti y, e ≠ Entry.lossDetected ti y) :
    ∀ k, (lossEpisode a (tr.take k)).1 = none := by
  intro k
  suffices h : ∀ xs : List (Entry M), (∀ e ∈ xs, ∀ ti y, e ≠ Entry.lossDetected ti y) →
      (lossEpisode a xs).1 = none from
    h (tr.take k) (fun e he => hno e (List.mem_of_mem_take he))
  intro xs hxs
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton init e ih =>
    have hinit : (lossEpisode a init).1 = none :=
      ih (fun z hz => hxs z (List.mem_append_left _ hz))
    unfold lossEpisode
    rw [prefixes_snoc, List.foldl_append]
    change (List.foldl _ (lossEpisode a init) [(init, e)]).1 = none
    simp only [List.foldl_cons, List.foldl_nil]
    cases e with
    | lossDetected ti y => exact absurd rfl (hxs _ (List.mem_append_right _ List.mem_cons_self) ti y)
    | sent s n =>
      dsimp only; rw [hinit]
      cases (lossEpisode a init).2 with
      | none => exact hinit
      | some w =>
        dsimp only
        split
        · split <;> first | rfl | exact hinit
        · exact hinit
    | received r mr =>
      dsimp only; rw [hinit]
      cases (lossEpisode a init).2 with
      | none => exact hinit
      | some w => dsimp only; split <;> first | rfl | exact hinit
    | timerExpired ti => dsimp only
    | _ => exact hinit

private theorem congestionNow_ne_none_of_mem {M : Type} {tr : List (Entry M)} {t : Nat} {c : CongestionVars}
    (h : Entry.congestion t c ∈ tr) : congestionNow tr ≠ none := by
  intro h0
  unfold congestionNow at h0
  rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h0
  exact absurd (h0 (.congestion t c) (List.mem_reverse.mpr h)) (by simp)

/-! ## Core `SYN-SENT` / `SYN-RECEIVED` → `ESTABLISHED` trace preservation theorem -/

theorem endpointTraceUntimed_and_noPending_est_rx
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hnest : established a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hest' : established a (proj tr ++ [.received x]) = true)
    (hphase_ns : phase a (proj tr) ≠ .start)
    (hnab : tr.any Entry.abortCall = false)
    (hno_loss : ∀ e ∈ tr, ∀ ti y, e ≠ Entry.lossDetected ti y)
    (hact : x.d.action = .process)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x]))
    (hcg_iw : cg.cwnd ≤ initialWindow cg.smss)
    (hcg_sl : synLost (proj tr ++ [.received x]) = true → cg.cwnd ≤ cg.smss)
    (hcg_smss : cg.smss ≤ sendMssNow net.version a (proj tr ++ [.received x]))
    (hrtt_some : ∀ r, rtt = some r →
      acksNew a (proj tr) x = true ∧
      ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧ streamSend a (proj (tr.take i)) s.seg = true ∧
          (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
            lt32 y (sndState a (proj tr ++ [.received x])).una = true) ∧
          r = x.t - s.t ∧ sentOnce a tr i s) ∨
       (tsOkNow a (proj tr) = true ∧
        ∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
          r = x.t - s.t ∧ ∃ q ∈ x.seg.tsValues, ∃ v ∈ s.seg.tsValues, q.2 = v.1)))
    (hrtt_none : rtt = none →
      ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
        streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
        ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
          lt32 y (sndState a (proj tr ++ [.received x])).una = true))
    (hurg_some : ∀ n, urg = some n →
      (peerFinSeq a (proj tr)).isNone = true ∧
      let consumed := (receivedStream tr).length
      ∃ uOff, rxUrgentOffset a (proj tr) x = some uOff ∧ consumed < uOff ∧
        (match rcvUpOffset a (proj tr) with
         | none => true
         | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
        n = uOff - consumed)
    (hurg_none : urg = none →
      (peerFinSeq a (proj tr)).isNone = true →
      let consumed := (receivedStream tr).length
      ∀ uOff, rxUrgentOffset a (proj tr) x = some uOff → consumed < uOff →
      (match rcvUpOffset a (proj tr) with
       | none => true
       | some v => decide (v ≤ consumed) || decide (v < uOff)) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ estBurst M x m rtt cg urg) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ estBurst M x m rtt cg urg) reopened := by
  let suf := estBurst M x m rtt cg urg
  let tr' := tr ++ suf
  have hsuf_eq : suf = .received x m :: estTail M x.t rtt cg urg := estBurst_eq_cons M x m rtt cg urg
  have hnr0 : (Entry.received x m : Entry M).isReaction = false := rfl
  have hmisc := estBurst_not_mem_misc (M := M) x m rtt cg urg
  have hproj' : proj tr' = proj tr ++ [.received x] := estBurst_proj tr x m rtt cg urg
  have hre_eq : ∀ j, j < tr.length → reactionEnd tr' j = reactionEnd tr j := fun j hj => by
    dsimp only [tr']; rw [hsuf_eq]
    exact reactionEnd_append_nonReaction tr (.received x m) _ hnr0 hj
  have hre_rx : reactionEnd tr' tr.length = tr'.length := reactionEnd_estBurst_at_rx tr x m rtt cg urg
  have hrto_re_eq : ∀ j, j < tr.length → rtoAtReaction cfg.rto a tr' j = rtoAtReaction cfg.rto a tr j := fun j hj => by
    dsimp only [tr']; rw [hsuf_eq]
    exact rtoAtReaction_append_nonReaction cfg.rto a tr (.received x m) _ hnr0 hj
  have htk_tr : tr'.take tr.length = tr := by
    rw [take_append_le tr suf (Nat.le_refl _), List.take_length]
  have htk_tr1 : tr'.take (tr.length + 1) = tr ++ [.received x m] := by
    dsimp only [tr']; rw [hsuf_eq]
    rw [List.take_append, List.take_of_length_le (by omega)]
    simp
  have hno_ep := lossEpisode_none_of_no_lossDetected (a := a) hno_loss
  have hrepairs_f : repairs a tr x = false := by
    unfold repairs
    have h0 := hno_ep tr.length
    rw [List.take_length] at h0
    rw [h0]
  have hrx_idx : ∀ i x0 m0, tr'[i]? = some (.received x0 m0) →
      i < tr.length ∨ (i = tr.length ∧ x0 = x ∧ m0 = m) := by
    intro i x0 m0 hi
    by_cases hilt : i < tr.length
    · exact Or.inl hilt
    · right
      rw [List.getElem?_append_right (by omega)] at hi
      have h0 : i - tr.length = 0 := by
        cases hr : i - tr.length with
        | zero => rfl
        | succ d =>
          rw [hr, hsuf_eq, List.getElem?_cons_succ] at hi
          have hmem := List.mem_of_getElem? hi
          have hre := estTail_all_reaction x.t rtt cg urg _ hmem
          cases hre
      have heq_i : i = tr.length := by omega
      subst heq_i
      rw [h0, hsuf_eq] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hi
      exact ⟨rfl, hi.1.symm, hi.2.symm⟩
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  have hno_cong := congestionNow_none_of_not_established hCongRec hnest
  have hcg_idx : ∀ k tk cv, tr'[k]? = some (.congestion tk cv) →
      k = tr.length + (match rtt with | none => 1 | some _ => 2) ∧ tk = x.t ∧ cv = cg := by
    intro k tk cv hk
    by_cases hklt : k < tr.length
    · exfalso
      rw [getElem?_append_lt hklt] at hk
      have h0 := hno_cong (k + 1)
      have hmem : Entry.congestion tk cv ∈ tr.take (k + 1) := by
        have hget : (tr.take (k + 1))[k]? = some (.congestion tk cv) := by
          rw [List.getElem?_take_of_lt (by omega)]; exact hk
        exact List.mem_of_getElem? hget
      exact congestionNow_ne_none_of_mem hmem h0
    · rw [List.getElem?_append_right (by omega)] at hk
      cases rtt with
      | none =>
        cases urg with
        | none =>
          have hlen := (List.getElem?_eq_some_iff.mp hk).1
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
          by_cases h0 : k - tr.length = 0
          · rw [h0] at hk; simp [suf, estBurst] at hk
          · have h1 : k - tr.length = 1 := by omega
            rw [h1] at hk; simp [suf, estBurst] at hk
            dsimp only
            exact ⟨by omega, hk.1.symm, hk.2.symm⟩
        | some n =>
          have hlen := (List.getElem?_eq_some_iff.mp hk).1
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
          by_cases h0 : k - tr.length = 0
          · rw [h0] at hk; simp [suf, estBurst] at hk
          · by_cases h1 : k - tr.length = 1
            · rw [h1] at hk; simp [suf, estBurst] at hk
              dsimp only
              exact ⟨by omega, hk.1.symm, hk.2.symm⟩
            · have h2 : k - tr.length = 2 := by omega
              rw [h2] at hk; simp [suf, estBurst] at hk
      | some r =>
        cases urg with
        | none =>
          have hlen := (List.getElem?_eq_some_iff.mp hk).1
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
          by_cases h0 : k - tr.length = 0
          · rw [h0] at hk; simp [suf, estBurst] at hk
          · by_cases h1 : k - tr.length = 1
            · rw [h1] at hk; simp [suf, estBurst] at hk
            · have h2 : k - tr.length = 2 := by omega
              rw [h2] at hk; simp [suf, estBurst] at hk
              dsimp only
              exact ⟨by omega, hk.1.symm, hk.2.symm⟩
        | some n =>
          have hlen := (List.getElem?_eq_some_iff.mp hk).1
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
          by_cases h0 : k - tr.length = 0
          · rw [h0] at hk; simp [suf, estBurst] at hk
          · by_cases h1 : k - tr.length = 1
            · rw [h1] at hk; simp [suf, estBurst] at hk
            · by_cases h2 : k - tr.length = 2
              · rw [h2] at hk; simp [suf, estBurst] at hk
                dsimp only
                exact ⟨by omega, hk.1.symm, hk.2.symm⟩
              · have h3 : k - tr.length = 3 := by omega
                rw [h3] at hk; simp [suf, estBurst] at hk
  have hcong_before_cg : ∀ k, k ≤ tr.length + (match rtt with | none => 1 | some _ => 2) →
      congestionNow (tr'.take k) = none := by
    intro k hk
    by_cases hle : k ≤ tr.length
    · rw [take_append_le tr suf hle]; exact hno_cong k
    · have htk_eq : tr'.take k = tr ++ suf.take (k - tr.length) := by
        dsimp only [tr']; rw [List.take_append, List.take_of_length_le (by omega)]
      rw [htk_eq]
      have hc0 : congestionNow tr = none := by have := hno_cong tr.length; rwa [List.take_length] at this
      have htake_no_cg : ∀ e ∈ suf.take (k - tr.length), ∀ t0 c0, e ≠ Entry.congestion t0 c0 := by
        intro e he t0 c0 heq; subst heq
        cases rtt with
        | none =>
          dsimp only at hk
          have h1 : k - tr.length = 1 := by omega
          rw [h1] at he; cases urg <;> simp [suf, estBurst] at he
        | some r =>
          dsimp only at hk
          have h12 : k - tr.length = 1 ∨ k - tr.length = 2 := by omega
          rcases h12 with h1 | h2
          · rw [h1] at he; cases urg <;> simp [suf, estBurst] at he
          · rw [h2] at he; cases urg <;> simp [suf, estBurst] at he
      unfold congestionNow at hc0 ⊢
      rw [List.reverse_append, List.filterMap_append]
      rw [List.filterMap_eq_nil_iff.mpr (fun e he => by
        have hm := List.mem_reverse.mp he
        cases e with
        | congestion t0 c0 => exact absurd rfl (htake_no_cg _ hm t0 c0)
        | _ => rfl)]
      simpa using hc0
  have htriv_suf : ∀ {P : List (Entry M) × Entry M → Prop},
      (∀ pe ∈ prefixes tr, P pe) →
      (∀ pre, P (pre, .received x m)) →
      (∀ pre r, rtt = some r → P (pre, .rtt x.t r)) →
      (∀ pre, P (pre, .congestion x.t cg)) →
      (∀ pre n, urg = some n → P (pre, .report x.t (.urgent n))) →
      ∀ pe ∈ prefixes (tr ++ suf), P pe := fun {P} hxs h1 h2 h3 h4 =>
    forall_prefixes_append hxs (fun pe hpe => by
      have hmem : pe.2 ∈ suf := by
        have : ∀ (pre xs : List (Entry M)) q, q ∈ prefixesAux pre xs → q.2 ∈ xs := by
          intro pre xs
          induction xs generalizing pre with
          | nil => intro q hq; cases hq
          | cons a rest ih =>
            intro q hq
            simp only [prefixesAux, List.mem_cons] at hq
            rcases hq with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih _ _ h)
        exact this [] suf pe hpe
      exact estBurst_forall_mem (P := fun e => P (tr ++ pe.1, e))
        (h1 _) (fun r hr => h2 _ r hr) (h3 _) (fun n hn => h4 _ n hn) pe.2 hmem)
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, by rw [hproj']; exact hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro e he
      rw [List.mem_append] at he
      rcases he with h | h
      · exact hShape e h
      · exact estBurst_forall_mem (P := fun z => match z with
          | .wire (.sent _) => False | .wire (.received _) => False | _ => True)
          trivial (fun _ _ => trivial) trivial (fun _ _ => trivial) e h
    -- EntryTimesOk
    · intro i j hij e1 e2 he1 he2
      by_cases hjlt : j < tr.length
      · rw [getElem?_append_lt (by omega)] at he1
        rw [getElem?_append_lt hjlt] at he2
        exact hTimes i j hij e1 e2 he1 he2
      · rw [List.getElem?_append_right (by omega)] at he2
        rw [estBurst_mem_time (List.mem_of_getElem? he2)]
        by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at he1
          exact ht e1 (List.mem_of_getElem? he1)
        · rw [List.getElem?_append_right (by omega)] at he1
          rw [estBurst_mem_time (List.mem_of_getElem? he1)]
    -- RttClearOk
    · exact htriv_suf hRttClear (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- RetransmitTimingOk
    · exact htriv_suf hRetxTim (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro s ms hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hne hsack
      rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hlt
      rw [take_append_le tr suf (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_append_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne s ms hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      by_cases hklt : k < tr.length
      · rw [getElem?_append_lt hklt] at hk
        obtain ⟨j, x0, m0, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
        refine ⟨j, x0, m0, hjk, by rwa [take_append_le tr suf (by omega)],
          by rwa [take_append_le tr suf (by omega)],
          by rwa [take_append_le tr suf (by omega)], ?_⟩
        rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, i, s, n, hij, hi, hr, htsm⟩
        · left
          exact ⟨i, s, n, hij, by rwa [getElem?_append_lt (by omega)],
            by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)], hr,
            by rwa [take_append_le tr suf (by omega)]⟩
        · right
          exact ⟨by rwa [take_append_le tr suf (by omega)],
            i, s, n, hij, by rwa [getElem?_append_lt (by omega)], hr, htsm⟩
      · rw [List.getElem?_append_right (by omega)] at hk
        cases hrtt_eq : rtt with
        | none =>
          have hm := List.mem_of_getElem? hk
          cases urg <;> simp [suf, estBurst, hrtt_eq] at hm
        | some r0 =>
          have hidx : k = tr.length + 1 := by
            cases urg with
            | none =>
              have hlen := (List.getElem?_eq_some_iff.mp hk).1
              simp only [suf, estBurst, hrtt_eq, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
              by_cases h0 : k - tr.length = 0
              · rw [h0] at hk; simp [suf, estBurst, hrtt_eq] at hk
              · by_cases h1 : k - tr.length = 1
                · omega
                · have h2 : k - tr.length = 2 := by omega
                  rw [h2] at hk; simp [suf, estBurst, hrtt_eq] at hk
            | some n =>
              have hlen := (List.getElem?_eq_some_iff.mp hk).1
              simp only [suf, estBurst, hrtt_eq, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
              by_cases h0 : k - tr.length = 0
              · rw [h0] at hk; simp [suf, estBurst, hrtt_eq] at hk
              · by_cases h1 : k - tr.length = 1
                · omega
                · by_cases h2 : k - tr.length = 2
                  · rw [h2] at hk; simp [suf, estBurst, hrtt_eq] at hk
                  · have h3 : k - tr.length = 3 := by omega
                    rw [h3] at hk; simp [suf, estBurst, hrtt_eq] at hk
          subst hidx
          rw [show tr.length + 1 - tr.length = 1 by omega] at hk
          simp only [suf, estBurst, hrtt_eq, List.cons_append, List.nil_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Entry.rtt.injEq] at hk
          obtain ⟨-, rfl⟩ := hk
          obtain ⟨hacks, hdisj⟩ := hrtt_some r0 hrtt_eq
          have htk_tr_r : (tr ++ estBurst M x m (some r0) cg urg).take tr.length = tr := by
            rw [take_append_le tr _ (Nat.le_refl _), List.take_length]
          have htk_tr1_r : (tr ++ estBurst M x m (some r0) cg urg).take (tr.length + 1) = tr ++ [.received x m] := by
            rw [estBurst_eq_cons, List.take_append, List.take_of_length_le (by omega)]; simp
          refine ⟨tr.length, x, m, Nat.lt_succ_self _, ?_, ?_, ?_, ?_⟩
          · rw [htk_tr1_r]
            have hgl : (tr ++ [Entry.received x m]).getLast? = some (.received x m) := by simp
            have hlt := lastTrigger_of_getLast hgl rfl
            simpa using hlt
          · rw [htk_tr1_r]; simp
          · rw [htk_tr_r]; exact hacks
          · rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, i, s, n, hij, hi, hr, htsm⟩
            · left
              exact ⟨i, s, n, hij, by rwa [getElem?_append_lt hij],
                by rwa [take_append_le tr _ (by omega)], by rw [htk_tr_r]; exact hout, hr,
                by rw [htk_tr_r]; exact honce⟩
            · right
              exact ⟨by rw [htk_tr_r]; exact hts, i, s, n, hij, by rwa [getElem?_append_lt hij], hr, htsm⟩
    -- RttPerRttOk
    · intro i j s n x0 m0 hij _ hi hj hss honce hout hsampling
      rcases hrx_idx j x0 m0 hj with hjlt | ⟨hj_eq, hx_eq, hm_eq⟩
      · have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss
        rw [take_append_le tr suf (by omega)] at honce
        rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
        have hsamp := (rttSamplingPossible_append a tr suf i j hjlt).mp hsampling
        obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x0 m0 hij hi hj hss honce hout hsamp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, hik, by rwa [hre_eq j hjlt], tk, r, by rwa [getElem?_append_lt hklt]⟩
      · subst hj_eq; subst x0; subst m0
        cases hrtt_eq : rtt with
        | some r0 =>
          refine ⟨tr.length + 1, by omega, ?_, x.t, r0, ?_⟩
          · rw [reactionEnd_estBurst_at_rx]; cases urg <;> simp [estBurst]
          · cases urg <;> simp [estBurst, List.getElem?_append_right]
        | none =>
          exfalso
          rw [getElem?_append_lt hij] at hi
          rw [take_append_le tr _ (by omega)] at hss
          rw [htk_tr] at honce hout
          rw [htk_tr1, proj_snoc_rx] at hout
          exact hrtt_none hrtt_eq i s n hij hi hss honce hout
    -- R1Ok
    · intro i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hss1
      rw [take_append_le tr suf (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_append_lt (by omega)])
            (by rwa [take_append_le tr suf (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_append_lt (by omega)]⟩, fun hron => ?_⟩
      rw [take_append_le tr suf (by omega)] at hron
      obtain ⟨k2, t2, hsame, hreach2, hk2⟩ := hrep hron
      have hk2_lt : k2 < j := hsame.1
      refine ⟨k2, t2, ?_, by rwa [take_append_le tr suf (by omega)], by rwa [getElem?_append_lt (by omega)]⟩
      refine ⟨hsame.1, fun l hl1 hl2 => ?_, fun l r0 m0 hl1 hl2 hlget hack hact => ?_⟩
      · rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)]
        exact hsame.2.1 l hl1 hl2
      · rw [getElem?_append_lt (by omega)] at hlget
        rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)]
        exact hsame.2.2 l r0 m0 hl1 hl2 hlget hack hact
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
        rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], Or.inl (by rwa [getElem?_append_lt hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)],
            Or.inr ⟨by rwa [take_append_le tr suf (by omega)],
              by rwa [take_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt hklt]⟩⟩
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti c)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_append_le tr suf (by omega)],
          by rwa [getElem?_append_lt (by omega)], ?_⟩
        rw [take_append_le tr suf (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact htriv_suf hKeepAlive (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- CongestionRecordsOk
    · refine ⟨?_, fun i ti hi hest hcs heo j s ms hij hj hss hdata => ?_,
        fun i x0 m0 hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_⟩
      · apply forall_prefixes_append hCongRec.1
        intro pe hpe
        cases rtt with
        | none =>
          cases urg with
          | none =>
            simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append,
              prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
            rcases hpe with rfl | rfl
            · trivial
            · dsimp only
              have hc : congestionNow (tr ++ [Entry.received x m]) = none := by
                have h := hcong_before_cg (tr.length + 1) (Nat.le_refl _)
                rwa [htk_tr1] at h
              rw [hc]; unfold CongestionStepOk; rw [proj_snoc_rx]
              exact ⟨⟨hest', hcg_iw, hcg_sl⟩, hcg_smss⟩
          | some n =>
            simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append,
              prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
            rcases hpe with rfl | rfl | rfl
            · trivial
            · dsimp only
              have hc : congestionNow (tr ++ [Entry.received x m]) = none := by
                have h := hcong_before_cg (tr.length + 1) (Nat.le_refl _)
                rwa [htk_tr1] at h
              rw [hc]; unfold CongestionStepOk; rw [proj_snoc_rx]
              exact ⟨⟨hest', hcg_iw, hcg_sl⟩, hcg_smss⟩
            · trivial
        | some r =>
          cases urg with
          | none =>
            simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append,
              prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
            rcases hpe with rfl | rfl | rfl
            · trivial
            · trivial
            · dsimp only
              have htk2 : tr'.take (tr.length + 2) = tr ++ [Entry.received x m, .rtt x.t r] := by
                dsimp only [tr', suf, estBurst]
                rw [List.take_append, List.take_of_length_le (by omega)]
                simp
              have hc : congestionNow (tr ++ [Entry.received x m, .rtt x.t r]) = none := by
                have h := hcong_before_cg (tr.length + 2) (Nat.le_refl _)
                rwa [htk2] at h
              have hpr : proj (tr ++ [Entry.received x m, .rtt x.t r]) = proj tr ++ [.received x] := by
                simp [proj, List.filterMap_append, Entry.event?, List.filterMap]
              rw [hc]; unfold CongestionStepOk; rw [hpr]
              exact ⟨⟨hest', hcg_iw, hcg_sl⟩, hcg_smss⟩
          | some n =>
            simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append,
              prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
            rcases hpe with rfl | rfl | rfl | rfl
            · trivial
            · trivial
            · dsimp only
              have htk2 : tr'.take (tr.length + 2) = tr ++ [Entry.received x m, .rtt x.t r] := by
                dsimp only [tr', suf, estBurst]
                rw [List.take_append, List.take_of_length_le (by omega)]
                simp
              have hc : congestionNow (tr ++ [Entry.received x m, .rtt x.t r]) = none := by
                have h := hcong_before_cg (tr.length + 2) (Nat.le_refl _)
                rwa [htk2] at h
              have hpr : proj (tr ++ [Entry.received x m, .rtt x.t r]) = proj tr ++ [.received x] := by
                simp [proj, List.filterMap_append, Entry.event?, List.filterMap]
              rw [hc]; unfold CongestionStepOk; rw [hpr]
              exact ⟨⟨hest', hcg_iw, hcg_sl⟩, hcg_smss⟩
            · trivial
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hcs heo
        rw [take_append_le tr suf (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo j s ms hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)], hcwnd,
          fun hnr => by
            rw [take_append_le tr suf (by omega)] at hnr ⊢
            exact hss2 hnr⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hacks hrec hlep hpc
        rw [take_append_le tr suf (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2 i x0 m0 hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)], hle⟩
    -- CaPerRttOk
    · intro i j s n x0 m0 hij hi hj hss hout
      rcases hrx_idx j x0 m0 hj with hjlt | ⟨hj_eq, hx_eq, hm_eq⟩
      · have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss
        rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
        have hre_j := hre_eq j hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        dsimp only
        rw [hre_j, maxSmssInRange_append_lt tr suf hhi_lt, List.length_append]
        rw [range_filter_append_false (fun k hk1 _ => by simp; omega)]
        refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x0 m0 hij hi hj hss hout)
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]
      · subst hj_eq; subst x0; subst m0
        dsimp only
        have hsum0 : (((List.range tr'.length).filter (fun k => i < k ∧ k ≤ reactionEnd tr' tr.length - 1)).map
            fun k => match tr'[k]?, congestionNow (tr'.take k) with
              | some (.congestion _ c), some pc =>
                if cubicOn (tr'.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr'.take k) = true then
                  c.cwnd - pc.cwnd
                else 0
              | _, _ => 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro v hv
          rw [List.mem_map] at hv
          obtain ⟨k, -, rfl⟩ := hv
          cases hk : tr'[k]? with
          | none => rfl
          | some e =>
            cases e with
            | congestion tk cv =>
              obtain ⟨hk_eq, -, -⟩ := hcg_idx k tk cv hk
              rw [hcong_before_cg k (by omega)]
            | _ => rfl
        exact le_trans (le_of_eq hsum0) (Nat.zero_le _)
    -- CwndBoundOk
    · exact htriv_suf hCwndBnd (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- EceTimerOk
    · refine ⟨fun i x0 m0 hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x0 m0 hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hmay hred hcv
        rw [take_append_le tr suf (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x0 m0 hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)],
          by rwa [hrto_re_eq i hilt]⟩
      · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.1 tk)
        have hilt : i < tr.length := by omega
        rw [take_append_le tr suf (by omega), hno_cong i] at hcv
        cases hcv
    -- EcnResponseOk
    · intro i x0 m0 pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hest hmay hcv hred
      rw [take_append_le tr suf (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x0 m0 pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j s ms hij hj hnsyn hnd hnp => ?_,
        fun i x0 m0 pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hcv hrec hect
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hect
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hmay hect hcv hred
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x0 m0 pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_append_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x0, m0, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_append_lt (by omega)],
            by rwa [take_append_le tr suf (by omega)], hlt, by rwa [take_append_le tr suf (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_append_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_append_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x0, m0, by rwa [getElem?_append_lt (by omega)], h1, h2,
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x0 m0 hi hact0 => ?_, fun ti cl hi hfin => ?_⟩
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [getElem?_append_lt hilt] at hi
          have hi1 : i + 1 < tr.length := hNoReset i x0 m0 hi hact0
          obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x0 m0 hi hact0
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]; exact hk⟩
        · rw [hact] at hact0; cases hact0
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti cl)
        rw [getElem?_append_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
    -- UrgentReportOk
    · intro i x0 m0 hi _ hact0
      dsimp only
      intro hest hfin uOff huo hcu hup
      rcases hrx_idx i x0 m0 hi with hilt | ⟨hi_eq, hx_eq, hm_eq⟩
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hest hfin huo hcu hup ⊢
        obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x0 m0 hi hact0 hest hfin uOff huo hcu hup
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, n, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hn⟩
      · subst hi_eq; subst x0; subst m0
        rw [htk_tr] at hest hfin huo hcu hup ⊢
        cases hurg_eq : urg with
        | none =>
          have hf := hurg_none hurg_eq hfin uOff huo hcu
          have hbot := hf.symm.trans hup
          cases hbot
        | some n0 =>
          obtain ⟨-, uOff', huo', -, -, hn0⟩ := hurg_some n0 hurg_eq
          rw [huo] at huo'; obtain rfl := Option.some.inj huo'
          cases rtt with
          | none =>
            refine ⟨tr.length + 2, x.t, n0, by omega, ?_, ?_, hn0⟩
            · rw [reactionEnd_estBurst_at_rx]; simp [estBurst]
            · simp [estBurst, List.getElem?_append_right]
          | some r0 =>
            refine ⟨tr.length + 3, x.t, n0, by omega, ?_, ?_, hn0⟩
            · rw [reactionEnd_estBurst_at_rx]; simp [estBurst]
            · simp [estBurst, List.getElem?_append_right]
    -- SendUrgentOk
    · exact htriv_suf hSendUrg (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- WindowUpdateBackedOk
    · intro i s ms hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 s ms)
      have hjlt : j < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hba hwu hall ⊢
      rw [take_append_le tr suf (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_append_lt (by omega)])
      exact hWinUpd i s ms hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact htriv_suf hUserState (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j s ms hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 ti ci)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j s ms hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun s ms hsm => ?_, fun x0 m0 hxm => ?_⟩
          · rw [List.mem_append] at hsm
            rcases hsm with h | h
            · exact hs s ms h
            · exact absurd h (hmisc.1 s ms)
          · rw [List.mem_append] at hxm
            rcases hxm with h | h
            · exact hr x0 m0 h
            · exact estBurst_forall_mem (P := fun e => ∀ x1 m1, e = .received x1 m1 → m1.localAddress = l)
                (fun x1 m1 heq => by obtain ⟨-, rfl⟩ := Entry.received.inj heq; exact hloc.trans hla)
                (fun _ _ _ _ heq => by cases heq)
                (fun _ _ heq => by cases heq)
                (fun _ _ _ _ heq => by cases heq) _ h x0 m0 rfl
        · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
          rw [getElem?_append_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_append_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j s ms hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_append_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_append_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j s ms hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_append_lt (by omega)]⟩
    -- PushOk
    · intro hnf
      exact htriv_suf (hPush hnf) (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- IcmpOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ie' hi _ => ?_⟩
      · have hilt : i < tr.length := lt_of_getElem?_append_not_mem hi (by
          cases rtt <;> cases urg <;> simp [suf, estBurst])
        rw [getElem?_append_lt hilt] at hi; exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.1 ti ie')
        rw [getElem?_append_lt hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_append_le tr suf (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie' hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie' hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_append_lt hi1]⟩
        · refine ⟨fun s ms hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.1 s ms)
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_append_lt hklt] at hk
            rw [take_append_le tr suf (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').1 s ms hk hrst
          · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.2.2.2.2 tk .abort)
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_append_lt hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').2 tk hk
    -- IpFieldsOk
    · exact htriv_suf hIpFields (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, fun i j s n x0 m0 ep hij hi hj hss hep hout => ?_,
        fun i x0 m0 hi hrep _ => ?_, fun i x0 m0 hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x0 m0 hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        exact absurd rfl (hno_loss _ (List.mem_of_getElem? hi) ti y)
      · have hilt : i < tr.length := by
          rcases hrx_idx j x0 m0 hj with hjlt | ⟨rfl, rfl, rfl⟩ <;> omega
        rw [take_append_le tr suf (by omega), hno_ep i] at hep; cases hep
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [take_append_le tr suf (by omega)] at hrep
          unfold repairs at hrep; rw [hno_ep i] at hrep; cases hrep
        · rw [htk_tr, hrepairs_f] at hrep; cases hrep
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [take_append_le tr suf (by omega)] at hrep
          unfold repairs at hrep; rw [hno_ep i] at hrep; cases hrep
        · rw [htk_tr, hrepairs_f] at hrep; cases hrep
      · rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [take_append_le tr suf (by omega)] at hrep
          unfold repairs at hrep; rw [hno_ep i] at hrep; cases hrep
        · rw [htk_tr, hrepairs_f] at hrep; cases hrep
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        exact absurd rfl (hno_loss _ (List.mem_of_getElem? hi) ti y)
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 s n)
        rw [take_append_le tr suf (by omega), hno_ep i] at hep; cases hep
    -- LocalAddressOk
    · intro i j s ms hij hj
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s ms)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j s ms hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_append_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_append_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x0 m0 hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hRetRoute x0 m0 h
      · exact estBurst_forall_mem (P := fun e => ∀ x1 m1, e = .received x1 m1 → x1.arrival.returnRoute.isSome →
            m1.ipOptions.any ipOptionUnderstood)
          (fun x1 m1 heq hrr1 => by obtain ⟨rfl, -⟩ := Entry.received.inj heq; simp [hrr] at hrr1)
          (fun _ _ _ _ heq => by cases heq)
          (fun _ _ heq => by cases heq)
          (fun _ _ _ _ heq => by cases heq) _ h x0 m0 rfl
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact htriv_suf hSendData (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    · exact htriv_suf hSendAfter (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    · exact htriv_suf hFinAfter (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    · apply forall_prefixes_append hAbortCall
      intro pe hpe hab
      have hne_rec : pe.2 = .received x m → False := fun h => by
        have hp0 : pe.1 = [] := by
          cases rtt <;> cases urg <;>
            simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append,
              prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
          · rcases hpe with rfl | rfl; rfl; cases h
          · rcases hpe with rfl | rfl | rfl; rfl; cases h; cases h
          · rcases hpe with rfl | rfl | rfl; rfl; cases h; cases h
          · rcases hpe with rfl | rfl | rfl | rfl; rfl; cases h; cases h; cases h
        rw [hp0, List.append_nil, hnab] at hab; cases hab
      have hmem : pe.2 ∈ suf := by
        have : ∀ (pre xs : List (Entry M)) q, q ∈ prefixesAux pre xs → q.2 ∈ xs := by
          intro pre xs
          induction xs generalizing pre with
          | nil => intro q hq; cases hq
          | cons a rest ih =>
            intro q hq
            simp only [prefixesAux, List.mem_cons] at hq
            rcases hq with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih _ _ h)
        exact this [] suf pe hpe
      exact estBurst_forall_mem (P := fun e => (e = .received x m → False) →
          match e with | .sent x _ => x.seg.header.flags.rst = true | .received _ _ => False | .wire (.closed _ c) => c = .abort | _ => True)
        (fun h => h rfl) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial) pe.2 hmem hne_rec
    · exact htriv_suf hRecvData (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- AbortCloseOk
    · intro i ti hi
      exfalso
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti .abort)
      rw [getElem?_append_lt hilt] at hi
      have hne_tr : ended (proj tr) = false :=
        (hvalid'.2.2.2.2.2.2.2.2.2.2 (proj tr, .received x)
          (by rw [withPrefix_snoc, List.mem_append, List.mem_singleton]; exact Or.inr rfl)).2.1
      have hmem_cl : Event.closed ti .abort ∈ proj tr :=
        List.mem_filterMap.mpr ⟨.wire (.closed ti .abort), List.mem_of_getElem? hi, rfl⟩
      have hend_of_closed : ∀ (p : List Event), Event.closed ti .abort ∈ p → ended p = true := by
        intro p hm
        induction p using List.reverseRecOn with
        | nil => cases hm
        | append_singleton init e ih =>
          unfold ended; rw [withPrefix_snoc, List.any_append]
          rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with h | rfl
          · have := ih h; unfold ended at this; simp [this]
          · simp
      rw [hend_of_closed (proj tr) hmem_cl] at hne_tr; cases hne_tr
    -- RefusedOk
    · exact htriv_suf hRefused (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti .userClose)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 ti .close)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
    -- LossDetectedOk
    · exact htriv_suf hLossDet (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    -- SynRequiresOpenOk
    · apply forall_prefixes_append hSynReq
      intro pe hpe
      have hne_rec : pe.2 = .received x m → pe.1 = [] := fun h => by
        cases rtt <;> cases urg <;>
          simp only [suf, estBurst, List.append_nil, List.cons_append, List.nil_append,
            prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        · rcases hpe with rfl | rfl; rfl; cases h
        · rcases hpe with rfl | rfl | rfl; rfl; cases h; cases h
        · rcases hpe with rfl | rfl | rfl; rfl; cases h; cases h
        · rcases hpe with rfl | rfl | rfl | rfl; rfl; cases h; cases h; cases h
      have hmem : pe.2 ∈ suf := by
        have : ∀ (pre xs : List (Entry M)) q, q ∈ prefixesAux pre xs → q.2 ∈ xs := by
          intro pre xs
          induction xs generalizing pre with
          | nil => intro q hq; cases hq
          | cons a rest ih =>
            intro q hq
            simp only [prefixesAux, List.mem_cons] at hq
            rcases hq with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih _ _ h)
        exact this [] suf pe hpe
      exact estBurst_forall_mem (P := fun e => (e = .received x m → pe.1 = []) →
          match e with
          | .received x1 _ => phase a (proj (tr ++ pe.1)) = .start → x1.d.action = .process →
              listening (tr ++ pe.1) = true ∨ reopened = true ∧ tr ++ pe.1 = []
          | _ => True)
        (fun h0 hph _ => by rw [h0 rfl, List.append_nil] at hph; exact absurd hph hphase_ns)
        (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial) pe.2 hmem hne_rec
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt],
            fun j hij hjk s ms => by rw [getElem?_append_lt (by omega)]; exact hns j hij hjk s ms⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti .timeout)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)]⟩
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, x0, m0, hir, hj, hact0⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x0, m0, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], hact0⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact,
            by rwa [take_append_le tr suf (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x0, m0, hji, hire, hj, hact0, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, x0, m0, hji, by rwa [hre_eq j (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact0,
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)],
            uOff, by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie', hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie', by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], h1, h2, h3, h4,
            by rwa [take_append_le tr suf (by omega)]⟩
        | excessiveRetransmission =>
          rw [take_append_le tr suf (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
      · rw [List.getElem?_append_right (by omega)] at hi
        cases hurg_eq : urg with
        | none =>
          have hm := List.mem_of_getElem? hi
          cases rtt <;> simp [suf, estBurst, hurg_eq] at hm
        | some n0 =>
          have hidx : i = tr.length + (match rtt with | none => 2 | some _ => 3) := by
            cases rtt with
            | none =>
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              simp only [suf, estBurst, hurg_eq, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
              by_cases h0 : i - tr.length = 0
              · rw [h0] at hi; simp [suf, estBurst, hurg_eq] at hi
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, estBurst, hurg_eq] at hi
                · dsimp only; omega
            | some r0 =>
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              simp only [suf, estBurst, hurg_eq, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen
              by_cases h0 : i - tr.length = 0
              · rw [h0] at hi; simp [suf, estBurst, hurg_eq] at hi
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, estBurst, hurg_eq] at hi
                · by_cases h2 : i - tr.length = 2
                  · rw [h2] at hi; simp [suf, estBurst, hurg_eq] at hi
                  · dsimp only; omega
          subst hidx
          have hr_eq : r = .urgent n0 := by
            cases rtt with
            | none =>
              rw [show tr.length + 2 - tr.length = 2 by omega] at hi
              simp only [suf, estBurst, hurg_eq, List.append_nil, List.cons_append, List.nil_append,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Entry.report.injEq] at hi
              exact hi.2.symm
            | some r0 =>
              rw [show tr.length + 3 - tr.length = 3 by omega] at hi
              simp only [suf, estBurst, hurg_eq, List.append_nil, List.cons_append, List.nil_append,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Entry.report.injEq] at hi
              exact hi.2.symm
          subst hr_eq
          obtain ⟨hfin, uOff, huo, hcu, hup, hn0⟩ := hurg_some n0 hurg_eq
          have htk_tr_u : (tr ++ estBurst M x m rtt cg (some n0)).take tr.length = tr := by
            rw [take_append_le tr _ (Nat.le_refl _), List.take_length]
          refine ⟨tr.length, x, m, by cases rtt <;> dsimp only <;> omega, ?_, ?_, hact, ?_, ?_, uOff, ?_, ?_, ?_, ?_⟩
          · rw [reactionEnd_estBurst_at_rx]; cases rtt <;> simp [estBurst]
          · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, estBurst_eq_cons]; rfl
          · rw [htk_tr_u]; exact hest'
          · rw [htk_tr_u]; exact hfin
          · rw [htk_tr_u]; exact huo
          · rw [htk_tr_u]; exact hcu
          · rw [htk_tr_u]; exact hup
          · rw [htk_tr_u]; exact hn0
    · constructor
      · intro j sent extra hj hsyn hpass peer hs
        have noSent : Entry.sent sent extra ∉ suf := by
          intro member
          exact estBurst_forall_mem (P := fun e => e ≠ .sent sent extra)
            (by intro h; cases h) (by intro r hr h; cases h)
            (by intro h; cases h) (by intro n hn h; cases h) _ member rfl
        have hjlt := lt_of_getElem?_append_not_mem hj noSent
        rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (Nat.le_of_lt hjlt)] at hpass hs ⊢
        exact hTsOffer.1 j sent extra hj hsyn hpass peer hs
      · intro i rx more hi htw
        rcases hrx_idx i rx more hi with hilt | ⟨rfl, rfl, rfl⟩
        · rw [getElem?_append_lt hilt] at hi
          rw [take_append_le tr suf (Nat.le_of_lt hilt)] at htw ⊢
          exact hTsOffer.2 i rx more hi htw
        · rw [htk_tr, hntw] at htw
          cases htw
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. reset recv
    · intro i x0 m0 hi hact0
      rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
      · rw [getElem?_append_lt hilt] at hi
        have := hNoReset i x0 m0 hi hact0
        simp only [tr', List.length_append]; omega
      · rw [hact] at hact0; cases hact0
    -- 2. closed finished/timeWaitDone
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti cl)
      rw [getElem?_append_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append]; omega
    -- 3. urgent
    · intro i x0 m0 hi hact0
      dsimp only
      intro hest hfin uOff huo hcu hup
      rcases hrx_idx i x0 m0 hi with hilt | ⟨hi_eq, hx_eq, hm_eq⟩
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hest hfin huo hcu hup ⊢
        obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x0 m0 hi hact0 hest hfin uOff huo hcu hup
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, n, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hn⟩
      · subst hi_eq; subst x0; subst m0
        rw [htk_tr] at hest hfin huo hcu hup ⊢
        cases hurg_eq : urg with
        | none =>
          have hf := hurg_none hurg_eq hfin uOff huo hcu
          have hbot := hf.symm.trans hup
          cases hbot
        | some n0 =>
          obtain ⟨-, uOff', huo', -, -, hn0⟩ := hurg_some n0 hurg_eq
          rw [huo] at huo'; obtain rfl := Option.some.inj huo'
          cases rtt with
          | none =>
            refine ⟨tr.length + 2, x.t, n0, by omega, ?_, ?_, hn0⟩
            · rw [reactionEnd_estBurst_at_rx]; simp [estBurst]
            · simp [estBurst, List.getElem?_append_right]
          | some r0 =>
            refine ⟨tr.length + 3, x.t, n0, by omega, ?_, ?_, hn0⟩
            · rw [reactionEnd_estBurst_at_rx]; simp [estBurst]
            · simp [estBurst, List.getElem?_append_right]
    -- 4. icmp
    · intro i ti ie' hi hsoft hinf hron
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.1 ti ie')
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hinf hron
      have := hNoIcmp i ti ie' hi hsoft hinf hron
      simp only [tr', List.length_append]; omega
    -- 5. user close
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 ti .close)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    -- 6. R2 timerExpired
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append]; omega
    -- 7. lossDetected 1
    · intro i ti y hi _
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      exact absurd rfl (hno_loss _ (List.mem_of_getElem? hi) ti y)
    -- 8. repairs
    · intro i x0 m0 hi hrep
      rcases hrx_idx i x0 m0 hi with hilt | ⟨rfl, rfl, rfl⟩
      · rw [take_append_le tr suf (by omega)] at hrep
        unfold repairs at hrep; rw [hno_ep i] at hrep; cases hrep
      · rw [htk_tr, hrepairs_f] at hrep; cases hrep
    -- 9. lossDetected 2
    · intro i ti y hi _
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      exact absurd rfl (hno_loss _ (List.mem_of_getElem? hi) ti y)
    -- 10. RTT per RTT
    · intro i j s n x0 m0 hij hi hj hss honce hout hsampling
      rcases hrx_idx j x0 m0 hj with hjlt | ⟨hj_eq, hx_eq, hm_eq⟩
      · have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss
        rw [take_append_le tr suf (by omega)] at honce
        rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
        have hsamp := (rttSamplingPossible_append a tr suf i j hjlt).mp hsampling
        obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x0 m0 hij hi hj hss honce hout hsamp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, hik, by rwa [hre_eq j hjlt], tk, r, by rwa [getElem?_append_lt hklt]⟩
      · subst hj_eq; subst x0; subst m0
        cases hrtt_eq : rtt with
        | some r0 =>
          refine ⟨tr.length + 1, by omega, ?_, x.t, r0, ?_⟩
          · rw [reactionEnd_estBurst_at_rx]; cases urg <;> simp [estBurst]
          · cases urg <;> simp [estBurst, List.getElem?_append_right]
        | none =>
          exfalso
          rw [getElem?_append_lt hij] at hi
          rw [take_append_le tr _ (by omega)] at hss
          rw [htk_tr] at honce hout
          rw [htk_tr1, proj_snoc_rx] at hout
          exact hrtt_none hrtt_eq i s n hij hi hss honce hout
    -- 11. userTimeout timerExpired
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp only [tr', List.length_append]; omega
    -- 12. userTimeout closed
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2 ti .timeout)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
          by rwa [inResponse_append_le tr suf (by omega)],
          by rwa [inResponse_append_le tr suf (by omega)]⟩

/-! ## `RowMatchesInc` trace-update equations for `estBurst` -/

theorem congestionNow_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    congestionNow (tr ++ estBurst M x m rtt cg urg) = some cg := by
  unfold congestionNow
  cases rtt <;> cases urg <;> simp [estBurst, List.reverse_append, List.filterMap_append]

theorem dupAcks_estBurst {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    (hacks : acksNew a (proj tr) x = true) :
    dupAcks a (tr ++ estBurst M x m rtt cg urg) = 0 := by
  unfold dupAcks
  rw [prefixes_append, List.foldl_append]
  cases rtt <;> cases urg <;>
    simp [estBurst, prefixes, prefixesAux, hacks]

theorem inRecovery_estBurst {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    (hacks : acksNew a (proj tr) x = true) :
    inRecovery a (tr ++ estBurst M x m rtt cg urg) = false := by
  have hdupe : isDuplicateAck a (proj tr) x = false := by
    cases h : isDuplicateAck a (proj tr) x
    · rfl
    · rw [acksNew_false_of_duplicate h] at hacks
      contradiction
  have hrecord : fastRetransmitRecord a (tr ++ [.received x m]) = false := by
    rw [fastRetransmitRecord_snoc_received]
    simp [entersFastRecovery, hdupe]
  have hrecord_rtt (r : Nat) :
      fastRetransmitRecord a (tr ++ [.received x m, .rtt x.t r]) = false := by
    change fastRetransmitRecord a (tr ++ ([.received x m] ++ [.rtt x.t r])) = false
    rw [← List.append_assoc, fastRetransmitRecord_snoc_reaction a _ _ rfl]
    exact hrecord
  unfold inRecovery
  rw [prefixes_append, List.foldl_append]
  cases rtt with
  | none =>
    cases urg <;> simp [estBurst, prefixes, prefixesAux, hacks, hrecord]
  | some r =>
    cases urg <;> simp [estBurst, prefixes, prefixesAux, hacks, hrecord_rtt r]

theorem lastCall_estBurst {M α : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) (f : UserCall → Option α) :
    lastCall (tr ++ estBurst M x m rtt cg urg) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  cases rtt <;> cases urg <;> simp [estBurst]

theorem sendStream_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    sendStream (tr ++ estBurst M x m rtt cg urg) = sendStream tr := by
  unfold sendStream; rw [List.filterMap_append]
  cases rtt <;> cases urg <;> simp [estBurst]

theorem receivedStream_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    receivedStream (tr ++ estBurst M x m rtt cg urg) = receivedStream tr := by
  unfold receivedStream; rw [List.filterMap_append]
  cases rtt <;> cases urg <;> simp [estBurst]

theorem written_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    written (tr ++ estBurst M x m rtt cg urg) = written tr := by
  unfold written; rw [sendStream_estBurst]

theorem sentNew_estBurst {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    sentNew a (tr ++ estBurst M x m rtt cg urg) = sentNew a tr := by
  unfold sentNew; rw [prefixes_append, List.map_append, List.sum_append]
  cases rtt <;> cases urg <;> simp [estBurst, prefixes, prefixesAux]

theorem any_closeCall_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    (tr ++ estBurst M x m rtt cg urg).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]
  cases rtt <;> cases urg <;> simp [estBurst, Entry.closeCall]

theorem any_abortCall_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    (tr ++ estBurst M x m rtt cg urg).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]
  cases rtt <;> cases urg <;> simp [estBurst, Entry.abortCall]

theorem sentOnce_estBurst {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ estBurst M x m rtt cg urg) i s ↔ sentOnce a tr i s := by
  have hmisc := estBurst_not_mem_misc (M := M) x m rtt cg urg
  unfold sentOnce
  constructor
  · intro h j hj hne z n hzj hss y hocc hout
    exact h j (by rw [List.length_append]; omega) hne z n (by rwa [getElem?_append_lt hj])
      (by rwa [take_append_le tr _ (by omega)]) y hocc
      (fun l hl1 hl2 => by rw [take_append_le tr _ (by omega)]; exact hout l hl1 hl2)
  · intro h j _ hne z n hzj hss y hocc hout
    have hjlt := lt_of_getElem?_append_not_mem hzj (hmisc.1 z n)
    rw [getElem?_append_lt hjlt] at hzj
    rw [take_append_le tr _ (by omega)] at hss
    exact h j hjlt hne z n hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_append_le tr _ (by omega)] at this)

end TcpLayerTopHandshakeEstRxTrace
