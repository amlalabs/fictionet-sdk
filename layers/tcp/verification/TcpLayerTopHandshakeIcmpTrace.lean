import TcpLayerAckStay
import TcpLayerTopCloseUserRfc

/-! # Pure `TcpProtoSpec` endpoint-trace preservation for matched ICMP events

100% pure `TcpProtoSpec` (ZERO dependence on `RfcFormTcpCalls` or `TcpLayerTopInv`):

* `icmp_hard_implies_not_soft`, `icmp_hard_implies_not_quench`
* `endpointTraceUntimed_and_noPending_snoc_icmp_report`: appending
  `[.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)]` (when
  `ie.sourceQuench = false` and `ie.seqInFlight a (proj tr) = true`) preserves
  both `EndpointTraceUntimed` and `NoPendingEndpointObligations`.
* `endpointTraceUntimed_snoc_icmp_closed_abort`: appending
  `[.icmp t ie, .wire (.closed t .abort)]` (when `ie.hard = true`,
  `ie.seqInFlight a (proj tr) = true`, and `phase a (proj tr) = .synSent`)
  yields `EndpointTraceUntimed`, `NoPendingEndpointObligations`,
  `ended (proj _) = true`, `owedReplies = []`, `pendingAbort = false`,
  `RetransmittedOnExpiry`, and `ActiveOpenSentOk`.
* `RowMatchesInc` trace-invariance helpers for `tr ++ [.icmp t ie, .report t r]`.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpTrace

/-! ## Basic ICMP classification lemmas -/

theorem icmp_hard_implies_not_soft {M : Type} {ie : IcmpError M}
    (hh : ie.hard = true) : ie.soft = false := by
  unfold IcmpError.hard IcmpError.ipv6 at hh
  unfold IcmpError.soft IcmpError.ipv6
  cases hv : ie.control.ipv6 with
  | false =>
    simp only [hv, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hh ⊢
    rcases hh with ⟨ht, (hc | hc) | hc⟩ <;> simp [ht, hc]
  | true =>
    simp only [hv, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hh ⊢
    rcases hh with ⟨ht, hc | hc⟩ <;> simp [ht, hc]

theorem icmp_hard_implies_not_quench {M : Type} {ie : IcmpError M}
    (hh : ie.hard = true) : ie.sourceQuench = false := by
  unfold IcmpError.hard IcmpError.ipv6 at hh
  unfold IcmpError.sourceQuench IcmpError.ipv6
  cases hv : ie.control.ipv6 <;> simp [hv] at hh ⊢
  · omega

/-! ## Two-element snoc helpers (`xs ++ [e1, e2]`) -/

theorem getElem?_append2_lt {α : Type} {xs : List α} {e1 e2 : α} {i : Nat}
    (hi : i < xs.length) :
    (xs ++ [e1, e2])[i]? = xs[i]? :=
  List.getElem?_append_left hi

theorem getElem?_append2_eq1 {α : Type} (xs : List α) (e1 e2 : α) :
    (xs ++ [e1, e2])[xs.length]? = some e1 := by
  simp

theorem getElem?_append2_eq2 {α : Type} (xs : List α) (e1 e2 : α) :
    (xs ++ [e1, e2])[xs.length + 1]? = some e2 := by
  simp [List.getElem?_append_right]

theorem take_append2_le {α : Type} (xs : List α) (e1 e2 : α) {k : Nat}
    (hk : k ≤ xs.length) :
    (xs ++ [e1, e2]).take k = xs.take k :=
  List.take_append_of_le_length hk

theorem lt_of_getElem?_append2_ne {α : Type} {xs : List α} {e1 e2 x : α} {i : Nat}
    (hi : (xs ++ [e1, e2])[i]? = some x) (hne1 : x ≠ e1) (hne2 : x ≠ e2) :
    i < xs.length := by
  have hlen : i < (xs ++ [e1, e2]).length := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  by_cases hlt : i < xs.length
  · exact hlt
  · by_cases h1 : i = xs.length
    · subst h1; simp at hi; exact absurd hi.symm hne1
    · have h2 : i = xs.length + 1 := by omega
      subst h2; rw [getElem?_append2_eq2] at hi
      exact absurd (Option.some.inj hi).symm hne2

theorem prefixes_append2 {α : Type} (xs : List α) (e1 e2 : α) :
    prefixes (xs ++ [e1, e2]) = prefixes xs ++ [(xs, e1), (xs ++ [e1], e2)] := by
  have h1 : xs ++ [e1, e2] = (xs ++ [e1]) ++ [e2] := by simp
  rw [h1, prefixes_snoc, prefixes_snoc, List.append_assoc]
  rfl

private theorem forall_prefixes_append2 {α : Type} {P : List α × α → Prop} {xs : List α}
    {e1 e2 : α} (hxs : ∀ pe ∈ prefixes xs, P pe) (h1 : P (xs, e1)) (h2 : P (xs ++ [e1], e2)) :
    ∀ pe ∈ prefixes (xs ++ [e1, e2]), P pe := by
  intro pe hpe
  rw [prefixes_append2, List.mem_append, List.mem_cons, List.mem_singleton] at hpe
  rcases hpe with h | rfl | rfl
  · exact hxs pe h
  · exact h1
  · exact h2

theorem inResponse_append2_le {M : Type} (tr : List (Entry M)) (e1 e2 : Entry M) {i k : Nat}
    (hk : k ≤ tr.length) :
    inResponse (tr ++ [e1, e2]) i k = inResponse tr i k := by
  unfold inResponse
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor <;> intro h j hj
  · have hjk : j < k := List.mem_range.mp hj
    have := h j hj; rwa [getElem?_append2_lt (by omega)] at this
  · have hjk : j < k := List.mem_range.mp hj
    have := h j hj; rwa [getElem?_append2_lt (by omega)]

theorem takeWhile_append_cons_false {α : Type} (p : α → Bool) (xs ys : List α) (e1 : α)
    (hf : p e1 = false) :
    (xs ++ e1 :: ys).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => simp [List.takeWhile, hf]
  | cons x rest ih =>
    simp only [List.cons_append, List.takeWhile]
    cases p x <;> simp [ih]

theorem reactionEnd_append2_nonReaction {M : Type} (tr : List (Entry M)) (e1 e2 : Entry M)
    (hnr : e1.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [e1, e2]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  have hle : j + 1 ≤ tr.length := by omega
  rw [List.drop_append_of_le_length hle]
  rw [takeWhile_append_cons_false Entry.isReaction (tr.drop (j + 1)) [e2] e1 hnr]

theorem rtoAtReaction_append2_nonReaction {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e1 e2 : Entry M) (hnr : e1.isReaction = false)
    {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [e1, e2]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_append2_nonReaction tr e1 e2 hnr hi,
    take_append2_le tr e1 e2 (reactionEnd_le_length tr hi)]

private theorem range_filter_append2 {n : Nat} {p : Nat → Bool}
    (h1 : p n = false) (h2 : p (n + 1) = false) :
    (List.range (n + 2)).filter p = (List.range n).filter p := by
  rw [show n + 2 = (n + 1) + 1 from rfl, List.range_succ, List.filter_append]
  simp only [List.filter_cons, h2, List.filter_nil, List.append_nil]
  rw [List.range_succ, List.filter_append]
  simp [h1]

theorem maxSmssInRange_append2_lt {M : Type} (tr : List (Entry M)) (e1 e2 : Entry M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e1, e2]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [range_filter_append2 (by simp; omega) (by simp; omega)]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
  rw [getElem?_append2_lt hklt]

theorem proj_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat) (ie : IcmpError M)
    (r : Report) :
    proj (tr ++ [.icmp t ie, .report t r]) = proj tr := by
  unfold proj
  simp [List.filterMap_append, Entry.event?]

theorem proj_append2_icmp_closed {M : Type} (tr : List (Entry M)) (t : Nat) (ie : IcmpError M)
    (c : CloseCause) :
    proj (tr ++ [.icmp t ie, .wire (.closed t c)]) = proj tr ++ [.closed t c] := by
  unfold proj
  simp [List.filterMap_append, Entry.event?, List.filterMap]

/-! ## `ValidTraceUntimed` on `p ++ [.closed t .abort]` -/

theorem validTraceUntimed_snoc_closed_abort {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (t : Nat)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hclose_ok : abortMayRst a p = true → pendingAbort a p = true)
    (hnla : ¬ (lastAck a p = true ∧ ourFinAcked a p = true))
    (hntw : ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t)) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closed t .abort]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_closed]; exact hCap cap hc
  · exact timesOk_snoc p (.closed t .abort) hTimes ht
  · intro hag hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hag hany
    have hfn : bytesSent (p ++ [.closed t .abort]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_closed p t .abort t0
    rw [hfn]; exact h1
  · intro hne_syns
    rw [ourSyns_snoc_closed] at hne_syns
    exact hIsn hne_syns
  · refine ⟨fun n => ?_, fun pe hpe => ?_⟩
    · by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.closed t .abort]).take n = p ++ [Event.closed t .abort] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_closed, rxs_snoc_closed]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hAckCnt.2 pe h
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl
    · exact hEvs pe h
    · refine ⟨agreedOk_snoc_closed net.version (cfgOf secret).rcvShiftWanted p t .abort a hAg,
        hne, fun h => absurd h (by simp [hnrst]),
        fun _ => ⟨t, rfl⟩,
        fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
        fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
        hclose_ok⟩

/-! ## Shared core: `EndpointTraceUntimed` + `NoPendingEndpointObligations` on `[.icmp t ie, e2]` -/

theorem icmpPathMtuOk_append_icmp {M : Type} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} (old : IcmpPathMtuOk cfg a tr)
    (t : Nat) (ie : IcmpError M) (tail : List (Entry M))
    (notIcmp : ∀ (i t₀ : Nat) (error : IcmpError M), tail[i]? ≠ some (Entry.icmp t₀ error))
    (next : let p := proj tr
      match ie.pathMtuFeedback a p (pathLimit (cfg.pathVersion (if ie.ipv6 then .v6 else .v4)) p) with
      | some (.explicit limit) => tail[0]? = some (.wire (.pathMtuReduced t limit))
      | some (.legacy current alreadyBelowQuote) =>
        (∃ limit, 48 ≤ limit ∧ limit < current ∧ tail[0]? = some (.wire (.pathMtuReduced t limit))) ∨
        (alreadyBelowQuote = true ∧ ∀ t' limit, tail[0]? ≠ some (.wire (.pathMtuReduced t' limit)))
      | none => ∀ t' limit, tail[0]? ≠ some (.wire (.pathMtuReduced t' limit))) :
    IcmpPathMtuOk cfg a (tr ++ .icmp t ie :: tail) := by
  intro i ti error atEntry
  dsimp only
  by_cases before : i < tr.length
  · rw [List.getElem?_append_left before] at atEntry
    have history := old i ti error atEntry
    dsimp only at history
    rw [List.take_append_of_le_length (Nat.le_of_lt before)]
    by_cases beforeNext : i + 1 < tr.length
    · rw [List.getElem?_append_left beforeNext]
      exact history
    · have boundary : i + 1 = tr.length := by omega
      rw [boundary, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      have absent : tr[i + 1]? = none := List.getElem?_eq_none (by omega)
      rw [absent] at history
      cases feedback : error.pathMtuFeedback a (proj (tr.take i))
          (pathLimit (cfg.pathVersion (if error.ipv6 then .v6 else .v4)) (proj (tr.take i))) with
      | none => intro _ _ h; cases h
      | some detail =>
        rw [feedback] at history
        cases detail with
        | explicit limit => cases history
        | legacy current below =>
          rcases history with ⟨limit, _, _, impossible⟩ | ⟨already, _⟩
          · cases impossible
          · exact Or.inr ⟨already, fun _ _ h => by cases h⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_gt before)] at atEntry
    by_cases boundary : i = tr.length
    · subst i
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.icmp.injEq] at atEntry
      obtain ⟨rfl, rfl⟩ := atEntry
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
        List.getElem?_append_right (by omega), show tr.length + 1 - tr.length = 1 by omega]
      exact next
    · have positive : 0 < i - tr.length := by omega
      rw [show i - tr.length = (i - tr.length - 1) + 1 by omega, List.getElem?_cons_succ] at atEntry
      exact (notIcmp _ ti error atEntry).elim

private def icmpCloseCause : Option Bool → CloseCause
  | none => .abort
  | some passive => .hardIcmp passive

private theorem endpointTraceUntimed_and_noPending_append2_icmp
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (ie : IcmpError M) (closeRole : Option Bool) (e2 : Entry M)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (he2_kind : e2 = .report t (.icmp ie.ipv6 ie.type ie.code) ∨
      e2 = .wire (.closed t (icmpCloseCause closeRole)) ∨
      (∃ pc smss', congestionNow tr = some pc ∧ ie.sourceQuench = false ∧ ie.soft = false ∧
        e2 = .congestion t { pc with smss := smss' }) ∨
      (∃ limit, ie.soft = false ∧ e2 = .wire (.pathMtuReduced t limit)))
    (hvalid2 : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.icmp t ie, e2])))
    (htxs_eq : txs (proj (tr ++ [.icmp t ie, e2])) = txs (proj tr))
    (hrxs_eq : rxs (proj (tr ++ [.icmp t ie, e2])) = rxs (proj tr))
    (hrep_case : e2 = .report t (.icmp ie.ipv6 ie.type ie.code) →
      ie.sourceQuench = false ∧ ie.seqInFlight a (proj tr) = true)
    (habort_case : e2 = .wire (.closed t (icmpCloseCause closeRole)) →
      ie.hard = true ∧ ie.seqInFlight a (proj tr) = true)
    (hnoabort : ∀ passive, closeRole = some passive → tr.any Entry.abortCall = false)
    (hcong_smss : ∀ (pc : CongestionVars) (smss' : Nat), congestionNow tr = some pc →
      e2 = .congestion t { pc with smss := smss' } →
      smss' ≤ smssCap (cfgOf secret) net a (tr ++ [.icmp t ie]) ∧
      (smss' ≤ pc.smss ∨ pathConfirmedSinceRecord (tr ++ [.icmp t ie]) = true))
    (pmtu : IcmpPathMtuOk (cfgOf secret) a (tr ++ [.icmp t ie, e2])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.icmp t ie, e2]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.icmp t ie, e2]) reopened := by
  let e1 : Entry M := .icmp t ie
  let tr' : List (Entry M) := tr ++ [e1, e2]
  have hnr1 : e1.isReaction = false := rfl
  have he1_time : e1.time = t := rfl
  have he2_time : e2.time = t := by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hne_sent : ∀ x m, e1 ≠ .sent x m ∧ e2 ≠ .sent x m := fun x m =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_recv : ∀ x m, e1 ≠ .received x m ∧ e2 ≠ .received x m := fun x m =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_user : ∀ ti c, e1 ≠ .user ti c ∧ e2 ≠ .user ti c := fun ti c =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_timer : ∀ ti, e1 ≠ .timerExpired ti ∧ e2 ≠ .timerExpired ti := fun ti =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_loss : ∀ ti y, e1 ≠ .lossDetected ti y ∧ e2 ≠ .lossDetected ti y := fun ti y =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_rtt : ∀ ti r, e1 ≠ .rtt ti r ∧ e2 ≠ .rtt ti r := fun ti r =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_cwnd : ∀ ti, e1 ≠ .wire (.cwndReduced ti) ∧ e2 ≠ .wire (.cwndReduced ti) := fun ti =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h))⟩
  have hne_cl_fin : ∀ ti cl, (cl = .finished ∨ cl = .timeWaitDone) →
      e1 ≠ .wire (.closed ti cl) ∧ e2 ≠ .wire (.closed ti cl) := fun ti cl hcl =>
    ⟨(by dsimp only [e1]; intro h; cases h), (by
      rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · intro h; cases h
      · rcases hcl with rfl | rfl <;> cases closeRole <;> (intro h; cases h)
      · intro h; cases h
      · intro h; cases h)⟩
  have hne_cl_to : ∀ ti c, (c = .timeout ∨ c = .toListenTimeout) →
      e1 ≠ .wire (.closed ti c) ∧ e2 ≠ .wire (.closed ti c) := fun ti c hc =>
    ⟨(by dsimp only [e1]; intro h; cases h),
     (by
      rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · rcases hc with rfl | rfl <;> (intro h; cases h)
      · rcases hc with rfl | rfl <;> cases closeRole <;> (intro h; cases h)
      · rcases hc with rfl | rfl <;> (intro h; cases h)
      · rcases hc with rfl | rfl <;> (intro h; cases h))⟩
  have hcong_tr1 : congestionNow (tr ++ [e1]) = congestionNow tr := by
    unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; rfl
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, _⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro x hx
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
      rcases hx with h | rfl | rfl
      · exact hShape x h
      · trivial
      · rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
    -- EntryTimesOk
    · intro i j hij x y hx hy
      have hjlen : j < tr.length + 2 := by
        have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
      by_cases hjlt : j < tr.length
      · rw [getElem?_append2_lt (by omega)] at hx
        rw [getElem?_append2_lt hjlt] at hy
        exact hTimes i j hij x y hx hy
      · have hy_t : y.time = t := by
          by_cases hj1 : j = tr.length
          · subst hj1; rw [getElem?_append2_eq1] at hy; cases hy; exact he1_time
          · have hj2 : j = tr.length + 1 := by omega
            subst hj2; rw [getElem?_append2_eq2] at hy; cases hy; exact he2_time
        rw [hy_t]
        by_cases hilt : i < tr.length
        · rw [getElem?_append2_lt hilt] at hx
          exact ht x (List.mem_of_getElem? hx)
        · have hi1 : i = tr.length := by omega
          subst hi1; rw [getElem?_append2_eq1] at hx; cases hx
          exact Nat.le_refl t
    -- RttClearOk
    · exact forall_prefixes_append2 hRttClear trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- RetransmitTimingOk
    · exact forall_prefixes_append2 hRetxTim trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hne hsack
      rw [take_append2_le tr e1 e2 (by omega), take_append2_le tr e1 e2 (by omega)] at hlt
      rw [take_append2_le tr e1 e2 (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_append2_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_append2_lt (by omega)],
        by rwa [take_append2_le tr e1 e2 (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_append2_ne hk (hne_rtt tk r).1.symm (hne_rtt tk r).2.symm
      rw [getElem?_append2_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_append2_le tr e1 e2 (by omega)],
        by rwa [take_append2_le tr e1 e2 (by omega)],
        by rwa [take_append2_le tr e1 e2 (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · left
        exact ⟨i, s, n, hij, by rwa [getElem?_append2_lt (by omega)],
          by rwa [take_append2_le tr e1 e2 (by omega)],
          by rwa [take_append2_le tr e1 e2 (by omega)], hr,
          by rwa [take_append2_le tr e1 e2 (by omega)]⟩
      · right
        exact ⟨by rwa [take_append2_le tr e1 e2 (by omega)], hticks⟩
    -- RttPerRttOk
    · intro i j s n x m hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_append2_ne hj (hne_recv x m).1.symm (hne_recv x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hss
      rw [take_append2_le tr e1 e2 (by omega)] at honce
      rw [take_append2_le tr e1 e2 (by omega), take_append2_le tr e1 e2 (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e1, e2] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hjlt], tk, r,
        by rwa [getElem?_append2_lt hklt]⟩
    -- R1Ok
    · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      have hjlt := lt_of_getElem?_append2_ne hj (hne_sent z n).1.symm (hne_sent z n).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hss1
      rw [take_append2_le tr e1 e2 (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_append2_lt (by omega)])
            (by rwa [take_append2_le tr e1 e2 (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_append2_lt (by omega)]⟩, fun hron => ?_⟩
      rw [take_append2_le tr e1 e2 (by omega)] at hron
      obtain ⟨k2, t2, hsame, hreach2, hk2⟩ := hrep hron
      have hk2_lt : k2 < j := hsame.elim (·.1) (·.1)
      exact ⟨k2, t2, sameR1Stall_of_take_eq a tr (tr ++ [e1, e2]) y k2 j
        (take_append2_le tr e1 e2 (Nat.le_of_lt hjlt)).symm hsame,
        by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt (by omega)]⟩
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent z n).1.symm (hne_sent z n).2.symm
        rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hilt := lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            Or.inl (by rwa [getElem?_append2_lt hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            Or.inr ⟨by rwa [take_append2_le tr e1 e2 (by omega)],
              by rwa [take_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt hklt]⟩⟩
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_append2_ne hi (hne_cl_to ti c hc).1.symm (hne_cl_to ti c hc).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
          by rwa [getElem?_append2_lt (by omega)], ?_⟩
        rw [take_append2_le tr e1 e2 (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact forall_prefixes_append2 hKeepAlive trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- CongestionRecordsOk
    · refine ⟨forall_prefixes_append2 hCongRec.1 trivial (by
          rcases he2_kind with rfl | rfl | ⟨pc, smss', hpc, hnq, _, rfl⟩ | ⟨_, _, rfl⟩
          · trivial
          · trivial
          · dsimp only [CongestionStepOk]
            rw [hcong_tr1, hpc]
            have hlt : lastTrigger (tr ++ [e1]) = some ((tr ++ [e1]).length - 1, e1) :=
              lastTrigger_of_getLast (by simp) hnr1
            rw [hlt]
            have hdrop : (tr ++ [e1]).drop ((tr ++ [e1]).length - 1 + 1) = [] :=
              List.drop_eq_nil_of_le (by simp)
            have hp1 : proj (tr ++ [e1]) = proj tr := by
              unfold proj; simp [e1, List.filterMap_append, Entry.event?]
            simp [hdrop, e1, hnq, hp1]
            exact hcong_smss pc smss' hpc rfl
          · trivial),
        fun i ti hi hest hcs heo hprobe j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hest hcs heo hprobe
        rw [take_append2_le tr e1 e2 (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo hprobe j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append2_lt (by omega)], hcwnd,
          fun hnr => by
            rw [take_append2_le tr e1 e2 (by omega)] at hnr ⊢
            exact hss2 hnr⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hacks hrec hlep hpc
        rw [take_append2_le tr e1 e2 (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append2_lt (by omega)], hle⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi
        rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hpc hss
        rw [take_append2_le tr e1 e2 (by omega : i + 1 ≤ tr.length)] at hcap
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
          hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append2_lt (by omega)]⟩
    -- CaPerRttOk
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_append2_ne hj (hne_recv x m).1.symm (hne_recv x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_congr (tr := tr) (fun k hk => take_append2_le tr e1 e2 (by omega))] at hout
      have hre_eq := reactionEnd_append2_nonReaction tr e1 e2 hnr1 hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_append2_lt tr e1 e2 hhi_lt]
      simp only [tr', List.length_append, List.length_cons, List.length_nil]
      rw [range_filter_append2 (by simp; omega) (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_append2_lt hklt, take_append2_le tr e1 e2 (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_append2 hCwndBnd trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- EceTimerOk
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hmay hred hcv
        rw [take_append2_le tr e1 e2 (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append2_lt (by omega)],
          by rwa [rtoAtReaction_append2_nonReaction cfg.rto a tr e1 e2 hnr1 hilt]⟩
      · obtain ⟨w, hw, hexpiry⟩ := Option.bind_eq_some_iff.mp hk
        have hne1 : w ≠ e1 := by
          rintro rfl
          cases hexpiry
        have hne2 : w ≠ e2 := by
          rintro rfl
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            cases hexpiry
        have hklt := lt_of_getElem?_append2_ne hw hne1 hne2
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hklt] at hk
        rw [take_append2_le tr e1 e2 (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_append2_lt (by omega)])
        rw [rtoAtReaction_append2_nonReaction cfg.rto a tr e1 e2 hnr1 hilt]
        exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hest hmay hcv hred
      rw [take_append2_le tr e1 e2 (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append2_lt (by omega)],
        by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
        by_cases hilt : i < tr.length
        · rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
          rw [take_append2_le tr e1 e2 (by omega)] at hcv hrec hect
          rw [take_append2_le tr e1 e2 (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_append2_lt (by omega)]⟩
        · exfalso
          have hlen : i < tr.length + 2 := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
          by_cases h1 : i = tr.length
          · subst h1; rw [getElem?_append2_eq1] at hi; cases hi
          · have h2 : i = tr.length + 1 := by omega
            subst h2; rw [getElem?_append2_eq2] at hi
            rcases he2_kind with rfl | rfl | ⟨pc0, smss', hpc0, _, _, rfl⟩ | ⟨_, _, rfl⟩
            · cases hi
            · cases hi
            · obtain ⟨rfl, rfl⟩ := Entry.congestion.inj (Option.some.inj hi)
              have htk : tr'.take (tr.length + 1) = tr ++ [e1] := by
                simp only [tr', List.take_append]; simp
              rw [htk, hcong_tr1, hpc0] at hcv
              obtain rfl := Option.some.inj hcv
              exact Nat.lt_irrefl _ hlt.1
            · cases hi
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hest hect hflight hprobe
        rw [take_append2_le tr e1 e2 (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append2_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent s n).1.symm (hne_sent s n).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hest hmay hect hcv hred
        rw [take_append2_le tr e1 e2 (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append2_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_cwnd ti).1.symm (hne_cwnd ti).2.symm
        rw [getElem?_append2_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_append2_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_append2_lt (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega)], hlt, by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_append2_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_append2_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_append2_lt (by omega)], h1, h2,
            by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
        rw [getElem?_append2_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rw [getElem?_append2_lt hklt, take_append2_le tr e1 e2 (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_cl_fin ti cl hfin).1.symm (hne_cl_fin ti cl hfin).2.symm
        rw [getElem?_append2_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt]⟩
    -- UrgentReportOk
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_append2 hSendUrg trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- WindowUpdateBackedOk
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_append2_ne hi (hne_sent x m).1.symm (hne_sent x m).2.symm
      have hjlt : j < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hba hwu hall ⊢
      rw [take_append2_le tr e1 e2 (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_append2_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact forall_prefixes_append2 hUserState trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_user ti ci).1.symm (hne_user ti ci).2.symm
        rw [getElem?_append2_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
            rcases hx with h | h | h
            · exact hs x m h
            · exact absurd h.symm (hne_sent x m).1
            · exact absurd h.symm (hne_sent x m).2
          · rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
            rcases hx with h | h | h
            · exact hr x m h
            · exact absurd h.symm (hne_recv x m).1
            · exact absurd h.symm (hne_recv x m).2
        · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
          rw [getElem?_append2_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_append2_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_append2_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_append2_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
        have hilt : i < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_append2_lt (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_append2 (hPush hnf) trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- IcmpOk and IcmpPathMtuOk
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie' hi _ => ?_⟩, pmtu⟩
      · by_cases hilt : i < tr.length
        · rw [getElem?_append2_lt hilt] at hi; exact hIcmp.1 i ti ci hi
        · have hlen : i < tr.length + 2 := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
          by_cases h1 : i = tr.length
          · subst h1; rw [getElem?_append2_eq1] at hi; cases hi
          · have h2 : i = tr.length + 1 := by omega
            subst h2; rw [getElem?_append2_eq2] at hi
            rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
            · have hnq := (hrep_case rfl).1
              simp only [Option.some.injEq, Entry.report.injEq, Report.icmp.injEq] at hi
              rcases hi with ⟨-, hv6, ht4, -⟩
              unfold IcmpError.sourceQuench at hnq
              simp [hv6, ht4] at hnq
            · cases hi
            · cases hi
            · cases hi
      · by_cases hilt : i < tr.length
        · rw [getElem?_append2_lt hilt] at hi
          refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
          · rw [take_append2_le tr e1 e2 (by omega)] at hinf hron
            have hi1 : i + 1 < tr.length := hNoIcmp i ti ie' hi hsoft hinf hron
            obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie' hi hi1).1 hsoft hinf hron
            exact ⟨t', by rwa [getElem?_append2_lt hi1]⟩
          · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
            · have hklt := lt_of_getElem?_append2_ne hk (hne_sent x m).1.symm (hne_sent x m).2.symm
              have hi1 : i + 1 < tr.length := by omega
              rw [getElem?_append2_lt hklt] at hk
              rw [take_append2_le tr e1 e2 (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [getElem?_append2_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').1 x m hk hrst
            · by_cases hklt : k < tr.length
              · have hi1 : i + 1 < tr.length := by omega
                rw [getElem?_append2_lt hklt] at hk
                have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                  fun j hij hjk => by
                    obtain ⟨t', r, hj⟩ := hrep j hij hjk
                    exact ⟨t', r, by rwa [getElem?_append2_lt (by omega)] at hj⟩
                exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').2 tk hk
              · have hkeq : k = tr.length + 1 := by
                  have hlen : k < tr.length + 2 := by
                    have := (List.getElem?_eq_some_iff.mp hk).1; simpa [tr'] using this
                  by_cases hk1 : k = tr.length
                  · subst hk1; rw [getElem?_append2_eq1] at hk; cases hk
                  · omega
                subst hkeq
                obtain ⟨t', r, hrep_e1⟩ := hrep tr.length hilt (Nat.lt_succ_self _)
                rw [getElem?_append2_eq1] at hrep_e1
                cases hrep_e1
        · have h1 : i = tr.length := by
            have hlen : i < tr.length + 2 := by
              have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
            by_cases h2 : i = tr.length + 1
            · subst h2; rw [getElem?_append2_eq2] at hi
              rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hi
            · omega
          subst h1; rw [getElem?_append2_eq1] at hi
          obtain ⟨rfl, rfl⟩ := Entry.icmp.inj (Option.some.inj hi)
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, hns, rfl⟩ | ⟨_, hns, rfl⟩
          · refine ⟨fun _ _ _ => ⟨t, getElem?_append2_eq2 tr e1 _⟩, fun _ k hik _ => ?_⟩
            refine ⟨fun x m hk _ => ?_, fun tk hk => ?_⟩
            · have hklt := lt_of_getElem?_append2_ne hk (hne_sent x m).1.symm (hne_sent x m).2.symm
              omega
            · have hlen : k < tr.length + 2 := by
                have := (List.getElem?_eq_some_iff.mp hk).1; simpa [tr'] using this
              have hk2 : k = tr.length + 1 := by omega
              subst hk2; rw [getElem?_append2_eq2] at hk; cases hk
          · have hns : ie.soft = false := icmp_hard_implies_not_soft (habort_case rfl).1
            exact ⟨(fun hs => by rw [hns] at hs; cases hs), (fun hs => by rw [hns] at hs; cases hs)⟩
          · exact ⟨(fun hs => by rw [hns] at hs; cases hs), (fun hs => by rw [hns] at hs; cases hs)⟩
          · exact ⟨(fun hs => by rw [hns] at hs; cases hs), (fun hs => by rw [hns] at hs; cases hs)⟩
    -- IpFieldsOk
    · exact forall_prefixes_append2 hIpFields trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
          by rwa [getElem?_append2_lt hklt], hle⟩
      · rw [show tr ++ [e1, e2] = (tr ++ [e1]) ++ [e2] by simp]
        exact recoveryRoundOk_snoc_nonSend
          (recoveryRoundOk_snoc_nonSend hLossRec.2.1 (fun x m => (hne_sent x m).1))
          (fun x m => (hne_sent x m).2)
      · have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
          by rwa [getElem?_append2_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
        by_cases hklt : k < tr.length
        · rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hklt] at hk
          rw [take_append2_le tr e1 e2 (by omega)] at hrep
          rw [take_append2_le tr e1 e2 (by omega)] at hcub hpc
          rw [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt] at hrek
          have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
               | .congestion _ c' =>
                   reactionEnd tr i ≤ j →
                   ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro j hij hjk e' hj
            have hm := hmid j hij hjk e' (by rwa [getElem?_append2_lt (by omega)])
            cases e' with
            | lossDetected _ _ | timerExpired _ => exact hm
            | congestion _ c' =>
              intro hre pc' hpc'
              rw [← reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt] at hre
              exact hm hre pc' (by rwa [take_append2_le tr e1 e2 (by omega)])
            | _ => trivial
          exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
        · have hlen : k < tr.length + 2 := by
            have := (List.getElem?_eq_some_iff.mp hk).1; simpa [tr'] using this
          by_cases hk1 : k = tr.length
          · subst hk1; rw [getElem?_append2_eq1] at hk; cases hk
          · have hk2 : k = tr.length + 1 := by omega
            subst hk2; rw [getElem?_append2_eq2] at hk
            rcases he2_kind with rfl | rfl | ⟨pc0, smss', hpc0, _, _, rfl⟩ | ⟨_, _, rfl⟩
            · cases hk
            · cases hk
            · obtain ⟨rfl, rfl⟩ := Entry.congestion.inj (Option.some.inj hk)
              have htk : tr'.take (tr.length + 1) = tr ++ [e1] := by
                simp only [tr', List.take_append]; simp
              rw [htk, hcong_tr1, hpc0] at hpc
              obtain rfl := Option.some.inj hpc
              exact Nat.le_add_right _ _
            · cases hk
      · have hjlt := lt_of_getElem?_append2_ne hj (hne_recv x' m').1.symm (hne_recv x' m').2.symm
        have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
        have hi'lt : i' < tr.length := by omega
        rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hi'lt] at hi'; rw [getElem?_append2_lt hjlt] at hj
        rw [take_append2_le tr e1 e2 (by omega)] at hrep
        rw [take_append2_le tr e1 e2 (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_congr (tr := tr) (fun k hk => take_append2_le tr e1 e2 (by omega))] at hout
        have hre_eq := reactionEnd_append2_nonReaction tr e1 e2 hnr1 hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_append2_lt tr e1 e2 hhi_lt]
        simp only [tr', List.length_append, List.length_cons, List.length_nil]
        rw [range_filter_append2 (by simp; omega) (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_append2_lt (by omega)])
          cases e' with
          | lossDetected _ _ | timerExpired _ => exact hm
          | congestion _ c' =>
            intro hre pc' hpc'
            rw [← reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt] at hre
            exact hm hre pc' (by rwa [take_append2_le tr e1 e2 (by omega)])
          | _ => trivial
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_append2_lt hklt, take_append2_le tr e1 e2 (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
          by rwa [getElem?_append2_lt hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_sent s n).1.symm (hne_sent s n).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hss hep hmin
        simp only [tr', List.length_append, List.length_cons, List.length_nil]
        rw [range_filter_append2 (by simp [e1]) (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [getElem?_append2_lt hklt, take_append2_le tr e1 e2 (by omega)]
    -- LocalAddressOk
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_append2_ne hj (hne_sent x m).1.symm (hne_sent x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_append2_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_append2_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x m hx
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
      rcases hx with h | h | h
      · exact hRetRoute x m h
      · exact absurd h.symm (hne_recv x m).1
      · exact absurd h.symm (hne_recv x m).2
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_append2 hSendData trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    · exact forall_prefixes_append2 hSendAfter trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    · exact forall_prefixes_append2 hFinAfter trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    · apply forall_prefixes_append2 hAbortCall (fun _ => trivial)
      intro hp
      rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · trivial
      · cases role : closeRole with
        | none => rfl
        | some passive =>
          simp [List.any_append, Entry.abortCall, hnoabort passive role] at hp
      · trivial
      · trivial
    · exact forall_prefixes_append2 hRecvData trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- AbortCloseOk
    · intro i ti hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append2_lt hilt] at hi
        rcases hAbortClose i ti hi with
          ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
          ⟨j, hji, tj, ie', hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
        · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_append2_lt (by omega)]⟩
        · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_append2_lt (by omega)], hrec,
            by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie', by rwa [getElem?_append2_lt (by omega)], hhard,
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_append2_lt (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega), take_append2_le tr e1 e2 (by omega)]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_append2_lt (by omega)]⟩))))
        · have hjl := TcpProtoSpec.lt_of_inResponse hji
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
            by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_append2_lt (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩))))
      · have hlen : i < tr.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        by_cases h1 : i = tr.length
        · subst h1; rw [getElem?_append2_eq1] at hi; cases hi
        · have h2 : i = tr.length + 1 := by omega
          subst h2; rw [getElem?_append2_eq2] at hi
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · cases hi
          · cases closeRole with
            | none =>
              obtain ⟨hhard, hinf⟩ := habort_case rfl
              exact Or.inr (Or.inr (Or.inl ⟨tr.length, Nat.lt_succ_self _, t, ie,
                getElem?_append2_eq1 tr e1 _, hhard,
                by rw [take_append2_le tr e1 _ (Nat.le_refl _), List.take_length]; exact hinf⟩))
            | some passive => cases hi
          · cases hi
          · cases hi
    -- RefusedOk
    · exact forall_prefixes_append2 hRefused trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have different : Entry.wire (.closed ti .userClose) ≠ e2 := by
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · intro h; cases h
          · cases closeRole <;> (intro h; cases h)
          · intro h; cases h
          · intro h; cases h
        have hilt := lt_of_getElem?_append2_ne hi (by intro h; cases h) different
        rw [getElem?_append2_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_append2_lt (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_user ti .close).1.symm (hne_user ti .close).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_append2 hLossDet trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    · exact forall_prefixes_append2 hSynReq trivial (by rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt],
            fun j hij hjk x m => by rw [getElem?_append2_lt (by omega)]; exact hns j hij hjk x m⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append2_le tr e1 e2 (by omega)], by rwa [getElem?_append2_lt hklt]⟩
      · have hilt := lt_of_getElem?_append2_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).1.symm
          (hne_cl_to ti .timeout (Or.inl rfl)).2.symm
        rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_append2_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append2_le tr e1 e2 (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append2_lt (by omega)],
            by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [inResponse_append2_le tr e1 e2 (by omega)]⟩
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append2_lt hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)], hact⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], hact,
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, x, m, hji, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], hact,
            by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)],
            uOff, by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie', hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie', by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], h1, h2, h3, h4,
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | excessiveRetransmission =>
          rw [take_append2_le tr e1 e2 (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
              by rwa [getElem?_append2_lt (by omega)], by rwa [take_append2_le tr e1 e2 (by omega)]⟩
        | abandoned n =>
          obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append2_le tr e1 e2 (by omega)],
            by rwa [getElem?_append2_lt (by omega)], hact, hrstq,
            by rwa [take_append2_le tr e1 e2 (by omega)],
            by rwa [take_append2_le tr e1 e2 (by omega)]⟩
      · have hlen : i < tr.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        by_cases h1 : i = tr.length
        · subst h1; rw [getElem?_append2_eq1] at hi; cases hi
        · have h2 : i = tr.length + 1 := by omega
          subst h2; rw [getElem?_append2_eq2] at hi
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · obtain ⟨rfl, rfl⟩ := Entry.report.inj (Option.some.inj hi)
            obtain ⟨hnq, hinf⟩ := hrep_case rfl
            exact ⟨tr.length, t, ie, inResponse_next tr' tr.length,
              getElem?_append2_eq1 tr e1 _, rfl, rfl, rfl, hnq,
              by rw [take_append2_le tr e1 _ (Nat.le_refl _), List.take_length]; exact hinf⟩
          · cases hi
          · cases hi
          · cases hi
    -- ListenSynAckTsOk
    · refine timestampOfferOk_append (fun e he => ?_) hTsOffer
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact ⟨fun x m h => absurd h (hne_sent x m).2, fun x m => (hne_recv x m).2⟩
    · rw [show tr ++ [e1, e2] = (tr ++ [e1]) ++ [e2] by simp]
      exact (hChallenge.snoc_nonReceive (fun x m => (hne_recv x m).1)).snoc_nonReceive
        (fun x m => (hne_recv x m).2)
    · rw [show tr ++ [e1, e2] = (tr ++ [e1]) ++ [e2] by simp]
      exact (hIsn.snoc_nonSend (fun x m => (hne_sent x m).1)).snoc_nonSend
        (fun x m => (hne_sent x m).2)
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
      rw [getElem?_append2_lt hilt] at hi
      have := hNoReset i x m hi hact
      simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_append2_ne hi (hne_cl_fin ti cl hfin).1.symm (hne_cl_fin ti cl hfin).2.symm
      rw [getElem?_append2_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hn⟩
    · intro i ti ie' hi hsoft hinf hron
      by_cases hilt : i < tr.length
      · rw [getElem?_append2_lt hilt] at hi
        rw [take_append2_le tr e1 e2 (by omega)] at hinf hron
        have := hNoIcmp i ti ie' hi hsoft hinf hron
        simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
      · have hlen : i < tr.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        by_cases h1 : i = tr.length
        · subst h1; simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
        · have h2 : i = tr.length + 1 := by omega
          subst h2; rw [getElem?_append2_eq2] at hi
          rcases he2_kind with rfl | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hi
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append2_ne hi (hne_user ti .close).1.symm (hne_user ti .close).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append, List.length_cons, List.length_nil]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_append2_ne hi (hne_recv x m).1.symm (hne_recv x m).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_append2_ne hi (hne_loss ti y).1.symm (hne_loss ti y).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hilt],
        by rwa [getElem?_append2_lt hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_append2_ne hj (hne_recv x m).1.symm (hne_recv x m).2.symm
      have hilt : i < tr.length := by omega
      rw [getElem?_append2_lt hilt] at hi; rw [getElem?_append2_lt hjlt] at hj
      rw [take_append2_le tr e1 e2 (by omega)] at hss
      rw [take_append2_le tr e1 e2 (by omega)] at honce
      rw [take_append2_le tr e1 e2 (by omega), take_append2_le tr e1 e2 (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e1, e2] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_append2_nonReaction tr e1 e2 hnr1 hjlt], tk, r,
        by rwa [getElem?_append2_lt hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append2_ne hi (hne_timer ti).1.symm (hne_timer ti).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp only [tr', List.length_append, List.length_cons, List.length_nil]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_append2_ne hi (hne_cl_to ti .timeout (Or.inl rfl)).1.symm
        (hne_cl_to ti .timeout (Or.inl rfl)).2.symm
      rw [getElem?_append2_lt hilt] at hi
      rw [take_append2_le tr e1 e2 (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_append2_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_append2_le tr e1 e2 (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append2_lt (by omega)],
          by rwa [inResponse_append2_le tr e1 e2 (by omega)],
          by rwa [inResponse_append2_le tr e1 e2 (by omega)]⟩

/-! ## Public ICMP trace preservation theorems -/

/-- Appending `[.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)]` (for a
non-Source-Quench, sequence-validated ICMP error) preserves `EndpointTraceUntimed`
and `NoPendingEndpointObligations`. -/
theorem endpointTraceUntimed_and_noPending_snoc_icmp_report
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (ie : IcmpError M)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnq : ie.sourceQuench = false)
    (hinf : ie.seqInFlight a (proj tr) = true)
    (pmtu : IcmpPathMtuOk (cfgOf secret) a
      (tr ++ [.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)]) reopened :=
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
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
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
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened ∧
    NoPendingEndpointObligations cfg a tr' reopened ∧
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
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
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
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened ∧
    NoPendingEndpointObligations cfg a tr' reopened ∧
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

theorem proj_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat) (ie : IcmpError M)
    (c : CongestionVars) :
    proj (tr ++ [.icmp t ie, .congestion t c]) = proj tr := by
  unfold proj
  simp [List.filterMap_append, Entry.event?]

/-- Appending `[.icmp t ie, .congestion t { pc with smss := smss' }]` (for a
TooBig / non-Source-Quench, non-soft ICMP error on an established connection)
preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`. -/
theorem endpointTraceUntimed_and_noPending_snoc_icmp_congestion
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (ie : IcmpError M)
    (pc : CongestionVars) (smss' : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hpc : congestionNow tr = some pc)
    (hnq : ie.sourceQuench = false)
    (hns : ie.soft = false)
    (hsmss_cap : smss' ≤ smssCap (cfgOf secret) net a (tr ++ [.icmp t ie]))
    (hsmss_le : smss' ≤ pc.smss)
    (pmtu : IcmpPathMtuOk (cfgOf secret) a (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }]) reopened :=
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
theorem endpointTraceUntimed_and_noPending_snoc_icmp_path_reduction
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t limit : Nat) (ie : IcmpError M)
    (before : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (pending : NoPendingEndpointObligations cfg a tr reopened)
    (time : ∀ entry ∈ tr, entry.time ≤ t)
    (kind : ie.soft = false)
    (wire : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)])))
    (path : IcmpPathMtuOk (cfgOf secret) a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) reopened := by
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

/-! ## `RowMatchesInc` trace invariance under `tr ++ [.icmp t ie, .report t r]` and `tr ++ [.icmp t ie, .congestion t c]` -/

theorem lastCall_append2_icmp_report {M α : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) (f : UserCall → Option α) :
    lastCall (tr ++ [.icmp t ie, .report t r]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  simp

theorem entries_append2_icmp_report {M : Type} (l : List (Ev M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    entries (l ++ [.entry (.icmp t ie), .entry (.report t r)]) =
      entries l ++ [.icmp t ie, .report t r] := by
  induction l with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

theorem listening_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    listening (tr ++ [.icmp t ie, .report t r]) = listening tr := by
  unfold listening
  rw [lastCall_append2_icmp_report, proj_append2_icmp_report]

theorem listens_append2_icmp_report {M : Type} (l : List (Ev M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    HostForm.listens (l ++ [.entry (.icmp t ie), .entry (.report t r)]) = HostForm.listens l := by
  unfold HostForm.listens
  rw [entries_append2_icmp_report, lastCall_append2_icmp_report]

theorem connectionLive_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (ie : IcmpError M) (r : Report) :
    connectionLive a (tr ++ [.icmp t ie, .report t r]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_append2_icmp_report, List.any_append]
  simp [Entry.openCall]

theorem any_closeCall_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    (tr ++ [Entry.icmp t ie, Entry.report t r]).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]; simp [Entry.closeCall]

theorem any_abortCall_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    (tr ++ [Entry.icmp t ie, Entry.report t r]).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]; simp [Entry.abortCall]

theorem congestionNow_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    congestionNow (tr ++ [.icmp t ie, .report t r]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append, List.filterMap_append]
  simp

theorem dupAcks_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    dupAcks a (tr ++ [.icmp t ie, .report t r]) = dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_append2, List.foldl_append]
  rfl

theorem inRecovery_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    inRecovery a (tr ++ [.icmp t ie, .report t r]) = inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_append2, List.foldl_append]
  rfl

theorem lossEpisode_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    lossEpisode a (tr ++ [.icmp t ie, .report t r]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [prefixes_append2, List.foldl_append]
  rfl

theorem sendStream_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    sendStream (tr ++ [.icmp t ie, .report t r]) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append]
  simp

theorem receivedStream_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    receivedStream (tr ++ [.icmp t ie, .report t r]) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append]
  simp

theorem written_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    written (tr ++ [.icmp t ie, .report t r]) = written tr := by
  unfold written
  rw [sendStream_append2_icmp_report]

theorem sentNew_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    sentNew a (tr ++ [.icmp t ie, .report t r]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_append2, List.map_append, List.sum_append]
  simp

theorem lastReductionOffset_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) :
    lastReductionOffset a (tr ++ [.icmp t ie, .report t r]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_append2, List.foldl_append]
  rfl

theorem reducedThisWindow_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    reducedThisWindow a (tr ++ [.icmp t ie, .report t r]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_append2_icmp_report, proj_append2_icmp_report, sentNew_append2_icmp_report]

theorem sentOnce_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.icmp t ie, .report t r]) i s ↔ sentOnce a tr i s := by
  unfold sentOnce
  constructor
  · intro h j hj hne z m hzj hss y hocc hout
    have h1 := h j (by simp; omega) hne z m (by rwa [getElem?_append2_lt hj])
      (by rwa [take_append2_le tr _ _ (by omega)]) y hocc
      (fun l hl1 hl2 => by
        rw [take_append2_le tr _ _ (by omega)]
        exact hout l hl1 hl2)
    exact h1
  · intro h j _ hne z m hzj hss y hocc hout
    have hjlt : j < tr.length := lt_of_getElem?_append2_ne hzj (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_append2_lt hjlt] at hzj
    rw [take_append2_le tr _ _ (by omega)] at hss
    exact h j hjlt hne z m hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_append2_le tr _ _ (by omega)] at this)

theorem rtoRecoveryPoint_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) :
    rtoRecoveryPoint a (tr ++ [.icmp t ie, .report t r]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint; rw [prefixes_append2, List.foldl_append]; rfl

theorem stalledSince_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.icmp t ie, .report t r]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_append2, List.foldl_append]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.report t r]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_report tr t ie r
  dsimp only [List.foldl]
  rw [hp1, hp2, hout]; rfl

theorem probeTransmissions_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.icmp t ie, .report t r]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_append2, List.foldl_append]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.report t r]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_report tr t ie r
  dsimp only [List.foldl]
  rw [hp1, hp2, hout]; rfl

theorem lastSend_append2_icmp_report {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (r : Report) (y : UInt32) :
    lastSend p a (tr ++ [.icmp t ie, .report t r]) y = lastSend p a tr y := by
  unfold lastSend; rw [prefixes_append2, List.foldl_append]; rfl

theorem sameStall_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) (y : UInt32) (k : Nat)
    (hs : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [.icmp t ie, .report t r]) y k (tr ++ [Entry.icmp t ie, Entry.report t r]).length := by
  have hlen : (tr ++ [Entry.icmp t ie, Entry.report t r]).length = tr.length + 2 := by simp
  have hp_ge : ∀ l, tr.length ≤ l → proj ((tr ++ [Entry.icmp t ie, Entry.report t r]).take l) = proj tr := by
    intro l hl
    by_cases h1 : l = tr.length
    · subst h1; rw [take_append2_le _ _ _ (Nat.le_refl _), List.take_length]
    · by_cases h2 : l = tr.length + 1
      · subst h2
        have htk : (tr ++ [Entry.icmp t ie, Entry.report t r]).take (tr.length + 1) = tr ++ [.icmp t ie] := by
          rw [List.take_append]; simp
        rw [htk]; unfold proj; simp [List.filterMap_append, Entry.event?]
      · have htk : (tr ++ [Entry.icmp t ie, Entry.report t r]).take l = tr ++ [.icmp t ie, .report t r] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, proj_append2_icmp_report]
  have htake_full : proj ((tr ++ [Entry.icmp t ie, Entry.report t r]).take (tr.length + 2)) = proj tr :=
    hp_ge (tr.length + 2) (by omega)
  have htake_old : proj (tr.take tr.length) = proj tr := by rw [List.take_length]
  rcases hs with ⟨hklt, h1, h2⟩
  rw [hlen]
  refine ⟨by omega, fun l hkl hlj => ?_, fun l rx m hkl hlj hget hack hact => ?_⟩
  · rw [htake_full]
    by_cases hlt : l ≤ tr.length
    · rw [take_append2_le _ _ _ hlt]
      simpa [htake_old] using h1 l hkl hlt
    · rw [hp_ge l (by omega)]
      simpa [htake_old] using h1 tr.length (by omega) (Nat.le_refl _)
  · have hlt : l < tr.length := lt_of_getElem?_append2_ne hget (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_append2_lt hlt] at hget
    rw [take_append2_le _ _ _ (by omega), take_append2_le _ _ _ (by omega)]
    exact h2 l rx m hkl hlt hget hack hact

theorem rtoAfter_append2_icmp_report {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (r : Report) :
    rtoAfter p a (tr ++ [.icmp t ie, .report t r]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_append2, List.foldl_append]
  dsimp only [List.foldl, rtoStep]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.report t r]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_report tr t ie r
  simp [hp1, hp2, proj_append2_icmp_report]

theorem urgentEndOffset_append2_icmp_report {M : Type} (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) :
    urgentEndOffset (tr ++ [.icmp t ie, .report t r]) = urgentEndOffset tr := by
  unfold urgentEndOffset; rw [prefixes_append2, List.foldl_append]; rfl

/-! ### Invariance under `tr ++ [.icmp t ie, .congestion t c]` -/

theorem lastCall_append2_icmp_cong {M α : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) (f : UserCall → Option α) :
    lastCall (tr ++ [.icmp t ie, .congestion t c]) f = lastCall tr f := by
  unfold lastCall; rw [List.reverse_append, List.filterMap_append]; simp

theorem entries_append2_icmp_cong {M : Type} (l : List (Ev M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    entries (l ++ [.entry (.icmp t ie), .entry (.congestion t c)]) =
      entries l ++ [.icmp t ie, .congestion t c] := by
  induction l with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

theorem listening_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    listening (tr ++ [.icmp t ie, .congestion t c]) = listening tr := by
  unfold listening; rw [lastCall_append2_icmp_cong, proj_append2_icmp_cong]

theorem listens_append2_icmp_cong {M : Type} (l : List (Ev M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    HostForm.listens (l ++ [.entry (.icmp t ie), .entry (.congestion t c)]) = HostForm.listens l := by
  unfold HostForm.listens; rw [entries_append2_icmp_cong, lastCall_append2_icmp_cong]

theorem connectionLive_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (ie : IcmpError M) (c : CongestionVars) :
    connectionLive a (tr ++ [.icmp t ie, .congestion t c]) reopened = connectionLive a tr reopened := by
  unfold connectionLive; rw [proj_append2_icmp_cong, List.any_append]; simp [Entry.openCall]

theorem any_closeCall_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    (tr ++ [Entry.icmp t ie, Entry.congestion t c]).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]; simp [Entry.closeCall]

theorem any_abortCall_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    (tr ++ [Entry.icmp t ie, Entry.congestion t c]).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]; simp [Entry.abortCall]

theorem congestionNow_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    congestionNow (tr ++ [.icmp t ie, .congestion t c]) = some c := by
  unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; rfl

theorem dupAcks_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    dupAcks a (tr ++ [.icmp t ie, .congestion t c]) = dupAcks a tr := by
  unfold dupAcks; rw [prefixes_append2, List.foldl_append]; rfl

theorem inRecovery_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    inRecovery a (tr ++ [.icmp t ie, .congestion t c]) =
      inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_append2, List.foldl_append]
  have hrecord : fastRetransmitRecord a (tr ++ [.icmp t ie]) = false := by
    have htrigger := lastTrigger_of_getLast
      (tr := tr ++ [Entry.icmp t ie]) (by simp) (show (Entry.icmp t ie).isReaction = false from rfl)
    unfold fastRetransmitRecord
    rw [htrigger]
  simp [hrecord]

theorem lossEpisode_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    lossEpisode a (tr ++ [.icmp t ie, .congestion t c]) = lossEpisode a tr := by
  unfold lossEpisode; rw [prefixes_append2, List.foldl_append]; rfl

theorem rtoRecoveryPoint_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) :
    rtoRecoveryPoint a (tr ++ [.icmp t ie, .congestion t c]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint; rw [prefixes_append2, List.foldl_append]; rfl

theorem stalledSince_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.icmp t ie, .congestion t c]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_append2, List.foldl_append]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.congestion t c]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_cong tr t ie c
  dsimp only [List.foldl]
  rw [hp1, hp2, hout]; rfl

theorem probeTransmissions_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.icmp t ie, .congestion t c]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_append2, List.foldl_append]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.congestion t c]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_cong tr t ie c
  dsimp only [List.foldl]
  rw [hp1, hp2, hout]; rfl

theorem lastSend_append2_icmp_cong {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (c : CongestionVars) (y : UInt32) :
    lastSend p a (tr ++ [.icmp t ie, .congestion t c]) y = lastSend p a tr y := by
  unfold lastSend; rw [prefixes_append2, List.foldl_append]; rfl

theorem sameStall_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) (y : UInt32) (k : Nat)
    (hs : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [.icmp t ie, .congestion t c]) y k (tr ++ [Entry.icmp t ie, Entry.congestion t c]).length := by
  have hlen : (tr ++ [Entry.icmp t ie, Entry.congestion t c]).length = tr.length + 2 := by simp
  have hp_ge : ∀ l, tr.length ≤ l → proj ((tr ++ [Entry.icmp t ie, Entry.congestion t c]).take l) = proj tr := by
    intro l hl
    by_cases h1 : l = tr.length
    · subst h1; rw [take_append2_le _ _ _ (Nat.le_refl _), List.take_length]
    · by_cases h2 : l = tr.length + 1
      · subst h2
        have htk : (tr ++ [Entry.icmp t ie, Entry.congestion t c]).take (tr.length + 1) = tr ++ [.icmp t ie] := by
          rw [List.take_append]; simp
        rw [htk]; unfold proj; simp [List.filterMap_append, Entry.event?]
      · have htk : (tr ++ [Entry.icmp t ie, Entry.congestion t c]).take l = tr ++ [.icmp t ie, .congestion t c] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, proj_append2_icmp_cong]
  have htake_full : proj ((tr ++ [Entry.icmp t ie, Entry.congestion t c]).take (tr.length + 2)) = proj tr :=
    hp_ge (tr.length + 2) (by omega)
  have htake_old : proj (tr.take tr.length) = proj tr := by rw [List.take_length]
  rcases hs with ⟨hklt, h1, h2⟩
  rw [hlen]
  refine ⟨by omega, fun l hkl hlj => ?_, fun l rx m hkl hlj hget hack hact => ?_⟩
  · rw [htake_full]
    by_cases hlt : l ≤ tr.length
    · rw [take_append2_le _ _ _ hlt]
      simpa [htake_old] using h1 l hkl hlt
    · rw [hp_ge l (by omega)]
      simpa [htake_old] using h1 tr.length (by omega) (Nat.le_refl _)
  · have hlt : l < tr.length := lt_of_getElem?_append2_ne hget (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_append2_lt hlt] at hget
    rw [take_append2_le _ _ _ (by omega), take_append2_le _ _ _ (by omega)]
    exact h2 l rx m hkl hlt hget hack hact

theorem rtoAfter_append2_icmp_cong {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (c : CongestionVars) :
    rtoAfter p a (tr ++ [.icmp t ie, .congestion t c]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_append2, List.foldl_append]
  dsimp only [List.foldl, rtoStep]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.congestion t c]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_cong tr t ie c
  simp [hp1, hp2, proj_append2_icmp_cong]

theorem urgentEndOffset_append2_icmp_cong {M : Type} (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) :
    urgentEndOffset (tr ++ [.icmp t ie, .congestion t c]) = urgentEndOffset tr := by
  unfold urgentEndOffset; rw [prefixes_append2, List.foldl_append]; rfl

theorem sendStream_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    sendStream (tr ++ [.icmp t ie, .congestion t c]) = sendStream tr := by
  unfold sendStream; rw [List.filterMap_append]; simp

theorem receivedStream_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    receivedStream (tr ++ [.icmp t ie, .congestion t c]) = receivedStream tr := by
  unfold receivedStream; rw [List.filterMap_append]; simp

theorem written_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    written (tr ++ [.icmp t ie, .congestion t c]) = written tr := by
  unfold written; rw [sendStream_append2_icmp_cong]

theorem sentNew_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    sentNew a (tr ++ [.icmp t ie, .congestion t c]) = sentNew a tr := by
  unfold sentNew; rw [prefixes_append2, List.map_append, List.sum_append]; simp

theorem lastReductionOffset_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (pc : CongestionVars) (smss' : Nat)
    (hpc : congestionNow tr = some pc) :
    lastReductionOffset a (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }]) =
      lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_append2, List.foldl_append]
  have hc1 : congestionNow (tr ++ [.icmp t ie]) = some pc := by
    unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; exact hpc
  have hlt : lastTrigger (tr ++ [Entry.icmp t ie]) = some ((tr ++ [Entry.icmp t ie]).length - 1, Entry.icmp t ie) :=
    lastTrigger_of_getLast (by simp) rfl
  dsimp only [List.foldl]
  rw [hc1, hlt]
  simp

theorem reducedThisWindow_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (pc : CongestionVars) (smss' : Nat)
    (hpc : congestionNow tr = some pc) :
    reducedThisWindow a (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }]) =
      reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_append2_icmp_cong a tr t ie pc smss' hpc, proj_append2_icmp_cong,
    sentNew_append2_icmp_cong]

theorem sentOnce_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.icmp t ie, .congestion t c]) i s ↔ sentOnce a tr i s := by
  unfold sentOnce
  constructor
  · intro h j hj hne z m hzj hss y hocc hout
    exact h j (by simp; omega) hne z m (by rwa [getElem?_append2_lt hj])
      (by rwa [take_append2_le tr _ _ (by omega)]) y hocc
      (fun l hl1 hl2 => by rw [take_append2_le tr _ _ (by omega)]; exact hout l hl1 hl2)
  · intro h j _ hne z m hzj hss y hocc hout
    have hjlt : j < tr.length := lt_of_getElem?_append2_ne hzj (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_append2_lt hjlt] at hzj
    rw [take_append2_le tr _ _ (by omega)] at hss
    exact h j hjlt hne z m hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2; rwa [take_append2_le tr _ _ (by omega)] at this)

end TcpLayerTopHandshakeIcmpTrace
