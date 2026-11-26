import TcpProtoSpec.Endpoint
import TcpLayerTopDataRfc
import TcpLayerTopHandshakeReclaim

/-! # Phase 4 isolated user-timeout RFC lemmas (`TcpLayerTopTimersUserTimeout`)

Isolated module containing ALL Phase 4 user-timeout proof lemmas against
`TcpProtoSpec.userTimeoutExpiredAt`, `UserTimeoutOk`, `TimeoutCloseOk`
(user-timeout disjunct), `ReportSoundOk` (`.userTimeout` case), and
`stalledSince`, per the `#241` isolation directive so any future revision
of the `stalledSince` user-timeout specification touches only this file.
-/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersUserTimeout

theorem property_append_of_snoc {α : Type} {P : List α → Prop} {log suffix : List α}
    (base : P log) (step : ∀ leading e, e ∈ suffix → P (log ++ leading) → P (log ++ leading ++ [e])) :
    P (log ++ suffix) := by
  induction suffix using List.reverseRecOn with
  | nil => simpa using base
  | append_singleton leading e ih =>
    rw [← List.append_assoc]
    exact step leading e (List.mem_append_right _ (List.mem_singleton_self _))
      (ih fun pre current inPrefix => step pre current (List.mem_append_left _ inPrefix))


/-! ## 1. `sndState`, `probesAnswered`, `userTimeoutNow`, `stalledSince` snoc invariance -/

private theorem prefixesAux_append_snoc {α : Type} (acc xs : List α) (e : α) :
    prefixesAux acc (xs ++ [e]) = prefixesAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixesAux, List.cons_append]
    rw [ih (acc ++ [x])]
    simp [List.append_assoc]

private theorem prefixes_snoc {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  simpa [prefixes] using prefixesAux_append_snoc [] xs e

private theorem mem_withPrefix_snd {p : List Event} {ev : Event} (h : ev ∈ p) :
    ∃ pre, (pre, ev) ∈ withPrefix p := by
  have aux : ∀ acc xs, ev ∈ xs → ∃ pre, (pre, ev) ∈ withPrefixAux acc xs := by
    intro acc xs hmem
    induction xs generalizing acc with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact ⟨acc, by simp [withPrefixAux]⟩
      · obtain ⟨pre, hp⟩ := ih (acc ++ [x]) hmem'
        exact ⟨pre, by simp [withPrefixAux, hp]⟩
  exact aux [] p h

theorem sndState_snoc_nonTxRx (a : Agreed) (p : List Event) (ev : Event)
    (hnx : ∀ x, ev ≠ .sent x) (hnr : ∀ r, ev ≠ .received r) :
    sndState a (p ++ [ev]) = sndState a p := by
  unfold sndState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  cases ev with
  | sent x => exact absurd rfl (hnx x)
  | received r => exact absurd rfl (hnr r)
  | closed _ _ => rfl
  | cwndReduced _ => rfl
  | pathMtuReduced _ _ => rfl
  | pathMtuConfirmed _ _ => rfl
  | pathProbeRequested _ _ _ => rfl
  | closeRequested _ => rfl

theorem peerAckWindow_snoc_nonTxRx (a : Agreed) (p : List Event) (ev : Event)
    (hnx : ∀ x, ev ≠ .sent x) (hnr : ∀ r, ev ≠ .received r) :
    peerAckWindow a (p ++ [ev]) = peerAckWindow a p := by
  unfold peerAckWindow
  rw [sndState_snoc_nonTxRx a p ev hnx hnr]

theorem earliestOutstanding_snoc_nonTxRx (a : Agreed) (p : List Event) (ev : Event)
    (hnx : ∀ x, ev ≠ .sent x) (hnr : ∀ r, ev ≠ .received r) :
    earliestOutstanding a (p ++ [ev]) = earliestOutstanding a p := by
  unfold earliestOutstanding
  rw [sndState_snoc_nonTxRx a p ev hnx hnr]

theorem probesAnswered_snoc_nonTxRx (a : Agreed) (p : List Event) (ev : Event)
    (hnx : ∀ x, ev ≠ .sent x) (hnr : ∀ r, ev ≠ .received r) :
    probesAnswered a (p ++ [ev]) = probesAnswered a p := by
  unfold probesAnswered adoptedZero effectiveWindow
  rw [sndState_snoc_nonTxRx a p ev hnx hnr, TcpLayerTopHandshakeReclaim.withPrefix_snoc]
  have hfilt_eq : ∀ f : List Event × Event → Bool, f (p, ev) = false →
      (withPrefix p ++ [(p, ev)]).filter f = (withPrefix p).filter f := fun f hf => by
    rw [List.filter_append, List.filter_cons, List.filter_nil, hf]; simp
  rw [hfilt_eq _ (by
    cases ev with
    | sent x => exact absurd rfl (hnx x)
    | received _ | closed _ _ | cwndReduced _ | pathMtuReduced _ _
    | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ => rfl)]
  cases hlast : ((withPrefix p).filter fun pe => match pe.2 with
      | .sent x => isEffProbe a pe.1 x.seg
      | _ => false).getLast? with
  | none => rfl
  | some last =>
    have hmem : last ∈ (withPrefix p).filter fun pe => match pe.2 with
        | .sent x => isEffProbe a pe.1 x.seg
        | _ => false := List.mem_of_getLast? hlast
    have hmem_wp : last ∈ withPrefix p := (List.mem_filter.mp hmem).1
    have hlen_wp : (withPrefix p).length = p.length := by
      have aux : ∀ acc xs, (withPrefixAux acc xs).length = xs.length := by
        intro acc xs; induction xs generalizing acc with
        | nil => rfl
        | cons x xs ih => simp [withPrefixAux, ih]
      exact aux [] p
    have hlt_last : last.1.length < p.length := by
      have aux : ∀ acc xs (pe : List Event × Event), pe ∈ withPrefixAux acc xs →
          pe.1.length < acc.length + xs.length := by
        intro acc xs; induction xs generalizing acc with
        | nil => intro _ h; cases h
        | cons x xs ih =>
          intro pe h
          simp only [withPrefixAux, List.mem_cons] at h
          rcases h with rfl | h'
          · simp
          · have := ih (acc ++ [x]) pe h'; simp at this ⊢; omega
      have := aux [] p last hmem_wp
      simpa using this
    have hle_drop : last.1.length + 1 ≤ (withPrefix p).length := by omega
    dsimp only
    rw [List.drop_append_of_le_length hle_drop, List.any_append]
    have hany_eq : ∀ g : List Event × Event → Bool, g (p, ev) = false →
        [(p, ev)].any g = false := fun g hg => by simp [hg]
    rw [hany_eq _ (by
      cases ev with
      | received r => exact absurd rfl (hnr r)
      | sent _ | closed _ _ | cwndReduced _ | pathMtuReduced _ _
      | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ => rfl), Bool.or_false]

theorem userTimeoutNow_snoc_ne {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hne : ∀ t ms, e ≠ .user t (.setUserTimeout ms)) :
    userTimeoutNow (tr ++ [e]) = userTimeoutNow tr := by
  unfold userTimeoutNow lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
  cases e with
  | user t c =>
    cases c with
    | setUserTimeout ms => exact absurd rfl (hne t ms)
    | _ => rfl
  | _ => rfl

theorem stalledSince_snoc {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M) (y : UInt32) :
    stalledSince a (tr ++ [e]) y =
      match e with
      | .sent x _ =>
        if streamSend a (proj tr) x.seg && occupies x.seg y
        then (stalledSince a tr y).or (some x.t) else stalledSince a tr y
      | .received r _ =>
        let zeroNow :=
          zeroWindowRegime a (proj tr) ||
          zeroWindowRegime a (proj (tr ++ [e]))
        if !outstanding (sndState a (proj (tr ++ [e]))) y then none
        else if (sndState a (proj tr)).una != (sndState a (proj (tr ++ [e]))).una ||
            (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then some r.t
        else stalledSince a tr y
      | _ => if outstanding (sndState a (proj (tr ++ [e]))) y then stalledSince a tr y else none := by
  unfold stalledSince
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e <;> rfl

/-- Any entry that is not `.sent`, not `.received`, and not `.wire (.sent/.received)`
leaves `sndState`, `earliestOutstanding`, `probesAnswered`, and `stalledSince` unchanged. -/
def IsNonWireTxRx {M : Type} (e : Entry M) : Prop :=
  (∀ x m, e ≠ .sent x m) ∧
  (∀ r m, e ≠ .received r m) ∧
  (∀ x, e ≠ .wire (.sent x)) ∧
  (∀ r, e ≠ .wire (.received r))

theorem proj_snoc_nonTxRx_sndState {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : IsNonWireTxRx e) :
    sndState a (proj (tr ++ [e])) = sndState a (proj tr) := by
  rw [TcpLayerTopDataRfc.proj_append]
  cases he : e with
  | sent x m => exact absurd he (h.1 x m)
  | received r m => exact absurd he (h.2.1 r m)
  | wire w =>
    have hpe : proj ([Entry.wire w] : List (Entry M)) = [w] := rfl
    rw [hpe]
    exact sndState_snoc_nonTxRx a (proj tr) w
      (fun x hwx => h.2.2.1 x (he.trans (congrArg Entry.wire hwx)))
      (fun r hwr => h.2.2.2 r (he.trans (congrArg Entry.wire hwr)))
  | user t c =>
    cases c with
    | close =>
      have hpe : proj ([Entry.user t .close] : List (Entry M)) = [.closeRequested t] := rfl
      rw [hpe]
      exact sndState_snoc_nonTxRx a (proj tr) (.closeRequested t) (fun _ h => by cases h) (fun _ h => by cases h)
    | openActive _ _ | openPassive _ | send _ _ | receive _ | abort | status
    | setNagle _ | setCubic _ | setR2 _ | setUserTimeout _ | setKeepAlive _ _
    | setReports _ | setDiffserv _ | setTtl _ | setTimestampOffer _
    | setChallengeLimit _ | setChallengeInterval _ =>
      have hpe : proj ([e] : List (Entry M)) = [] := by rw [he]; rfl
      rw [← he, hpe, List.append_nil]
  | refused _ _ | timerExpired _ | rtt _ _ | rttCleared _ | congestion _ _ | lossDetected _ _
  | report _ _ | negativeAdvice _ | icmp _ _ | sourceSelected _ _ | interfaceMtus _ _
  | memoryLost _ | optionReset _ _ | reclaimed _ =>
    have hpe : proj [e] = [] := by rw [he]; rfl
    rw [← he, hpe, List.append_nil]

theorem proj_snoc_nonTxRx_probesAnswered {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : IsNonWireTxRx e) :
    probesAnswered a (proj (tr ++ [e])) = probesAnswered a (proj tr) := by
  rw [TcpLayerTopDataRfc.proj_append]
  cases he : e with
  | sent x m => exact absurd he (h.1 x m)
  | received r m => exact absurd he (h.2.1 r m)
  | wire w =>
    have hpe : proj ([Entry.wire w] : List (Entry M)) = [w] := rfl
    rw [hpe]
    exact probesAnswered_snoc_nonTxRx a (proj tr) w
      (fun x hwx => h.2.2.1 x (he.trans (congrArg Entry.wire hwx)))
      (fun r hwr => h.2.2.2 r (he.trans (congrArg Entry.wire hwr)))
  | user t c =>
    cases c with
    | close =>
      have hpe : proj ([Entry.user t .close] : List (Entry M)) = [.closeRequested t] := rfl
      rw [hpe]
      exact probesAnswered_snoc_nonTxRx a (proj tr) (.closeRequested t) (fun _ h => by cases h) (fun _ h => by cases h)
    | openActive _ _ | openPassive _ | send _ _ | receive _ | abort | status
    | setNagle _ | setCubic _ | setR2 _ | setUserTimeout _ | setKeepAlive _ _
    | setReports _ | setDiffserv _ | setTtl _ | setTimestampOffer _
    | setChallengeLimit _ | setChallengeInterval _ =>
      have hpe : proj ([e] : List (Entry M)) = [] := by rw [he]; rfl
      rw [← he, hpe, List.append_nil]
  | refused _ _ | timerExpired _ | rtt _ _ | rttCleared _ | congestion _ _ | lossDetected _ _
  | report _ _ | negativeAdvice _ | icmp _ _ | sourceSelected _ _ | interfaceMtus _ _
  | memoryLost _ | optionReset _ _ | reclaimed _ =>
    have hpe : proj [e] = [] := by rw [he]; rfl
    rw [← he, hpe, List.append_nil]

theorem stalledSince_snoc_nonTxRx {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (y : UInt32) (h : IsNonWireTxRx e)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [e]) y = stalledSince a tr y := by
  rw [stalledSince_snoc, proj_snoc_nonTxRx_sndState a tr e h, hout]
  cases e with
  | sent x m => exact absurd rfl (h.1 x m)
  | received r m => exact absurd rfl (h.2.1 r m)
  | _ => simp

/-! ## 2. `userTimeoutExpiredAt` characterization -/

theorem userTimeoutExpiredAt_eq_false_of_none_timeout {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t : Nat)
    (h : userTimeoutNow pre = none) :
    userTimeoutExpiredAt a pre t = false := by
  unfold userTimeoutExpiredAt; rw [h]; simp

theorem userTimeoutExpiredAt_eq_false_of_none_outstanding {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t : Nat)
    (h : earliestOutstanding a (proj pre) = none) :
    userTimeoutExpiredAt a pre t = false := by
  unfold userTimeoutExpiredAt; rw [h]; cases userTimeoutNow pre <;> simp

theorem userTimeoutExpiredAt_eq_false_of_probes_answered {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t : Nat)
    (h : probesAnswered a (proj pre) = true) :
    userTimeoutExpiredAt a pre t = false := by
  unfold userTimeoutExpiredAt; rw [h]; rfl

theorem userTimeoutExpiredAt_eq_false_of_lt {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t ms f : Nat) (y : UInt32)
    (hms : userTimeoutNow pre = some ms)
    (hy : earliestOutstanding a (proj pre) = some y)
    (hf : stalledSince a pre y = some f)
    (hlt : t < f + ms) :
    userTimeoutExpiredAt a pre t = false := by
  unfold userTimeoutExpiredAt
  rw [hms, hy]; dsimp only; rw [hf]
  have hd : decide (f + ms ≤ t) = false := decide_eq_false (by omega)
  simp [hd]

theorem userTimeoutExpiredAt_eq_true_of {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t ms f : Nat) (y : UInt32)
    (hpa : probesAnswered a (proj pre) = false)
    (hms : userTimeoutNow pre = some ms)
    (hy : earliestOutstanding a (proj pre) = some y)
    (hf : stalledSince a pre y = some f)
    (hle : f + ms ≤ t) :
    userTimeoutExpiredAt a pre t = true := by
  unfold userTimeoutExpiredAt
  rw [hpa, hms, hy]; dsimp only; rw [hf]
  simp [hle]

theorem userTimeoutExpiredAt_unpack {M : Type}
    {a : Agreed} {pre : List (Entry M)} {t : Nat}
    (h : userTimeoutExpiredAt a pre t = true) :
    probesAnswered a (proj pre) = false ∧
      ∃ ms y f, userTimeoutNow pre = some ms ∧
        earliestOutstanding a (proj pre) = some y ∧
        stalledSince a pre y = some f ∧ f + ms ≤ t := by
  unfold userTimeoutExpiredAt at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  cases hms : userTimeoutNow pre with
  | none => rw [hms] at h; cases h.2
  | some ms =>
    cases hy : earliestOutstanding a (proj pre) with
    | none => rw [hms, hy] at h; cases h.2
    | some y =>
      have h2 := h.2
      rw [hms, hy] at h2; dsimp only at h2
      cases hf : stalledSince a pre y with
      | none => rw [hf] at h2; cases h2
      | some f =>
        rw [hf] at h2
        simp only [decide_eq_true_eq] at h2
        exact ⟨ms, y, f, rfl, rfl, hf, h2⟩

theorem outstanding_of_earliestOutstanding {a : Agreed} {p : List Event} {y : UInt32}
    (hy : earliestOutstanding a p = some y) :
    outstanding (sndState a p) y = true := by
  unfold earliestOutstanding at hy
  dsimp only at hy
  split at hy
  · rename_i hcond
    obtain rfl := Option.some.inj hy
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    unfold outstanding
    rw [hcond.1, Bool.true_and]
    unfold inRange32
    have hdist : SerialArithmetic.distance SerialArithmetic.tcpBits
        (sndState a p).una.toNat (sndState a p).una.toNat = some 0 := by
      have hlt : (sndState a p).una.toNat < 2 ^ 32 := (sndState a p).una.toNat_lt
      simp [SerialArithmetic.distance, SerialArithmetic.tcpBits, SerialArithmetic.modulus,
        SerialArithmetic.half, SerialArithmetic.Valid]; omega
    rw [hdist]
    simp only [Option.any_some, decide_eq_true_eq]
    by_contra hle
    have h0 : ((sndState a p).nxt - (sndState a p).una).toNat = 0 := by omega
    have hsub0 : (sndState a p).nxt - (sndState a p).una = 0 :=
      UInt32.ext h0
    have heq : (sndState a p).una = (sndState a p).nxt := by
      have := congrArg (· + (sndState a p).una) hsub0
      simpa using this.symm
    exact hcond.2 heq
  · cases hy

theorem userTimeoutExpiredAt_snoc_nonTxRx {M : Type}
    (a : Agreed) (tr : List (Entry M)) (e : Entry M) (t : Nat)
    (h : IsNonWireTxRx e)
    (hne : ∀ t' ms, e ≠ .user t' (.setUserTimeout ms)) :
    userTimeoutExpiredAt a (tr ++ [e]) t = userTimeoutExpiredAt a tr t := by
  unfold userTimeoutExpiredAt
  rw [proj_snoc_nonTxRx_probesAnswered a tr e h, userTimeoutNow_snoc_ne tr e hne]
  have heo : earliestOutstanding a (proj (tr ++ [e])) = earliestOutstanding a (proj tr) := by
    unfold earliestOutstanding
    rw [proj_snoc_nonTxRx_sndState a tr e h]
  rw [heo]
  cases userTimeoutNow tr with
  | none => rfl
  | some ms =>
    cases hy : earliestOutstanding a (proj tr) with
    | none => rfl
    | some y =>
      dsimp only
      rw [stalledSince_snoc_nonTxRx a tr e y h (outstanding_of_earliestOutstanding hy)]

/-! ## 3. `inResponse` append helpers -/

theorem inResponse_append_of_lt {M : Type} (tr es : List (Entry M)) {i k : Nat}
    (hk : k < tr.length) :
    inResponse (tr ++ es) i k = inResponse tr i k := by
  unfold inResponse
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    have := h2 j hj
    rwa [List.getElem?_append_left (by omega)] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    rw [List.getElem?_append_left (by omega)]
    exact h2 j hj

theorem inResponse_append_next {M : Type} (tr : List (Entry M)) (e0 e1 : Entry M) (rest : List (Entry M)) :
    inResponse (tr ++ e0 :: e1 :: rest) tr.length (tr.length + 1) = true :=
  inResponse_next (tr ++ e0 :: e1 :: rest) tr.length

theorem inResponse_append_step2 {M : Type} (tr : List (Entry M)) (e0 e1 e2 : Entry M)
    (rest : List (Entry M)) (h1 : e1.input = false) :
    inResponse (tr ++ e0 :: e1 :: e2 :: rest) tr.length (tr.length + 2) = true := by
  unfold inResponse
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  refine ⟨by omega, fun j hj => ?_⟩
  by_cases hle : j ≤ tr.length
  · exact Or.inl hle
  · right
    have hjeq : j = tr.length + 1 := by omega
    subst hjeq
    have hget : (tr ++ e0 :: e1 :: e2 :: rest)[tr.length + 1]? = some e1 := by
      rw [List.getElem?_append_right (by omega)]
      simp
    rw [hget]
    simp [h1]

/-! ## 4. `UserTimeoutSettled` and `UserTimeoutOk` preservation -/

/-- Settled form of `UserTimeoutOk`: every expired `timerExpired` and every expired
`.wire (.closed _ .timeout)` ALREADY has its closing/report witnesses present in `tr`
(no dangling expired trigger at the tail of `tr`). -/
def UserTimeoutSettled {M : Type} (a : Agreed) (tr : List (Entry M)) : Prop :=
  (∀ i t, tr[i]? = some (.timerExpired t) →
    userTimeoutExpiredAt a (tr.take i) t = true →
    (∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.wire (.closed t' .timeout)) ∧
      ∀ j, i < j → j < k → ∀ x m, tr[j]? ≠ some (.sent x m)) ∧
    (∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.report t' .userTimeout))) ∧
  (∀ i t, tr[i]? = some (.wire (.closed t .timeout)) →
    userTimeoutExpiredAt a (tr.take i) t = true →
    ∃ k t', tr[k]? = some (.report t' .userTimeout) ∧
      (inResponse tr i k = true ∨
        ∃ j te, j < i ∧ tr[j]? = some (.timerExpired te) ∧
          inResponse tr j i = true ∧ inResponse tr j k = true))

theorem userTimeoutOk_of_settled {M : Type} {a : Agreed} {tr : List (Entry M)}
    (h : UserTimeoutSettled a tr) : UserTimeoutOk a tr :=
  ⟨fun i t hi hexp =>
    let ⟨h1, h2⟩ := h.1 i t hi hexp
    ⟨fun _ => h1, fun _ => h2⟩,
   fun i t hi hexp _ => h.2 i t hi hexp⟩

private theorem no_closed_of_not_ended {M : Type} {tr : List (Entry M)}
    (hnot : ended (proj tr) = false) (k t : Nat) (c : CloseCause) :
    tr[k]? ≠ some (.wire (.closed t c)) := by
  intro hget
  have hmem : Entry.wire (.closed t c) ∈ tr := List.mem_of_getElem? hget
  have hmem_p : Event.closed t c ∈ proj tr := by
    unfold proj
    exact List.mem_filterMap.mpr ⟨.wire (.closed t c), hmem, rfl⟩
  obtain ⟨pre, hwp⟩ := mem_withPrefix_snd hmem_p
  have hend : ended (proj tr) = true := by
    unfold ended
    exact List.any_eq_true.mpr ⟨(pre, Event.closed t c), hwp, rfl⟩
  rw [hnot] at hend; cases hend

/-- On any live (`ended = false`) trace, `UserTimeoutOk` upgrades directly to
`UserTimeoutSettled` as long as the last entry is not an expired `timerExpired`. -/
theorem userTimeoutSettled_of_ok_not_ended {M : Type} {a : Agreed} {tr : List (Entry M)}
    (hok : UserTimeoutOk a tr)
    (hnot : ended (proj tr) = false)
    (hlast : ∀ t, tr.getLast? = some (.timerExpired t) →
      userTimeoutExpiredAt a (tr.take (tr.length - 1)) t = false) :
    UserTimeoutSettled a tr := by
  refine ⟨fun i t hi hexp => ?_, fun i t hi _ => absurd hi (no_closed_of_not_ended hnot i t .timeout)⟩
  have hilt : i < tr.length := (List.getElem?_eq_some_iff.1 hi).1
  by_cases hlt1 : i + 1 < tr.length
  · have ⟨h1, _⟩ := hok.1 i t hi hexp
    obtain ⟨k, t', _, hk, _⟩ := h1 hlt1
    exact absurd hk (no_closed_of_not_ended hnot k t' .timeout)
  · have hieq : i = tr.length - 1 := by omega
    have hgl : tr.getLast? = some (.timerExpired t) := by
      rw [List.getLast?_eq_getElem?, ← hieq]; exact hi
    have hf := hlast t hgl
    rw [← hieq] at hf
    rw [hf] at hexp; cases hexp

/-- Helper lifting existing witnesses from `tr` into `tr ++ es`. -/
private theorem lift_old_settled {M : Type} {a : Agreed} {tr es : List (Entry M)}
    (h : UserTimeoutSettled a tr) :
    (∀ i t, i < tr.length → (tr ++ es)[i]? = some (.timerExpired t) →
      userTimeoutExpiredAt a ((tr ++ es).take i) t = true →
      (∃ k t', inResponse (tr ++ es) i k = true ∧ (tr ++ es)[k]? = some (.wire (.closed t' .timeout)) ∧
        ∀ j, i < j → j < k → ∀ x m, (tr ++ es)[j]? ≠ some (.sent x m)) ∧
      (∃ k t', inResponse (tr ++ es) i k = true ∧ (tr ++ es)[k]? = some (.report t' .userTimeout))) ∧
    (∀ i t, i < tr.length → (tr ++ es)[i]? = some (.wire (.closed t .timeout)) →
      userTimeoutExpiredAt a ((tr ++ es).take i) t = true →
      ∃ k t', (tr ++ es)[k]? = some (.report t' .userTimeout) ∧
        (inResponse (tr ++ es) i k = true ∨
          ∃ j te, j < i ∧ (tr ++ es)[j]? = some (.timerExpired te) ∧
            inResponse (tr ++ es) j i = true ∧ inResponse (tr ++ es) j k = true)) := by
  refine ⟨fun i t hi hget hexp => ?_, fun i t hi hget hexp => ?_⟩
  · rw [List.getElem?_append_left hi] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at hexp
    obtain ⟨⟨k1, t1, hir1, hk1, hns⟩, ⟨k2, t2, hir2, hk2⟩⟩ := h.1 i t hget hexp
    have hk1_lt : k1 < tr.length := (List.getElem?_eq_some_iff.1 hk1).1
    have hk2_lt : k2 < tr.length := (List.getElem?_eq_some_iff.1 hk2).1
    refine ⟨⟨k1, t1, ?_, ?_, ?_⟩, ⟨k2, t2, ?_, ?_⟩⟩
    · rw [inResponse_append_of_lt tr es hk1_lt]; exact hir1
    · rw [List.getElem?_append_left hk1_lt]; exact hk1
    · intro j hj1 hj2 x m
      rw [List.getElem?_append_left (by omega)]
      exact hns j hj1 hj2 x m
    · rw [inResponse_append_of_lt tr es hk2_lt]; exact hir2
    · rw [List.getElem?_append_left hk2_lt]; exact hk2
  · rw [List.getElem?_append_left hi] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at hexp
    obtain ⟨k, t', hk, hor⟩ := h.2 i t hget hexp
    have hk_lt : k < tr.length := (List.getElem?_eq_some_iff.1 hk).1
    refine ⟨k, t', by rw [List.getElem?_append_left hk_lt]; exact hk, ?_⟩
    rcases hor with hir | ⟨j, te, hji, hj, hir1, hir2⟩
    · exact Or.inl (by rw [inResponse_append_of_lt tr es hk_lt]; exact hir)
    · exact Or.inr ⟨j, te, hji, by rw [List.getElem?_append_left (by omega)]; exact hj,
        by rw [inResponse_append_of_lt tr es hi]; exact hir1,
        by rw [inResponse_append_of_lt tr es hk_lt]; exact hir2⟩

theorem userTimeoutSettled_snoc_nonTrigger {M : Type} {a : Agreed} {tr : List (Entry M)}
    (e : Entry M)
    (h : UserTimeoutSettled a tr)
    (hnt : ∀ t, e ≠ .timerExpired t)
    (hnc : ∀ t, e ≠ .wire (.closed t .timeout)) :
    UserTimeoutSettled a (tr ++ [e]) := by
  have hold := lift_old_settled (es := [e]) h
  refine ⟨fun i t hget hexp => ?_, fun i t hget hexp => ?_⟩
  · have hilt : i < tr.length := by
      have hlen : i < (tr ++ [e]).length := (List.getElem?_eq_some_iff.1 hget).1
      by_cases hlt : i < tr.length
      · exact hlt
      · have hieq : i = tr.length := by simp at hlen; omega
        subst hieq; simp at hget; exact absurd hget (hnt t)
    exact hold.1 i t hilt hget hexp
  · have hilt : i < tr.length := by
      have hlen : i < (tr ++ [e]).length := (List.getElem?_eq_some_iff.1 hget).1
      by_cases hlt : i < tr.length
      · exact hlt
      · have hieq : i = tr.length := by simp at hlen; omega
        subst hieq; simp at hget; exact absurd hget (hnc t)
    exact hold.2 i t hilt hget hexp

theorem userTimeoutSettled_snoc_timer_not_expired {M : Type} {a : Agreed} {tr : List (Entry M)}
    (t : Nat)
    (h : UserTimeoutSettled a tr)
    (hnot : userTimeoutExpiredAt a tr t = false) :
    UserTimeoutSettled a (tr ++ [Entry.timerExpired t]) := by
  let es : List (Entry M) := [Entry.timerExpired t]
  have hold := lift_old_settled (es := es) h
  refine ⟨fun i t' hget hexp => ?_, fun i t' hget hexp => ?_⟩
  · by_cases hlt : i < tr.length
    · exact hold.1 i t' hlt hget hexp
    · have hlen : i < (tr ++ es).length := (List.getElem?_eq_some_iff.1 hget).1
      have hieq : i = tr.length := by simp [es] at hlen; omega
      subst hieq
      simp only [es, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Entry.timerExpired.injEq] at hget
      subst hget
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hnot] at hexp
      cases hexp
  · have hilt : i < tr.length := by
      have hlen : i < (tr ++ es).length := (List.getElem?_eq_some_iff.1 hget).1
      by_cases hlt : i < tr.length
      · exact hlt
      · have hieq : i = tr.length := by simp [es] at hlen; omega
        subst hieq; simp [es] at hget
    exact hold.2 i t' hilt hget hexp

theorem userTimeoutSettled_snoc_nonUserTimeout_close {M : Type} {a : Agreed} {tr : List (Entry M)}
    (t : Nat)
    (h : UserTimeoutSettled a tr)
    (hnot : userTimeoutExpiredAt a tr t = false) :
    UserTimeoutSettled a (tr ++ [Entry.wire (.closed t .timeout)]) := by
  let es : List (Entry M) := [Entry.wire (.closed t .timeout)]
  have hold := lift_old_settled (es := es) h
  refine ⟨fun i t' hget hexp => ?_, fun i t' hget hexp => ?_⟩
  · have hilt : i < tr.length := by
      have hlen : i < (tr ++ es).length := (List.getElem?_eq_some_iff.1 hget).1
      by_cases hlt : i < tr.length
      · exact hlt
      · have hieq : i = tr.length := by simp [es] at hlen; omega
        subst hieq; simp [es] at hget
    exact hold.1 i t' hilt hget hexp
  · by_cases hlt : i < tr.length
    · exact hold.2 i t' hlt hget hexp
    · have hlen : i < (tr ++ es).length := (List.getElem?_eq_some_iff.1 hget).1
      have hieq : i = tr.length := by simp [es] at hlen; omega
      subst hieq
      simp only [es, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hget
      obtain ⟨rfl, _⟩ := hget
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hnot] at hexp
      cases hexp

theorem userTimeoutSettled_append_idle_close {M : Type} {a : Agreed} {tr : List (Entry M)}
    (t : Nat)
    (h : UserTimeoutSettled a tr) :
    UserTimeoutSettled a (tr ++ [Entry.wire (.closed t .timeout), .report t .userTimeout]) := by
  let es : List (Entry M) := [Entry.wire (.closed t .timeout), .report t .userTimeout]
  have hold := lift_old_settled (es := es) h
  refine ⟨fun i t' hget hexp => ?_, fun i t' hget hexp => ?_⟩
  · have hilt : i < tr.length := by
      have hlen : i < (tr ++ es).length := (List.getElem?_eq_some_iff.1 hget).1
      by_cases hlt : i < tr.length
      · exact hlt
      · have hcases : i = tr.length ∨ i = tr.length + 1 := by simp [es] at hlen; omega
        rcases hcases with rfl | rfl
        · simp [es] at hget
        · rw [List.getElem?_append_right (by omega)] at hget; simp [es] at hget
    exact hold.1 i t' hilt hget hexp
  · by_cases hlt : i < tr.length
    · exact hold.2 i t' hlt hget hexp
    · have hlen : i < (tr ++ es).length := (List.getElem?_eq_some_iff.1 hget).1
      have hcases : i = tr.length ∨ i = tr.length + 1 := by simp [es] at hlen; omega
      rcases hcases with rfl | rfl
      · refine ⟨tr.length + 1, t, ?_, Or.inl (inResponse_append_next tr _ _ [])⟩
        rw [List.getElem?_append_right (by omega)]; simp [es]
      · rw [List.getElem?_append_right (by omega)] at hget; simp [es] at hget

theorem userTimeoutSettled_append_timer_close {M : Type} {a : Agreed} {tr : List (Entry M)}
    (t : Nat)
    (h : UserTimeoutSettled a tr) :
    UserTimeoutSettled a
      (tr ++ [Entry.timerExpired t, .wire (.closed t .timeout), .report t .userTimeout]) := by
  let es : List (Entry M) := [Entry.timerExpired t, .wire (.closed t .timeout), .report t .userTimeout]
  have hold := lift_old_settled (es := es) h
  refine ⟨fun i t' hget hexp => ?_, fun i t' hget hexp => ?_⟩
  · by_cases hlt : i < tr.length
    · exact hold.1 i t' hlt hget hexp
    · have hlen : i < (tr ++ es).length := (List.getElem?_eq_some_iff.1 hget).1
      have hcases : i = tr.length ∨ i = tr.length + 1 ∨ i = tr.length + 2 := by simp [es] at hlen; omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨⟨tr.length + 1, t, inResponse_append_next tr _ _ _, ?_, fun j hj1 hj2 => by omega⟩,
          ⟨tr.length + 2, t, inResponse_append_step2 tr _ _ _ [] rfl, ?_⟩⟩
        · rw [List.getElem?_append_right (by omega)]; simp [es]
        · rw [List.getElem?_append_right (by omega)]; simp [es]
      · rw [List.getElem?_append_right (by omega)] at hget; simp [es] at hget
      · rw [List.getElem?_append_right (by omega)] at hget; simp [es] at hget
  · by_cases hlt : i < tr.length
    · exact hold.2 i t' hlt hget hexp
    · have hlen : i < (tr ++ es).length := (List.getElem?_eq_some_iff.1 hget).1
      have hcases : i = tr.length ∨ i = tr.length + 1 ∨ i = tr.length + 2 := by simp [es] at hlen; omega
      rcases hcases with rfl | rfl | rfl
      · simp [es] at hget
      · refine ⟨tr.length + 2, t, ?_, Or.inl (inResponse_next (tr ++ es) (tr.length + 1))⟩
        rw [List.getElem?_append_right (by omega)]; simp [es]
      · rw [List.getElem?_append_right (by omega)] at hget; simp [es] at hget

/-! ## 5. `TimeoutCloseOk` & `ReportSoundOk` user-timeout preservation -/

theorem timeoutCloseOk_append_no_timeout_close {M : Type}
    {cfg : EndpointConfig} {a : Agreed} {tr es : List (Entry M)}
    (hok : TimeoutCloseOk cfg a tr)
    (hno : ∀ e ∈ es, ∀ t c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t c)) :
    TimeoutCloseOk cfg a (tr ++ es) := by
  intro i t c hc hget
  have hilt : i < tr.length := by
    by_cases hlt : i < tr.length
    · exact hlt
    · rw [List.getElem?_append_right (Nat.not_lt.mp hlt)] at hget
      exact absurd rfl (hno _ (List.mem_of_getElem? hget) t c hc)
  rw [List.getElem?_append_left hilt] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
  rcases hok i t c hc hget with ⟨j, te, y, r2, hir, hj, hrest⟩ | h2 | h3
  · have hjlt : j < i := lt_of_inResponse hir
    left
    refine ⟨j, te, y, r2, by rw [inResponse_append_of_lt tr es hilt]; exact hir,
      by rw [List.getElem?_append_left (by omega)]; exact hj, ?_⟩
    rw [List.take_append_of_le_length (by omega)]
    exact hrest
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

theorem timeoutCloseOk_append_userTimeout {M : Type}
    {cfg : EndpointConfig} {a : Agreed} {tr rest : List (Entry M)} {t : Nat}
    (hok : TimeoutCloseOk cfg a tr)
    (hexp : userTimeoutExpiredAt a tr t = true)
    (hno : ∀ e ∈ rest, ∀ t' c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t' c)) :
    TimeoutCloseOk cfg a (tr ++ Entry.wire (.closed t .timeout) :: rest) := by
  intro i t' c hc hget
  by_cases hilt : i < tr.length
  · rw [List.getElem?_append_left hilt] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
    rcases hok i t' c hc hget with ⟨j, te, y, r2, hir, hj, hrest⟩ | h2 | h3
    · have hjlt : j < i := lt_of_inResponse hir
      left
      refine ⟨j, te, y, r2, by rw [inResponse_append_of_lt tr _ hilt]; exact hir,
        by rw [List.getElem?_append_left (by omega)]; exact hj, ?_⟩
      rw [List.take_append_of_le_length (by omega)]
      exact hrest
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · by_cases hieq : i = tr.length
    · subst hieq
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact Or.inr (Or.inl ⟨rfl, userTimeoutExpiredAt_unpack hexp⟩)
    · have hgt : tr.length < i := by omega
      rw [List.getElem?_append_right (by omega)] at hget
      have hsub : i - tr.length = (i - tr.length - 1) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ] at hget
      exact absurd rfl (hno _ (List.mem_of_getElem? hget) t' c hc)

/-- Soundness witness for `.report t .userTimeout` at index `tr.length + 1` in
`tr ++ [.wire (.closed t .timeout), .report t .userTimeout]`. -/
theorem reportSound_userTimeout_after_close {M : Type}
    {a : Agreed} {tr : List (Entry M)} {t : Nat}
    (hexp : userTimeoutExpiredAt a tr t = true) :
    let tr' : List (Entry M) := tr ++ [Entry.wire (.closed t .timeout), .report t .userTimeout]
    ∃ j tc, inResponse tr' j (tr.length + 1) = true ∧
      tr'[j]? = some (.wire (.closed tc .timeout)) ∧
      userTimeoutExpiredAt a (tr'.take j) tc = true := by
  refine ⟨tr.length, t, inResponse_append_next tr _ _ [], ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]; exact hexp

/-- Soundness witness for `.report t .userTimeout` at index `tr.length + 2` in
`tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .userTimeout]`. -/
theorem reportSound_userTimeout_after_timer {M : Type}
    {a : Agreed} {tr : List (Entry M)} {t : Nat}
    (hexp : userTimeoutExpiredAt a tr t = true) :
    let tr' : List (Entry M) := tr ++ [Entry.timerExpired t, .wire (.closed t .timeout), .report t .userTimeout]
    ∃ j te, inResponse tr' j (tr.length + 2) = true ∧
      tr'[j]? = some (.timerExpired te) ∧
      userTimeoutExpiredAt a (tr'.take j) te = true := by
  refine ⟨tr.length, t, inResponse_append_step2 tr _ _ _ [] rfl, ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]; exact hexp

/-! ## 6. Combined idle-timeout user-timeout package -/

/-- Master isolated package for an idle-timer user-timeout close appending
`[.wire (.closed t .timeout), .report t .userTimeout]`: bundles `userTimeoutExpiredAt = true`,
`TimeoutCloseOk`, `UserTimeoutSettled`/`UserTimeoutOk`, and the `.userTimeout`
`ReportSoundOk` witness. -/
theorem idle_userTimeout_package {M : Type}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)}
    {t ms f : Nat} {y : UInt32}
    (htc : TimeoutCloseOk cfg a tr)
    (hut : UserTimeoutSettled a tr)
    (hpa : probesAnswered a (proj tr) = false)
    (hms : userTimeoutNow tr = some ms)
    (hy : earliestOutstanding a (proj tr) = some y)
    (hf : stalledSince a tr y = some f)
    (hle : f + ms ≤ t) :
    let tr' : List (Entry M) := tr ++ [Entry.wire (.closed t .timeout), .report t .userTimeout]
    userTimeoutExpiredAt a tr t = true ∧
      TimeoutCloseOk cfg a tr' ∧
      UserTimeoutSettled a tr' ∧
      UserTimeoutOk a tr' ∧
      (∃ j tc, inResponse tr' j (tr.length + 1) = true ∧
        tr'[j]? = some (.wire (.closed tc .timeout)) ∧
        userTimeoutExpiredAt a (tr'.take j) tc = true) := by
  have hexp : userTimeoutExpiredAt a tr t = true :=
    userTimeoutExpiredAt_eq_true_of a tr t ms f y hpa hms hy hf hle
  have hut' : UserTimeoutSettled a (tr ++ [Entry.wire (.closed t .timeout), .report t .userTimeout]) :=
    userTimeoutSettled_append_idle_close t hut
  refine ⟨hexp,
    timeoutCloseOk_append_userTimeout htc hexp (fun e he _ _ _ => by simp at he; subst he; intro h; cases h),
    hut', userTimeoutOk_of_settled hut',
    reportSound_userTimeout_after_close hexp⟩

#print axioms userTimeoutExpiredAt_snoc_nonTxRx
#print axioms userTimeoutSettled_of_ok_not_ended
#print axioms userTimeoutSettled_snoc_nonTrigger
#print axioms userTimeoutSettled_snoc_timer_not_expired
#print axioms userTimeoutSettled_snoc_nonUserTimeout_close
#print axioms userTimeoutSettled_append_idle_close
#print axioms userTimeoutSettled_append_timer_close
#print axioms timeoutCloseOk_append_userTimeout
#print axioms idle_userTimeout_package

end TcpLayerTopTimersUserTimeout
