import TcpProtoSpec.Endpoint
import RfcFormTcpHost
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersUserTimeout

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

#print axioms userTimeoutSettled_of_ok_not_ended
#print axioms userTimeoutSettled_snoc_nonTrigger
#print axioms userTimeoutSettled_snoc_timer_not_expired
#print axioms userTimeoutSettled_snoc_nonUserTimeout_close
#print axioms userTimeoutSettled_append_idle_close
#print axioms userTimeoutSettled_append_timer_close
#print axioms idle_userTimeout_package

end TcpLayerTopTimersUserTimeout
