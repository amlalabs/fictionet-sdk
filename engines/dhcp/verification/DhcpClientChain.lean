import DhcpEngineSpec

/-! # At most two timer steps in a row

The Rust pump runs at most three rounds of `fire`. That is the whole
`ClientPump` only if no three timer steps can follow one another at one
clock reading. `no_three_timers`: they cannot, when every retransmission
delay is positive (`BackoffSound`, RFC 2131 section 4.1). A timer step
leaves no timer due (`after_timer`), except that taking the remembered
lease when a reboot gives up (RFC 2131 section 3.2) can leave T1 or T2
due; and after T1 or T2 no timer is due (`after_renewal`). -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace DhcpClient

open DhcpEngineSpec

variable {c : ClientConfig} {r : Entropy}

/-- No timer is due: every condition `timerKind` tests is false. -/
theorem timerKind_none {b : ClientState}
    (h1 : b.lease.any (fun l => reached b.now l.expires) = false)
    (h2 : b.candidate.any (fun x => reached b.now x.lease.expires) = false)
    (h3 : ((b.phase == .bound || b.phase == .renewing) &&
      b.lease.any (fun l => reached b.now l.t2)) = false)
    (h4 : (b.phase == .bound && b.lease.any (fun l => reached b.now l.t1)) = false)
    (h5 : (b.phase == .informing && decide (b.startedAt + 60000 ≤ b.now)) = false)
    (h6 : (b.phase == .selecting && !b.offers.isEmpty && reached b.now b.chooseAt) = false)
    (h7 : reached b.now b.nextAt = false) : timerKind c b = none := by
  unfold timerKind
  simp only [h1, h2, h3, h4, h7, Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h5
  simp only [Bool.and_eq_false_iff] at h6
  split_ifs <;> first | (simp_all; done) | (simp_all; omega)

@[simp] theorem reached_none (now : Nat) : reached now none = false := rfl

/-- A delay from now is not reached now. -/
theorem not_reached_after (now d : Nat) (hd : 0 < d) : reached now (some (now + d)) = false := by
  simp [reached]; omega

/-- What a due timer other than expiry, T1 and T2 says about the state:
no lease or candidate expiry, no T2 or T1 due. -/
theorem early_false {a : ClientState} {k : TimerKind} (hk : timerKind c a = some k)
    (hne : k ≠ .expire ∧ k ≠ .candidateExpire ∧ k ≠ .rebind ∧ k ≠ .renew) :
    a.lease.any (fun l => reached a.now l.expires) = false ∧
    a.candidate.any (fun x => reached a.now x.lease.expires) = false ∧
    ((a.phase == .bound || a.phase == .renewing) &&
      a.lease.any (fun l => reached a.now l.t2)) = false ∧
    (a.phase == .bound && a.lease.any (fun l => reached a.now l.t1)) = false := by
  obtain ⟨n1, n2, n3, n4⟩ := hne
  unfold timerKind at hk
  have e1 : a.lease.any (fun l => reached a.now l.expires) = false := by
    cases hc : a.lease.any (fun l => reached a.now l.expires)
    · rfl
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hk; exact absurd hk.symm n1
  have e2 : a.candidate.any (fun x => reached a.now x.lease.expires) = false := by
    cases hc : a.candidate.any (fun x => reached a.now x.lease.expires)
    · rfl
    · simp only [e1, hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hk
      exact absurd hk.symm n2
  have e3 : ((a.phase == .bound || a.phase == .renewing) &&
      a.lease.any (fun l => reached a.now l.t2)) = false := by
    cases hc : ((a.phase == .bound || a.phase == .renewing) &&
      a.lease.any (fun l => reached a.now l.t2))
    · rfl
    · simp only [e1, e2, hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hk
      exact absurd hk.symm n3
  refine ⟨e1, e2, e3, ?_⟩
  cases hc : (a.phase == .bound && a.lease.any (fun l => reached a.now l.t1))
  · rfl
  · simp only [e1, e2, e3, hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hk
    exact absurd hk.symm n4

/-- A due timer of a kind `timerKind` reaches only past the candidate test
leaves no candidate. -/
theorem candidate_none_of_due {a : ClientState} {k : TimerKind} (hk : timerKind c a = some k)
    (hne : k = .choose ∨ k = .start ∨ k = .retry ∨ (k = .giveUp ∧ a.phase ≠ .informing)) :
    a.candidate = none := by
  cases hc : a.candidate with
  | none => rfl
  | some x =>
    exfalso
    unfold timerKind at hk
    simp only [hc, Option.isSome_some, ↓reduceIte] at hk
    rcases hne with rfl | rfl | rfl | ⟨rfl, hp⟩ <;> split_ifs at hk <;> simp_all

/-- T1 is due only while BOUND. -/
theorem bound_of_renew {a : ClientState} (hk : timerKind c a = some .renew) :
    a.phase = .bound := by
  simp only [timerKind, ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false,
    or_false, false_or] at hk
  simp_all

/-- The choice is due only while SELECTING. -/
theorem selecting_of_choose {a : ClientState} (hk : timerKind c a = some .choose) :
    a.phase = .selecting := by
  simp only [timerKind, ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false,
    or_false, false_or] at hk
  simp_all

variable (hpos : ∀ k w, 0 < c.retry k w)
include hpos

/-- A retry scheduled now is not reached now. -/
theorem retry_not_reached (s : ClientState) :
    reached (scheduleRetry c r s).now (scheduleRetry c r s).nextAt = false :=
  not_reached_after _ _ (hpos _ _)

omit hpos in
/-- A renewal retry is not reached now. -/
theorem renewal_not_reached (s : ClientState) (t : Option Nat) :
    reached (scheduleRenewal s t).now (scheduleRenewal s t).nextAt = false := by
  cases t with
  | none => rfl
  | some t => simp [scheduleRenewal, reached]

/-- After `retryClient`, no retransmission is due now. -/
theorem retry_after (s : ClientState) :
    reached (retryClient c r s).now (retryClient c r s).nextAt = false ∧
      (retryClient c r s).lease = s.lease ∧ (retryClient c r s).candidate = s.candidate ∧
      (retryClient c r s).phase = s.phase ∧ (retryClient c r s).now = s.now ∧
      (retryClient c r s).startedAt = s.startedAt ∧ (retryClient c r s).offers = s.offers ∧
      (retryClient c r s).chooseAt = s.chooseAt := by
  unfold retryClient
  dsimp only
  split
  all_goals refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals first
    | exact retry_not_reached hpos _
    | exact renewal_not_reached _ _
    | (simp [reached] <;> omega)
    | rfl

omit hpos in
/-- What a due retransmission or start says about the state: no lease
or candidate expiry, no T1 or T2, no INFORM timeout, no candidate, no
choice due. -/
theorem due_late {a : ClientState} {k : TimerKind} (hk : timerKind c a = some k)
    (hk2 : k = .retry ∨ k = .start ∨ k = .choose) :
    a.lease.any (fun l => reached a.now l.expires) = false ∧
    a.candidate = none ∧
    ((a.phase == .bound || a.phase == .renewing) &&
      a.lease.any (fun l => reached a.now l.t2)) = false ∧
    (a.phase == .bound && a.lease.any (fun l => reached a.now l.t1)) = false ∧
    (a.phase == .informing && decide (a.startedAt + 60000 ≤ a.now)) = false ∧
    (k ≠ .choose → (a.phase == .selecting && !a.offers.isEmpty && reached a.now a.chooseAt) = false) := by
  have hne : k ≠ .expire ∧ k ≠ .candidateExpire ∧ k ≠ .rebind ∧ k ≠ .renew := by
    rcases hk2 with rfl | rfl | rfl <;> decide
  obtain ⟨e1, -, e3, e4⟩ := early_false hk hne
  have hc := candidate_none_of_due hk (by rcases hk2 with rfl | rfl | rfl <;> simp)
  refine ⟨e1, hc, e3, e4, ?_, ?_⟩
  · rcases hk2 with rfl | rfl | rfl <;>
    · simp only [timerKind, ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false,
        or_false, false_or] at hk
      simp_all
  · intro hch
    rcases hk2 with rfl | rfl | rfl
    · simp only [timerKind, ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false,
        or_false, false_or] at hk
      simp_all
    · simp only [timerKind, ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false,
        or_false, false_or] at hk
      simp_all
    · exact absurd rfl hch

omit hpos in
/-- After a restart no timer is due. -/
theorem restart_quiet (s : ClientState) (d : Nat) : timerKind c (restartClient r s d) = none := by
  apply timerKind_none
  all_goals simp only [restartClient]
  all_goals first | rfl | (simp [reached] <;> omega)

omit hpos in
/-- A due T1 or T2 says the lease and the candidate have not expired. -/
theorem early_renewal {a : ClientState} {k : TimerKind} (hk : timerKind c a = some k)
    (hk2 : k = .renew ∨ k = .rebind) :
    a.lease.any (fun l => reached a.now l.expires) = false ∧
    a.candidate.any (fun x => reached a.now x.lease.expires) = false ∧
    (k = .renew → ((a.phase == .bound || a.phase == .renewing) &&
      a.lease.any (fun l => reached a.now l.t2)) = false) := by
  rcases hk2 with rfl | rfl <;>
  · simp only [timerKind, ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false,
      or_false, false_or] at hk
    simp_all

omit hpos in
/-- After T1 no timer is due: RENEWING, T2 not reached (it would have
come first), the next retry at least a minute away. -/
theorem renew_quiet {a : ClientState} {l : Lease} (hk : timerKind c a = some .renew) :
    timerKind c (beginRenewal c r a l false) = none := by
  have hp := bound_of_renew hk
  obtain ⟨e1, e2, e3⟩ := early_renewal hk (Or.inl rfl)
  have e3 := e3 rfl
  clear hk
  apply timerKind_none
  all_goals simp only [beginRenewal, newTransaction, emitClient, scheduleRenewal]
  all_goals first
    | exact renewal_not_reached _ _
    | (simp [reached] <;> omega)
    | (simp_all; done)

omit hpos in
/-- After T2 no timer is due: REBINDING, expiry not reached (it would
have come first), the next retry at least a minute away. -/
theorem rebind_quiet {a : ClientState} {l : Lease} (hk : timerKind c a = some .rebind) :
    timerKind c (beginRenewal c r a l true) = none := by
  obtain ⟨e1, e2, -⟩ := early_renewal hk (Or.inr rfl)
  clear hk
  apply timerKind_none
  all_goals simp only [beginRenewal, newTransaction, emitClient, scheduleRenewal]
  all_goals first
    | exact renewal_not_reached _ _
    | (simp [reached] <;> omega)
    | (simp_all; done)

/-- A timer step leaves no timer due, except T1 or T2 of a remembered
lease taken when a reboot gives up. -/
theorem after_timer {a b : ClientState} (h : ClientTimer c r a b) :
    timerKind c b = none ∨ timerKind c b = some .renew ∨ timerKind c b = some .rebind := by
  cases h
  case expire l hk hl => exact Or.inl (restart_quiet _ 0)
  case candidateExpire hk => exact Or.inl (restart_quiet a 0)
  case renew l hk hl => exact Or.inl (renew_quiet hk)
  case rebind l hk hl => exact Or.inl (rebind_quiet hk)
  case choose o hk hm hs hacc hroom =>
    left
    obtain ⟨e1, hc, e3, e4, e5, -⟩ := due_late hk (Or.inr (Or.inr rfl))
    clear hk
    apply timerKind_none
    all_goals simp only [chooseOffer, emitClient, scheduleRetry]
    all_goals first
      | exact not_reached_after _ _ (hpos _ _)
      | (simp_all; done)
  case rejectOffers hk hrej hroom =>
    left
    obtain ⟨e1, hc, e3, e4, e5, -⟩ := due_late hk (Or.inr (Or.inr rfl))
    obtain ⟨n7, hl, hcd, hph, hnow, hst, hof, hch⟩ :=
      retry_after (r := r) hpos { a with offers := [], chooseAt := none }
    clear hk
    apply timerKind_none
    all_goals simp only [hl, hcd, hph, hnow, hst, hof, hch]
    all_goals first
      | exact n7
      | (simp_all; done)
  case start hk hroom =>
    left
    obtain ⟨e1, hc, e3, e4, e5, e6⟩ := due_late hk (Or.inr (Or.inl rfl))
    have e6 := e6 (by decide)
    clear hk
    unfold startClient
    dsimp only
    split
    all_goals
      apply timerKind_none
      all_goals simp only [newTransaction, emitClient, scheduleRetry]
      all_goals first
        | exact not_reached_after _ _ (hpos _ _)
        | (simp_all; done)
  case retry hk hroom =>
    left
    obtain ⟨e1, hc, e3, e4, e5, e6⟩ := due_late hk (Or.inl rfl)
    have e6 := e6 (by decide)
    obtain ⟨n7, hl, hcd, hph, hnow, hst, hof, hch⟩ := retry_after (r := r) hpos a
    clear hk
    apply timerKind_none
    all_goals simp only [hl, hcd, hph, hnow, hst, hof, hch]
    all_goals first
      | exact n7
      | (simp_all; done)
  case giveUp hk hroom =>
    obtain ⟨e1, e2, e3, e4⟩ := early_false hk (by decide)
    unfold giveUpClient
    split
    · left
      apply timerKind_none
      all_goals simp_all [reached]
    · rename_i hni
      have hcn := candidate_none_of_due hk (Or.inr (Or.inr (Or.inr ⟨rfl, by simpa using hni⟩)))
      clear hk
      split
      · rename_i l _ hrem
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨⟨-, hexp⟩, -⟩ := hcond
          cases h2 : reached a.now l.t2 <;> cases h1 : reached a.now l.t1 <;>
            simp [timerKind, hexp, hcn, h1, h2, reached_none]
        · exact Or.inl (restart_quiet _ 0)
      · exact Or.inl (restart_quiet _ 0)

omit hpos in
/-- A timer step needs a due timer. -/
theorem timer_due {a b : ClientState} (h : ClientTimer c r a b) : timerKind c a ≠ none := by
  cases h <;> simp_all

omit hpos in
/-- After T1 or T2 no timer is due. -/
theorem after_renewal {a b : ClientState} (h : ClientTimer c r a b)
    (hk : timerKind c a = some .renew ∨ timerKind c a = some .rebind) :
    timerKind c b = none := by
  cases h
  case renew l hk1 hl => exact renew_quiet hk1
  case rebind l hk1 hl => exact rebind_quiet hk1
  case expire l hk1 _ => rcases hk with hk | hk <;> rw [hk] at hk1 <;> cases hk1
  case candidateExpire hk1 => rcases hk with hk | hk <;> rw [hk] at hk1 <;> cases hk1
  case choose o hk1 _ _ _ _ => rcases hk with hk | hk <;> rw [hk] at hk1 <;> cases hk1
  case rejectOffers hk1 _ _ => rcases hk with hk | hk <;> rw [hk] at hk1 <;> cases hk1
  case start hk1 _ => rcases hk with hk | hk <;> rw [hk] at hk1 <;> cases hk1
  case retry hk1 _ => rcases hk with hk | hk <;> rw [hk] at hk1 <;> cases hk1
  case giveUp hk1 _ => rcases hk with hk | hk <;> rw [hk] at hk1 <;> cases hk1

/-- No three timer steps follow one another at one clock reading, so the
Rust's three rounds of `fire` always end the pump. -/
theorem no_three_timers {a b d e : ClientState} (h1 : ClientTimer c r a b)
    (h2 : ClientTimer c r b d) (h3 : ClientTimer c r d e) : False := by
  rcases after_timer hpos h1 with hb | hb | hb
  · exact timer_due h2 hb
  · exact timer_due h3 (after_renewal h2 (Or.inl hb))
  · exact timer_due h3 (after_renewal h2 (Or.inr hb))

end DhcpClient

#print axioms DhcpClient.after_timer
#print axioms DhcpClient.no_three_timers
