import DhcpClientProofs

/-!
# Client liveness over infinite runs

RFC 2131 promises the client acts on its own timers: it retransmits an
unanswered request (§4.1), renews at T1 and rebinds at T2 (§4.4.5), stops
using an address when its lease expires (§3.7, §4.4.5), and restarts after a
DHCPNAK, an address conflict or an expired lease (§3.1, §3.2, §4.4.5). The
rules of `DhcpBehavior` state the first four as deadlines on the next event
(`ClientDeadlineMust`, `ClientRetryDeadlineMust`); over a finite run they
only bound when events may come. Over an infinite run whose clock advances
(`TimeAdvances`: the client's timers fire, the fairness the RFC assumes),
they force the action. The restart has no deadline in the RFC, so it is the
rule `ClientRestartMust` over infinite runs.

* `bound_renews_by_t1`: a BOUND client renews by T1, sending its DHCPREQUEST
  to the leasing server, unless the lease ends first.
* `renewing_rebinds_by_t2`: a RENEWING client rebinds by T2, broadcasting
  its DHCPREQUEST, unless a DHCPACK renews it or the lease ends first.
* `use_stops_by_expiry`: a client stops using a lease by its expiry, and a
  step at or after the expiry is the expiry itself.
* `retransmits_by_deadline`: an outstanding request is retransmitted by its
  backoff deadline unless an answer, a restart or a change of state comes
  first.
* `restart_sends_discover`: after falling back to INIT the client sends a
  DHCPDISCOVER again.

`DhcpLiveRun` gives an infinite run that meets every rule, whose clock
advances, and in which the premise of each theorem holds.
-/

namespace Dhcp

/-- The fairness the RFC assumes for timers: the client's clock advances
without bound along the run, so every timer it sets comes due. -/
def TimeAdvances (run : Nat → ClientRunStep) : Prop :=
  ∀ T, ∃ i, T ≤ (run i).e.time

section Facts

variable {htype : UInt8} {hw : Bytes} {known : Option IPv4} {src : RandomSource}
  {pol : Backoff} {xidOf : UInt32 → UInt32} {run : Nat → ClientRunStep}

theorem range_map_length (run : Nat → ClientRunStep) (n : Nat) :
    ((List.range n).map run).length = n := by simp

theorem range_map_get (run : Nat → ClientRunStep) {n i : Nat} (h : i < ((List.range n).map run).length) :
    ((List.range n).map run)[i] = run i := by simp

theorem range_map_take (run : Nat → ClientRunStep) {n k : Nat} (h : k ≤ n) :
    ((List.range n).map run).take k = (List.range k).map run := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem live_link (h : ClientLiveRunOk htype hw known src pol xidOf run) (k : Nat) :
    (run k).s' = (run (k + 1)).s ∧ ClientDeadlineMust (run k).e.time (run (k + 1)) := by
  have := (h.1 (k + 2)).2.1 k (by simp)
  simpa using this

theorem live_step (h : ClientLiveRunOk htype hw known src pol xidOf run) (k : Nat) :
    ClientStepOk htype hw known (run k).s (run k).e (run k).s' (run k).out :=
  (h.1 (k + 1)).2.2.1 (run k) (List.mem_map.2 ⟨k, by simp, rfl⟩)

theorem live_mono (h : ClientLiveRunOk htype hw known src pol xidOf run) (k : Nat) :
    (run k).e.time ≤ (run (k + 1)).e.time := by
  have := (h.1 (k + 2)).2.2.2.2.1 k (by simp)
  simpa using this

theorem live_retry (h : ClientLiveRunOk htype hw known src pol xidOf run) (k : Nat) :
    ClientRetryDeadlineMust src pol ((List.range k).map run) (run k) := by
  have := (h.1 (k + 1)).2.2.2.2.2.2 k (by simp)
  rw [range_map_take run (Nat.le_succ k)] at this
  simpa using this

theorem live_mono_le (h : ClientLiveRunOk htype hw known src pol xidOf run) {a b : Nat}
    (hab : a ≤ b) : (run a).e.time ≤ (run b).e.time := by
  induction b with
  | zero => cases Nat.le_zero.1 hab; exact le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with hlt | hge
    · exact le_trans (ih (by omega)) (live_mono h b)
    · cases Nat.le_antisymm hab hge; exact le_refl _

/-- The common argument: an invariant that holds from `i + 1` on until an
exit, and that bounds event times by `M`, cannot hold forever on a run whose
clock advances, so the exit comes while the invariant holds. -/
theorem exit_comes (h : ClientLiveRunOk htype hw known src pol xidOf run)
    (htime : TimeAdvances run) (i M : Nat) (Inv Exit : Nat → Prop) (h0 : Inv (i + 1))
    (hstep : ∀ k, i < k → Inv k → ¬ Exit k → Inv (k + 1))
    (hbound : ∀ k, i < k → Inv k → (run k).e.time ≤ M) :
    ∃ j, i < j ∧ Inv j ∧ Exit j := by
  refine Classical.byContradiction fun hne => ?_
  have hall : ∀ n, Inv (i + 1 + n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hx : ¬ Exit (i + 1 + n) := fun hx =>
        hne ⟨i + 1 + n, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right _ _), ih, hx⟩
      exact hstep _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right _ _)) ih hx
  obtain ⟨k, hk⟩ := htime (max (run i).e.time M + 1)
  rcases Nat.lt_or_ge i k with hik | hik
  · have := hbound k hik (by have := hall (k - (i + 1)); rwa [show i + 1 + (k - (i + 1)) = k by omega] at this)
    omega
  · have := live_mono_le h hik
    omega

end Facts

/-! ## Which steps leave which phase -/

/-- From BOUND a step keeps the state (a discard), restarts, renews with the
DHCPREQUEST to the leasing server, or goes to INIT. -/
theorem bound_step {s s' : ClientState} {e : ClientEvent} {out : List (ClientSend × Message)}
    (h : ClientStep s e s' out) (hs : s.phase = .bound) :
    s' = s ∨ (e.isStart = true ∧ s'.phase ≠ .bound) ∨ (s'.phase = .renewing ∧ ∃ l m, s.lease = some l ∧
      out = [(.requestRenewing l.addr l.server, m)]) ∨ s'.phase = .init := by
  cases h <;> aesop (add norm simp [ClientEvent.isStart])

/-- From RENEWING a step stays RENEWING with the same lease, restarts,
rebinds with the broadcast DHCPREQUEST, binds again, or goes to INIT. -/
theorem renewing_step {s s' : ClientState} {e : ClientEvent} {out : List (ClientSend × Message)}
    (h : ClientStep s e s' out) (hs : s.phase = .renewing) :
    (s'.phase = .renewing ∧ s'.lease = s.lease) ∨ (e.isStart = true ∧ s'.phase ≠ .renewing) ∨
      (s'.phase = .rebinding ∧ ∃ l m, s.lease = some l ∧ out = [(.requestRebinding l.addr, m)]) ∨
      s'.phase = .bound ∨ s'.phase = .init := by
  cases h <;> aesop (add norm simp [ClientEvent.isStart])

/-- The progress of `ClientRetryDeadlineMust`: a retransmission, a start, or
an answer (leaving the waiting state, a change of phase, or a new offer
collected). -/
def ClientRunStep.progress (r : ClientRunStep) : Prop :=
  r.e.isRetransmit = true ∨ r.e.isStart = true ∨ r.s'.retryWaiting = false ∨
    r.s'.phase ≠ r.s.phase ∨ (r.s.phase = .selecting ∧ r.s.offers.length < r.s'.offers.length)

/-- A step that sends makes progress: every step that sends is a start, a
retransmission, or a change of phase. -/
theorem sends_progress {s s' : ClientState} {e : ClientEvent} {out : List (ClientSend × Message)}
    (h : ClientStep s e s' out) (ho : out ≠ []) :
    e.isRetransmit = true ∨ e.isStart = true ∨ s'.phase ≠ s.phase := by
  cases h <;> aesop (add norm simp [ClientEvent.isRetransmit, ClientEvent.isStart])

theorem ctx_snoc (l : List ClientRunStep) (r : ClientRunStep) :
    clientRetryContext (l ++ [r]) =
      if !r.s'.retryWaiting then none
      else if r.out.isEmpty then
        if r.s.phase == .selecting && r.s.offers.length < r.s'.offers.length then none
        else clientRetryContext l
      else if r.e.isRetransmit then
        match clientRetryContext l with
        | some (start, count, _) => some (start, count + 1, r.e.time)
        | none => some (l.length, 0, r.e.time)
      else some (l.length, 0, r.e.time) := by
  conv_lhs => unfold clientRetryContext
  rw [List.zipIdx_append, List.foldl_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rfl

/-! ## The liveness theorems -/

section Live

variable {htype : UInt8} {hw : Bytes} {known : Option IPv4} {src : RandomSource}
  {pol : Backoff} {xidOf : UInt32 → UInt32} {run : Nat → ClientRunStep}

/-- §4.4.5 "At time T1 the client moves to RENEWING state and sends (via
unicast) a DHCPREQUEST message to the server to extend its lease": a client
that enters BOUND with T1 at `t` leaves BOUND, from the state it entered, no
later than `t` (or at once if `t` has passed), either renewing with the
DHCPREQUEST to its leasing server or back in INIT (the lease expired or was
released). -/
theorem bound_renews_by_t1 (h : ClientLiveRunOk htype hw known src pol xidOf run)
    (htime : TimeAdvances run) {i : Nat} {l : Lease} {t : Nat}
    (hb : (run i).s'.phase = .bound) (hl : (run i).s'.lease = some l) (ht : l.t1 = some t) :
    ∃ j, i < j ∧ (run j).s = (run i).s' ∧ (run j).e.time ≤ max (run i).e.time t ∧
      (((run j).s'.phase = .renewing ∧ ∃ m b d,
          (run j).out = [(.requestRenewing l.addr l.server, m, b, d)]) ∨
        (run j).s'.phase = .init ∨ (run j).e.isStart = true) := by
  let M := max (run i).e.time t
  have hdl : ∀ k, (run (k + 1)).s = (run i).s' → (run k).e.time ≤ M →
      (run (k + 1)).e.time ≤ M := by
    intro k hs hk
    have := ((live_link h k).2 l (by rw [hs]; exact hl)).1 t (by rw [hs]; exact hb) ht
    omega
  obtain ⟨j, hij, ⟨hs, htj⟩, hx⟩ := exit_comes h htime i M
    (fun k => (run k).s = (run i).s' ∧ (run k).e.time ≤ M)
    (fun k => (run k).s'.phase ≠ .bound)
    ⟨((live_link h i).1).symm, hdl i ((live_link h i).1).symm (le_max_left _ _)⟩
    (fun k _ ⟨hs, hk⟩ hx => by
      have hstep := (live_step h k).1
      rw [hs] at hstep
      rcases bound_step hstep hb with he | hst | ⟨hr, _⟩ | hi
      · have hs' : (run (k + 1)).s = (run i).s' := by rw [← (live_link h k).1, he]
        exact ⟨hs', hdl k hs' hk⟩
      · exact absurd (Classical.not_not.1 hx) hst.2
      · exact absurd (by rw [hr]; decide) hx
      · exact absurd (by rw [hi]; decide) hx)
    (fun k _ hk => hk.2)
  refine ⟨j, hij, hs, htj, ?_⟩
  have hstep := (live_step h j).1
  rw [hs] at hstep
  rcases bound_step hstep hb with he | hst | ⟨hr, l', m, hl', hout⟩ | hi
  · exact absurd (by rw [he]; exact hb) hx
  · exact Or.inr (Or.inr hst.1)
  · rw [hl] at hl'
    cases hl'
    obtain ⟨x, hx1, hx2⟩ := List.map_eq_singleton_iff.1 hout
    exact Or.inl ⟨hr, x.2.1, x.2.2.1, x.2.2.2, by rw [hx1]; simp only [Prod.mk.injEq] at hx2; rw [← hx2.1]⟩
  · exact Or.inr (Or.inl hi)

/-- §4.4.5 "If no DHCPACK arrives before time T2, the client moves to
REBINDING state and sends (via broadcast) a DHCPREQUEST message to extend its
lease": a client that enters RENEWING with lease `l` and T2 at `t` leaves
RENEWING, still holding `l`, no later than `t` (or at once if `t` has passed):
rebinding with the broadcast DHCPREQUEST, BOUND again after a DHCPACK, or
back in INIT. -/
theorem renewing_rebinds_by_t2 (h : ClientLiveRunOk htype hw known src pol xidOf run)
    (htime : TimeAdvances run) {i : Nat} {l : Lease} {t : Nat}
    (hr : (run i).s'.phase = .renewing) (hl : (run i).s'.lease = some l) (ht : l.t2 = some t) :
    ∃ j, i < j ∧ (run j).s.phase = .renewing ∧ (run j).s.lease = some l ∧
      (run j).e.time ≤ max (run i).e.time t ∧
      (((run j).s'.phase = .rebinding ∧ ∃ m b d,
          (run j).out = [(.requestRebinding l.addr, m, b, d)]) ∨
        (run j).s'.phase = .bound ∨ (run j).s'.phase = .init ∨ (run j).e.isStart = true) := by
  let M := max (run i).e.time t
  have hdl : ∀ k, (run (k + 1)).s.phase = .renewing → (run (k + 1)).s.lease = some l →
      (run k).e.time ≤ M → (run (k + 1)).e.time ≤ M := by
    intro k hp hk hkt
    have := ((live_link h k).2 l hk).2.1 t hp ht
    omega
  have h0p : (run (i + 1)).s.phase = .renewing := by rw [← (live_link h i).1]; exact hr
  have h0l : (run (i + 1)).s.lease = some l := by rw [← (live_link h i).1]; exact hl
  obtain ⟨j, hij, ⟨hp, hlj, htj⟩, hx⟩ := exit_comes h htime i M
    (fun k => (run k).s.phase = .renewing ∧ (run k).s.lease = some l ∧ (run k).e.time ≤ M)
    (fun k => (run k).s'.phase ≠ .renewing)
    ⟨h0p, h0l, hdl i h0p h0l (le_max_left _ _)⟩
    (fun k _ ⟨hp, hlk, hk⟩ hx => by
      have hstep := (live_step h k).1
      rcases renewing_step hstep hp with ⟨hp', hl'⟩ | hst | ⟨hr', _⟩ | hb | hi
      · have e := (live_link h k).1
        have hp1 : (run (k + 1)).s.phase = .renewing := by rw [← e]; exact hp'
        have hl1 : (run (k + 1)).s.lease = some l := by rw [← e, hl']; exact hlk
        exact ⟨hp1, hl1, hdl k hp1 hl1 hk⟩
      · exact absurd (Classical.not_not.1 hx) hst.2
      · exact absurd (by rw [hr']; decide) hx
      · exact absurd (by rw [hb]; decide) hx
      · exact absurd (by rw [hi]; decide) hx)
    (fun k _ hk => hk.2.2)
  refine ⟨j, hij, hp, hlj, htj, ?_⟩
  have hstep := (live_step h j).1
  rcases renewing_step hstep hp with ⟨hp', _⟩ | hst | ⟨hr', l', m, hl', hout⟩ | hb | hi
  · exact absurd hp' hx
  · exact Or.inr (Or.inr (Or.inr hst.1))
  · rw [hlj] at hl'
    cases hl'
    obtain ⟨x, hx1, hx2⟩ := List.map_eq_singleton_iff.1 hout
    exact Or.inl ⟨hr', x.2.1, x.2.2.1, x.2.2.2, by rw [hx1]; simp only [Prod.mk.injEq] at hx2; rw [← hx2.1]⟩
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl hi))

/-- §3.7 "If the lease expires before the client can contact a DHCP server,
the client must immediately discontinue use of the previous network
address"; §4.4.5: a client using an address under lease `l`, expiring at
`x`, stops using `l` no later than `x` (or at once if `x` has passed): a step
leaves the phases that use an address or takes another lease; and if that
step comes at or after `x`, it is the expiry. -/
theorem use_stops_by_expiry (h : ClientLiveRunOk htype hw known src pol xidOf run)
    (htime : TimeAdvances run) {i : Nat} {l : Lease} {x : Nat}
    (hu : (run i).s'.usesAddress = true) (hl : (run i).s'.lease = some l)
    (hx : l.expiry = some x) :
    ∃ j, i < j ∧ (run j).s.usesAddress = true ∧ (run j).s.lease = some l ∧
      (run j).e.time ≤ max (run i).e.time x ∧
      ¬ ((run j).s'.usesAddress = true ∧ (run j).s'.lease = some l) ∧
      (x ≤ (run j).e.time → (run j).e = .expire (run j).e.time) := by
  let M := max (run i).e.time x
  have hdl : ∀ k, (run (k + 1)).s.usesAddress = true → (run (k + 1)).s.lease = some l →
      (run k).e.time ≤ M → (run (k + 1)).e.time ≤ M := by
    intro k hp hk hkt
    have := ((live_link h k).2 l hk).2.2 x hp hx
    omega
  have h0u : (run (i + 1)).s.usesAddress = true := by rw [← (live_link h i).1]; exact hu
  have h0l : (run (i + 1)).s.lease = some l := by rw [← (live_link h i).1]; exact hl
  obtain ⟨j, hij, ⟨hp, hlj, htj⟩, hxj⟩ := exit_comes h htime i M
    (fun k => (run k).s.usesAddress = true ∧ (run k).s.lease = some l ∧ (run k).e.time ≤ M)
    (fun k => ¬ ((run k).s'.usesAddress = true ∧ (run k).s'.lease = some l))
    ⟨h0u, h0l, hdl i h0u h0l (le_max_left _ _)⟩
    (fun k _ ⟨_, _, hk⟩ hx' => by
      have hx'' : (run k).s'.usesAddress = true ∧ (run k).s'.lease = some l := Classical.not_not.1 hx'
      have e := (live_link h k).1
      have hp1 : (run (k + 1)).s.usesAddress = true := by rw [← e]; exact hx''.1
      have hl1 : (run (k + 1)).s.lease = some l := by rw [← e]; exact hx''.2
      exact ⟨hp1, hl1, hdl k hp1 hl1 hk⟩)
    (fun k _ hk => hk.2.2)
  exact ⟨j, hij, hp, hlj, htj, hxj, fun hle => (live_step h j).2.2.1 l x hp hlj hx hle⟩

/-- §4.1 "DHCP clients are responsible for all message retransmission": an
exchange outstanding after step `i` (its first send at index `start`,
`count` retries sent, the last at `sentAt`) makes progress no later than its
backoff deadline: the client retransmits, restarts, or an answer changes its
state, and no unrelated event postpones this. -/
theorem retransmits_by_deadline (h : ClientLiveRunOk htype hw known src pol xidOf run)
    (htime : TimeAdvances run) {i start count sentAt : Nat}
    (hctx : clientRetryContext ((List.range (i + 1)).map run) = some (start, count, sentAt)) :
    ∃ j, i < j ∧ (run j).e.time ≤ sentAt + pol count (src.jitter start count) ∧
      (run j).progress := by
  let D := sentAt + pol count (src.jitter start count)
  have hw0 : (run i).s'.retryWaiting = true := by
    rw [List.range_succ, List.map_append, List.map_singleton, ctx_snoc] at hctx
    by_contra hn
    simp [hn] at hctx
  have hdl : ∀ k, clientRetryContext ((List.range k).map run) = some (start, count, sentAt) →
      (run k).s.retryWaiting = true → (run k).e.time ≤ D := by
    intro k hk hwk
    have := live_retry h k
    unfold ClientRetryDeadlineMust at this
    rw [hk] at this
    exact (this hwk).1
  obtain ⟨j, hij, ⟨hcj, hwj⟩, hpj⟩ := exit_comes h htime i D
    (fun k => clientRetryContext ((List.range k).map run) = some (start, count, sentAt) ∧
      (run k).s.retryWaiting = true)
    (fun k => (run k).progress)
    ⟨hctx, by rw [← (live_link h i).1]; exact hw0⟩
    (fun k _ ⟨hk, hwk⟩ hx => by
      simp only [ClientRunStep.progress, not_or] at hx
      obtain ⟨hnr, hns, hnw, hnp, hno⟩ := hx
      have hwk' : (run k).s'.retryWaiting = true := by
        cases hh : (run k).s'.retryWaiting
        · exact absurd hh hnw
        · rfl
      have hout : (run k).out = [] := by
        by_contra hne
        have hstep := (live_step h k).1
        rcases sends_progress hstep (by simpa using hne) with a | a | a
        · exact absurd a (by simpa using hnr)
        · exact absurd a (by simpa using hns)
        · exact hnp (by simpa using a)
      refine ⟨?_, by rw [← (live_link h k).1]; exact hwk'⟩
      rw [List.range_succ, List.map_append, List.map_singleton, ctx_snoc, hout]
      simp only [hwk', Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
      have : ¬ ((run k).s.phase == .selecting && (run k).s.offers.length <
          (run k).s'.offers.length) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact hno
      simp only [this]
      exact hk)
    (fun k _ hk => hdl k hk.1 hk.2)
  exact ⟨j, hij, hdl j hcj hwj, hpj⟩

/-- §3.1 step 5, §3.2 step 3, §4.4.5: a client that falls back to INIT by a
DHCPNAK, an address conflict or an expired lease (not a release or a give-up)
later starts again with no remembered lease and sends a DHCPDISCOVER. -/
theorem restart_sends_discover (h : ClientLiveRunOk htype hw known src pol xidOf run) {i : Nat}
    (hs : (run i).s.phase ≠ .init) (hs' : (run i).s'.phase = .init)
    (hrel : ∀ t, (run i).e ≠ .release t) (hgive : ∀ t, (run i).e ≠ .giveUp t) :
    ∃ j, i < j ∧ ∃ t dst m b d, (run j).e = .boot none t ∧
      (run j).out = [(.discover dst, m, b, d)] := by
  obtain ⟨j, hij, rl, t, he, hrl⟩ := h.2 i hs hs' hrel
  have hrl := hrl hgive
  subst hrl
  have hstep := (live_step h j).1
  rw [he] at hstep
  obtain ⟨dst, m, hout⟩ := boot_sends hstep
  obtain ⟨x, hx1, hx2⟩ := List.map_eq_singleton_iff.1 hout
  simp only [Prod.mk.injEq] at hx2
  refine ⟨j, hij, t, dst, m, x.2.2.1, x.2.2.2, he, ?_⟩
  rw [hx1, ← hx2.1, ← hx2.2]

end Live

#print axioms exit_comes
#print axioms bound_renews_by_t1
#print axioms renewing_rebinds_by_t2
#print axioms use_stops_by_expiry
#print axioms retransmits_by_deadline
#print axioms restart_sends_discover

end Dhcp
