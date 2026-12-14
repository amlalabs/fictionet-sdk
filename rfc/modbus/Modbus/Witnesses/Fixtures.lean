import Modbus.Witnesses.Fixtures.Client

section

set_option autoImplicit false

namespace Modbus.ClientWitness

open Modbus Modbus.RoundTrip

/-! ## Never stuck: every event has an allowed step -/

theorem mem_without_tid {c : Client} {t : Txn} : t.tid ∉ (c.without t).map Txn.tid := by
  simp [Client.without]

theorem without_length {c : Client} {t : Txn} (ht : t ∈ c.pending) :
    (c.without t).length < c.pending.length := by
  unfold Client.without
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨t, ht, by simp⟩

theorem pendingOk_retries {tid : Nat} {req : Request} {tg : UnitTarget} {r r' op : Nat} {l : List Txn}
    {m : Nat} (h : ClientPendingOk (⟨tid, req, tg, r, op⟩ :: l) m) :
    ClientPendingOk (⟨tid, req, tg, r', op⟩ :: l) m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by simpa using h1, h2, h3, by simpa using h4, ?_⟩
  intro t ht
  rcases List.mem_cons.1 ht with rfl | ht
  · exact h5 ⟨tid, req, tg, r, op⟩ (List.mem_cons_self ..)
  · exact h5 t (List.mem_cons_of_mem _ ht)

theorem act_step (c : Client) (ev : ClientEvent) (h : Inv c)
    (hd : ∀ tg rq op, ev = .demand tg rq op → DemandOk c tg rq op) :
    ClientStep c ev (act c ev).1 (act c ev).2 := by
  have hw := h.wf
  obtain ⟨⟨hnd, hm1, hm16, hlen, hall⟩, -⟩ := hw
  cases ev with
  | demand target req op =>
    obtain ⟨hv, hu, hstream⟩ := hd target req op rfl
    by_cases hl : c.pending.length < c.maxTransactions
    · have hf := freshTid_spec c.pending (by omega)
      have hpend : ClientPendingOk (⟨freshTid c.pending, req, target, 0, op⟩ :: c.pending)
          c.maxTransactions := by
        refine ⟨List.nodup_cons.2 ⟨hf.1, hnd⟩, hm1, hm16, by simp; omega, ?_⟩
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨hf.2, decodeRequest_encode _ hv⟩
        · exact hall t ht
      have hsend : ClientSend c.pending c.maxTransactions target req
          ⟨freshTid c.pending, 0, unitFor target, encodeRequest req⟩
          (c.previousDeviceId op target req) op := by
        refine ⟨rfl, hf.2, hf.1, decodeRequest_encode _ hv, unitFor_ok hu, hpend, ?_⟩
        cases req
        case readDeviceIdentification code obj => exact hstream code obj rfl
        all_goals trivial
      simp only [act, hl, ↓reduceIte]
      exact ⟨h.wf, wf_pending _ h.wf hpend true, rfl, rfl, rfl, Or.inl ⟨hl, _, hsend, rfl, rfl, rfl⟩⟩
    · simp only [act, hl, ↓reduceIte]
      exact ⟨h.wf, h.wf, rfl, rfl, rfl, Or.inr ⟨by omega, ⟨rfl, rfl⟩, rfl⟩⟩
  | response a =>
    cases hr : c.receive a with
    | discard =>
      simp only [act, hr]
      exact ⟨h.wf, h.wf, rfl, rfl, by simp [hr], by simp [hr]⟩
    | confirmation t cf =>
      cases cf with
      | positive r =>
        simp only [act, hr]
        exact ⟨h.wf, wf_positive h hr, rfl, rfl, by simp [hr], by simp [hr]⟩
      | negative e =>
        simp only [act, hr]
        exact ⟨h.wf, wf_without t h.wf, rfl, rfl, by simp [hr], by simp only [hr]; exact ⟨rfl, rfl, rfl⟩⟩
  | timerExpired tid =>
    cases hf : c.pending.find? (fun t => t.tid = tid) with
    | none =>
      simp only [act, hf]
      exact ⟨h.wf, h.wf, rfl, rfl, rfl, by simp [hf]⟩
    | some t =>
      have htm := List.mem_of_find?_eq_some hf
      by_cases hr : t.retries < c.maxRetries
      · have hpend : ClientPendingOk (⟨t.tid, t.req, t.target, t.retries + 1, t.operation⟩ :: c.without t)
            c.maxTransactions := by
          have hl := without_length htm
          refine ⟨List.nodup_cons.2 ⟨mem_without_tid, (pendingOk_filter _ h.wf.1).1⟩, hm1, hm16,
            by simp only [List.length_cons]; omega, ?_⟩
          intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact hall t htm
          · exact hall u (mem_without.1 hu).1
        have hsend : ClientSend (c.without t) c.maxTransactions t.target t.req
            ⟨t.tid, 0, unitFor t.target, encodeRequest t.req⟩
            (c.previousDeviceId t.operation t.target t.req) t.operation := by
          refine ⟨rfl, (hall t htm).1, mem_without_tid, (hall t htm).2, unitFor_ok (h.unit t htm),
            pendingOk_retries hpend, ?_⟩
          have hc := h.cont t htm
          have hs := h.single t htm
          generalize hq : t.req = q at hc hs
          cases q
          case readDeviceIdentification code obj =>
            refine ⟨hc code obj rfl, fun hsp u hu hop htg other hreq => ?_⟩
            obtain ⟨hu, hne⟩ := mem_without.1 hu
            exact hs u hu (Ne.symm hne) hop.symm htg.symm code obj other hsp rfl hreq
          all_goals trivial
        simp only [act, hf, hr, ↓reduceIte]
        refine ⟨h.wf, wf_pending _ h.wf hpend true, rfl, rfl, rfl, ?_⟩
        simp only [hf]
        exact Or.inl ⟨hr, _, hsend, rfl, rfl, rfl⟩
      · simp only [act, hf, hr, ↓reduceIte]
        refine ⟨h.wf, wf_without t h.wf, rfl, rfl, rfl, ?_⟩
        simp only [hf]
        exact Or.inr ⟨by omega, rfl, rfl, rfl⟩
  | sendFailed tid =>
    cases hf : c.pending.find? (fun t => t.tid = tid) with
    | none =>
      simp only [act, hf]
      exact ⟨h.wf, h.wf, rfl, rfl, rfl, by simp [hf]⟩
    | some t =>
      simp only [act, hf]
      exact ⟨h.wf, wf_without t h.wf, rfl, rfl, rfl, by simp only [hf]; exact ⟨rfl, rfl, rfl⟩⟩
  | closeRequest =>
    exact ⟨h.wf, ⟨h.wf.1, h.wf.2⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem receive_discard {c : Client} {a : Adu} (h : c.receive a = .discard) :
    ∀ t ∈ c.pending, t.tid ≠ a.transactionId := by
  intro t ht he
  unfold Client.receive at h
  cases hc : clientReceive c.pending a with
  | discard =>
    unfold clientReceive at hc
    split at hc
    · rename_i hf
      exact absurd hf (by
        intro hn
        have := List.find?_eq_none.1 hn t ht
        simp [he] at this)
    · repeat' split at hc
      all_goals cases hc
  | confirmation t' cf =>
    rw [hc] at h
    split at h
    · dsimp only at h; split_ifs at h
    · cases h

/-! ## Liveness: every pending transaction ends -/

/-- What the pending transactions may still cost: each one has at most
`maxRetries + 1 - retries` more timer expiries ([TCP] figure 11). -/
def budget (c : Client) : Nat := (c.pending.map fun t => c.maxRetries + 1 - t.retries).sum

theorem eq_of_tid {l : List Txn} (hnd : (l.map Txn.tid).Nodup) {t u : Txn} (ht : t ∈ l) (hu : u ∈ l)
    (he : t.tid = u.tid) : t = u :=
  List.inj_on_of_nodup_map hnd ht hu he

theorem sum_without (f : Txn → Nat) : ∀ (l : List Txn) (t : Txn), (l.map Txn.tid).Nodup → t ∈ l →
    (l.map f).sum = f t + ((l.filter fun u => decide (u.tid ≠ t.tid)).map f).sum
  | [], _, _, ht => by cases ht
  | u :: l, t, hnd, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hu', hnd'⟩ := hnd
    by_cases he : u.tid = t.tid
    · have hut : u = t := by
        rcases List.mem_cons.1 ht with rfl | ht
        · rfl
        · exact absurd (he ▸ List.mem_map_of_mem ht) hu'
      subst hut
      have hall : l.filter (fun x => decide (x.tid ≠ u.tid)) = l := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [ne_eq, decide_eq_true_eq]
        intro hxe
        exact hu' (hxe ▸ List.mem_map_of_mem hx)
      have hc : decide (u.tid ≠ u.tid) = false := by simp
      rw [List.filter_cons, hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hall, List.map_cons, List.sum_cons]
    · have ht' : t ∈ l := by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact absurd rfl he
        · exact ht
      have hc : decide (u.tid ≠ t.tid) = true := by simp [he]
      rw [List.map_cons, List.sum_cons, sum_without f l t hnd' ht', List.filter_cons, hc]
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
      omega

theorem budget_without {c c' : Client} {t : Txn} (h : Inv c) (ht : t ∈ c.pending)
    (hp : c'.pending = c.without t) (hm : c'.maxRetries = c.maxRetries) :
    budget c' + (c.maxRetries + 1 - t.retries) = budget c := by
  unfold budget
  rw [hp, hm, sum_without _ c.pending t h.wf.1.1 ht, Client.without]
  omega

theorem timer_decreases {c c' : Client} {tid : Nat} {acts : List ClientAction} (h : Inv c)
    (hs : ClientStep c (.timerExpired tid) c' acts) (hp : tid ∈ c.pending.map Txn.tid) :
    budget c' < budget c := by
  obtain ⟨-, -, -, hret, -, hs⟩ := hs
  simp only at hs
  split at hs
  · rename_i hf
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hp
    have := List.find?_eq_none.1 hf t ht
    simp [he] at this
  · rename_i t hf
    have htm := List.mem_of_find?_eq_some hf
    have hr := h.retries t htm
    rcases hs with ⟨hlt, a, -, hp', -, -⟩ | ⟨-, hp', -, -⟩
    · have hw := budget_without (c' := { c with pending := c.without t }) h htm rfl rfl
      unfold budget at hw ⊢
      rw [hp', hret]
      simp only [List.map_cons, List.sum_cons] at hw ⊢
      omega
    · have := budget_without (c' := c') h htm hp' hret
      omega

theorem step_nonincreasing {c c' : Client} {ev : ClientEvent} {acts : List ClientAction} (h : Inv c)
    (hs : ClientStep c ev c' acts) (hnd : ∀ tg rq op, ev ≠ .demand tg rq op) : budget c' ≤ budget c := by
  have hs' := hs
  obtain ⟨-, -, -, hret, -, hs⟩ := hs
  cases ev with
  | demand tg rq op => exact absurd rfl (hnd tg rq op)
  | response a =>
    simp only at hs
    split at hs
    · unfold budget; rw [hs.1.1, hret]
    · rename_i t r hr
      have := budget_without h (receive_spec hr).1 hs.1 hret; omega
    · rename_i t e hr
      have := budget_without h (receive_spec hr).1 hs.1 hret; omega
  | timerExpired tid =>
    by_cases hp : tid ∈ c.pending.map Txn.tid
    · exact Nat.le_of_lt (timer_decreases h hs' hp)
    · simp only at hs
      split at hs
      · unfold budget; rw [hs.1.1, hret]
      · rename_i t hf
        exact absurd (List.mem_map.2 ⟨t, List.mem_of_find?_eq_some hf, by
          simpa using List.find?_some hf⟩) hp
  | sendFailed tid =>
    simp only at hs
    split at hs
    · unfold budget; rw [hs.1.1, hret]
    · rename_i t hf
      have := budget_without h (List.mem_of_find?_eq_some hf) hs.1 hret; omega
  | closeRequest => unfold budget; rw [hs.1, hret]

/-- A timer fires for a pending transaction ([TCP] figure 11
"Waiting_response_timer_expires"). -/
def TimerHit (c : Client) (ev : ClientEvent) : Prop :=
  ∃ tid, ev = .timerExpired tid ∧ tid ∈ c.pending.map Txn.tid

/-- Every run of the client rules without new demands, in which a response
timer fires whenever a transaction is pending, reaches a state with no
pending transaction ([APP] 7: "The client program will eventually process
a timeout condition for the request"; [TCP] 4.4.1.1, figure 11). -/
theorem drains (f : ℕ → Client) (ev : ℕ → ClientEvent) (acts : ℕ → List ClientAction)
    (h0 : Inv (f 0)) (hstep : ∀ n, ClientStep (f n) (ev n) (f (n + 1)) (acts n))
    (hnd : ∀ n tg rq op, ev n ≠ .demand tg rq op)
    (hfair : ∀ n, (f n).pending ≠ [] → ∃ m, n ≤ m ∧ TimerHit (f m) (ev m)) :
    ∃ n, (f n).pending = [] := by
  have hinv : ∀ n, Inv (f n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact inv_step ih (hstep n)
  have hmono : ∀ n k, budget (f (n + k)) ≤ budget (f n) := by
    intro n k
    induction k with
    | zero => exact le_refl _
    | succ k ih => exact Nat.le_trans (step_nonincreasing (hinv _) (hstep _) (hnd _)) ih
  by_contra hne
  have hall : ∀ n, (f n).pending ≠ [] := fun n he => hne ⟨n, he⟩
  have hk : ∀ k, ∃ n, budget (f n) + k ≤ budget (f 0) := by
    intro k
    induction k with
    | zero => exact ⟨0, by omega⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hnm, tid, hev, hp⟩ := hfair n (hall n)
      have hdec : budget (f (m + 1)) < budget (f m) := by
        have := hstep m
        rw [hev] at this
        exact timer_decreases (hinv m) this hp
      have hmn : budget (f m) ≤ budget (f n) := by
        have := hmono n (m - n)
        rwa [Nat.add_sub_cancel' hnm] at this
      exact ⟨m + 1, by omega⟩
  obtain ⟨n, hn⟩ := hk (budget (f 0) + 1)
  omega

/-- Every pending transaction stays pending, is confirmed positively or
negatively by the step, or is retried ([TCP] 4.4.1.3, figure 11). -/
theorem step_confirms {c c' : Client} {ev : ClientEvent} {acts : List ClientAction} {t : Txn}
    (h : Inv c) (hs : ClientStep c ev c' acts) (ht : t ∈ c.pending) :
    t ∈ c'.pending ∨ (∃ r, ClientAction.positive t.tid r ∈ acts) ∨
      (∃ why, ClientAction.negative t.req (some t.tid) why ∈ acts) ∨
      (∃ t' ∈ c'.pending, t'.req = t.req ∧ t'.target = t.target ∧ t'.operation = t.operation ∧
        t'.retries = t.retries + 1 ∧ ∃ a, acts = [.send a]) := by
  have hnd := h.wf.1.1
  obtain ⟨-, -, -, -, -, hs⟩ := hs
  -- a transaction other than the one the step ends is still pending
  have keep : ∀ t0 ∈ c.pending, c'.pending = c.without t0 → t.tid ≠ t0.tid → t ∈ c'.pending :=
    fun t0 _ hp hne => by rw [hp]; exact mem_without.2 ⟨ht, hne⟩
  cases ev with
  | demand tg rq op =>
    rcases hs with ⟨_, _, _, hp, _, _⟩ | ⟨_, ⟨hp, _⟩, _⟩
    · exact Or.inl (by rw [hp]; exact List.mem_cons_of_mem _ ht)
    · exact Or.inl (hp ▸ ht)
  | response a =>
    simp only at hs
    split at hs
    · exact Or.inl (hs.1.1 ▸ ht)
    · rename_i t0 r hr
      have h0 := (receive_spec hr).1
      by_cases he : t.tid = t0.tid
      · rw [eq_of_tid hnd ht h0 he, hs.2.2]; exact Or.inr (Or.inl ⟨r, by simp⟩)
      · exact Or.inl (keep t0 h0 hs.1 he)
    · rename_i t0 e hr
      have h0 := (receive_spec hr).1
      by_cases he : t.tid = t0.tid
      · rw [eq_of_tid hnd ht h0 he, hs.2.2]; exact Or.inr (Or.inr (Or.inl ⟨.badResponse e, by simp⟩))
      · exact Or.inl (keep t0 h0 hs.1 he)
  | timerExpired tid =>
    simp only at hs
    split at hs
    · exact Or.inl (hs.1.1 ▸ ht)
    · rename_i t0 hf
      have h0 := List.mem_of_find?_eq_some hf
      rcases hs with ⟨_, a, _, hp, _, hacts⟩ | ⟨_, hp, _, hacts⟩
      · by_cases he : t.tid = t0.tid
        · rw [eq_of_tid hnd ht h0 he]
          exact Or.inr (Or.inr (Or.inr ⟨⟨a.transactionId, t0.req, t0.target, t0.retries + 1, t0.operation⟩,
            by rw [hp]; exact List.mem_cons_self .., rfl, rfl, rfl, rfl, a, hacts⟩))
        · exact Or.inl (by rw [hp]; exact List.mem_cons_of_mem _ (mem_without.2 ⟨ht, he⟩))
      · by_cases he : t.tid = t0.tid
        · rw [eq_of_tid hnd ht h0 he, hacts]; exact Or.inr (Or.inr (Or.inl ⟨.timeout, by simp⟩))
        · exact Or.inl (keep t0 h0 hp he)
  | sendFailed tid =>
    simp only at hs
    split at hs
    · exact Or.inl (hs.1.1 ▸ ht)
    · rename_i t0 hf
      have h0 := List.mem_of_find?_eq_some hf
      obtain ⟨hp, -, hacts⟩ := hs
      by_cases he : t.tid = t0.tid
      · rw [eq_of_tid hnd ht h0 he, hacts]; exact Or.inr (Or.inr (Or.inl ⟨.sendError, by simp⟩))
      · exact Or.inl (keep t0 h0 hp he)
  | closeRequest => exact Or.inl (hs.1 ▸ ht)

/-! ## A run that meets the premises of `drains` -/

/-- A client with one Read Holding Registers request pending and one retry
allowed. -/
def waitingClient : Client :=
  { maxTransactions := 1, maxRetries := 1, connected := true, deviceIdStreams := [],
    pending := [⟨1, .readHoldingRegisters 0 1, .direct, 0, 0⟩] }

/-- The client's states while the response timer keeps expiring and no
response arrives. -/
def lossyRun : ℕ → Client
  | 0 => waitingClient
  | n + 1 => (act (lossyRun n) (.timerExpired 1)).1

theorem waitingClient_inv : Inv waitingClient := by
  have hv : (Request.readHoldingRegisters 0 1).Valid :=
    ⟨by simp [Request.FieldsValid], by decide⟩
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, ?_⟩, by simp [waitingClient]⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [waitingClient, List.mem_singleton] at ht
    subst ht
    exact ⟨by decide, decodeRequest_encode _ hv⟩
  · intro t ht; simp only [waitingClient, List.mem_singleton] at ht; subst ht; decide
  · intro t ht; simp only [waitingClient, List.mem_singleton] at ht; subst ht; exact ⟨0xFF, Or.inl rfl⟩
  · intro t ht code obj hr; simp only [waitingClient, List.mem_singleton] at ht; subst ht; cases hr
  · intro t ht u hu; simp only [waitingClient, List.mem_singleton] at ht hu; subst ht; subst hu
    intro hne; exact absurd rfl hne

theorem lossyRun_inv : ∀ n, Inv (lossyRun n)
  | 0 => waitingClient_inv
  | n + 1 => inv_step (lossyRun_inv n) (act_step _ _ (lossyRun_inv n) (fun _ _ _ h => nomatch h))

theorem lossyRun_late : ∀ n, (lossyRun (n + 2)).pending = []
  | 0 => rfl
  | n + 1 => by
    show (act (lossyRun (n + 2)) (.timerExpired 1)).1.pending = []
    have h := lossyRun_late n
    unfold act
    rw [h]
    exact h

/-- The premises of `drains` can hold: in this run every step is one the
rules allow, no demand arrives, and the response timer fires whenever a
transaction is pending. The run starts with a pending transaction, retries
it once and then confirms it negatively. -/
theorem drains_example :
    Inv (lossyRun 0) ∧
      (∀ n, ClientStep (lossyRun n) (.timerExpired 1) (lossyRun (n + 1))
        (act (lossyRun n) (.timerExpired 1)).2) ∧
      (∀ n, (lossyRun n).pending ≠ [] → ∃ m, n ≤ m ∧ TimerHit (lossyRun m) (.timerExpired 1)) ∧
      (lossyRun 0).pending ≠ [] ∧ (lossyRun 1).pending ≠ [] ∧
      (act (lossyRun 0) (.timerExpired 1)).2 =
        [.send ⟨1, 0, 0xFF, encodeRequest (.readHoldingRegisters 0 1)⟩] ∧
      (act (lossyRun 1) (.timerExpired 1)).2 =
        [.negative (.readHoldingRegisters 0 1) (some 1) .timeout] := by
  refine ⟨waitingClient_inv, fun n => act_step _ _ (lossyRun_inv n) (fun _ _ _ h => nomatch h),
    ?_, by decide, by decide, rfl, rfl⟩
  intro n hn
  match n, hn with
  | 0, _ => exact ⟨0, le_refl _, 1, rfl, by decide⟩
  | 1, _ => exact ⟨1, le_refl _, 1, rfl, by decide⟩
  | k + 2, hn => exact absurd (lossyRun_late k) hn

end Modbus.ClientWitness

end

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus Modbus.RoundTrip Modbus.ClientWitness
theorem exists_oldest : ∀ (l : List TcpConnection), l ≠ [] →
    ∃ o ∈ l, ∀ c ∈ l, o.openedAt ≤ c.openedAt
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp, by simp⟩
  | x :: y :: l, _ => by
    obtain ⟨o, ho, hmin⟩ := exists_oldest (y :: l) (by simp)
    by_cases hxo : x.openedAt ≤ o.openedAt
    · refine ⟨x, by simp, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact le_refl _
      · exact Nat.le_trans hxo (hmin c hc)
    · refine ⟨o, List.mem_cons_of_mem _ ho, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · exact hmin c hc

theorem connectionsOk_append {ports : List Nat} {cs : List TcpConnection} {x : TcpConnection}
    (h : TcpConnectionsOk ports cs) (hid : x.id ∉ cs.map TcpConnection.id)
    (hport : x.localPort < 65536) (hr1 : 1 ≤ x.remotePort) (hr2 : x.remotePort < 65536)
    (hrole : match x.role with | .client => 1024 < x.localPort | .server => x.localPort ∈ ports)
    (hcl : x.role = .client → x.localPort ∉ (cs.filter fun c => c.role = .client).map TcpConnection.localPort) :
    TcpConnectionsOk ports (cs ++ [x]) := by
  obtain ⟨hl, hids, hcp, hall⟩ := h
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hids, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    intro he
    exact hid (he ▸ ha)
  · rw [List.filter_append, List.map_append, List.nodup_append]
    refine ⟨hcp, ?_, ?_⟩
    · cases hxr : x.role <;> simp [hxr]
    · intro a ha b hb heq
      cases hxr : x.role
      · simp [hxr] at hb; subst hb; exact hcl hxr (heq ▸ ha)
      · simp [hxr] at hb
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hall c hc
    · simp at hc; subst hc; exact ⟨hport, hr1, hr2, hrole⟩

theorem filter_filter_sublist {α : Type} (q r : α → Bool) (l : List α) :
    ((l.filter q).filter r).Sublist (l.filter r) := by
  rw [List.filter_filter, show (fun a => r a && q a) = fun a => q a && r a from
    funext fun a => Bool.and_comm _ _, ← List.filter_filter]
  exact List.filter_sublist

theorem connectionsOk_filter {ports : List Nat} {cs : List TcpConnection} (q : TcpConnection → Bool)
    (h : TcpConnectionsOk ports cs) : TcpConnectionsOk ports (cs.filter q) := by
  obtain ⟨hl, hids, hcp, hall⟩ := h
  exact ⟨hl, hids.sublist (List.filter_sublist.map _), hcp.sublist ((filter_filter_sublist _ _ _).map _),
    fun c hc => hall c (List.mem_of_mem_filter hc)⟩

theorem poolsOk_filter {p : ConnectionPolicy} {cs : List TcpConnection} (q : TcpConnection → Bool)
    (h : PoolsOk p cs) : PoolsOk p (cs.filter q) := by
  obtain ⟨hw, hc, hpr, hor, hpeer⟩ := h
  have sub : ∀ b, (poolConnections p b (cs.filter q)).Sublist (poolConnections p b cs) :=
    fun b => filter_filter_sublist _ _ _
  refine ⟨hw, Nat.le_trans (filter_filter_sublist _ _ _).length_le hc, Nat.le_trans (sub true).length_le hpr,
    Nat.le_trans (sub false).length_le hor, fun peer hm => Nat.le_trans ?_ (hpeer peer hm)⟩
  exact ((sub true).filter _).length_le

theorem pool_append_same (p : ConnectionPolicy) (b : Bool) (cs : List TcpConnection) (x : TcpConnection)
    (h : ¬ (x.role = .server ∧ p.marked x.peer = b)) :
    poolConnections p b (cs ++ [x]) = poolConnections p b cs := by
  unfold poolConnections
  rw [List.filter_append]
  have : [x].filter (fun c => decide (c.role = .server) && decide (p.marked c.peer = b)) = [] := by
    simp only [List.filter_cons, List.filter_nil]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact absurd hc h
    · rfl
  rw [this, List.append_nil]

theorem pool_append_add (p : ConnectionPolicy) (b : Bool) (cs : List TcpConnection) (x : TcpConnection)
    (h : x.role = .server ∧ p.marked x.peer = b) :
    poolConnections p b (cs ++ [x]) = poolConnections p b cs ++ [x] := by
  unfold poolConnections
  rw [List.filter_append]
  congr 1
  simp [h.1, h.2]

theorem clients_append_server (cs : List TcpConnection) (x : TcpConnection) (hx : x.role = .server) :
    (cs ++ [x]).filter (fun c => c.role = .client) = cs.filter (fun c => c.role = .client) := by
  rw [List.filter_append]
  simp [hx]

/-- A server connection joins its pool when the pool and, for a marked
peer, the peer's quota have room. -/
theorem poolsOk_append {p : ConnectionPolicy} {cs : List TcpConnection} {x : TcpConnection}
    (h : PoolsOk p cs) (hx : x.role = .server)
    (hroom : (poolConnections p (p.marked x.peer) cs).length <
      (if p.marked x.peer then p.priorityCapacity else p.ordinaryCapacity))
    (hquota : p.marked x.peer = true →
      ((poolConnections p true cs).filter fun c => c.peer = x.peer).length < p.priorityPeerLimit x.peer) :
    PoolsOk p (cs ++ [x]) := by
  obtain ⟨hw, hc, hpr, hor, hpeer⟩ := h
  refine ⟨hw, by rw [clients_append_server _ _ hx]; exact hc, ?_, ?_, ?_⟩
  · by_cases hm : p.marked x.peer = true
    · rw [pool_append_add p true cs x ⟨hx, hm⟩]
      simp only [hm, ↓reduceIte] at hroom
      simp; omega
    · rw [pool_append_same p true cs x (fun ⟨_, h⟩ => hm h)]; exact hpr
  · by_cases hm : p.marked x.peer = false
    · rw [pool_append_add p false cs x ⟨hx, hm⟩]
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hroom
      simp; omega
    · rw [pool_append_same p false cs x (fun ⟨_, h⟩ => hm h)]; exact hor
  · intro peer hmp
    by_cases hm : p.marked x.peer = true
    · rw [pool_append_add p true cs x ⟨hx, hm⟩, List.filter_append]
      by_cases hpe : x.peer = peer
      · subst hpe
        have := hquota hm
        simp; omega
      · simp [hpe]; exact hpeer peer hmp
    · rw [pool_append_same p true cs x (fun ⟨_, h⟩ => hm h)]; exact hpeer peer hmp

theorem listening_lt {ports : List Nat} {cs : List TcpConnection} (h : TcpConnectionsOk ports cs) {pt : Nat}
    (hp : pt ∈ ports) : pt < 65536 := (h.1.2.2 pt hp).2

/-- Every incoming connection request reaches an allowed outcome, from
every well-formed pool ([TCP] 4.2.1.1, 4.2.3). -/
theorem accept_total (p : ConnectionPolicy) (ports : List Nat) (cs : List TcpConnection)
    (x : TcpConnection) (hcs : TcpConnectionsOk ports cs) (hp : PoolsOk p cs) (hrole : x.role = .server)
    (hport : x.localPort ∈ ports) (hr1 : 1 ≤ x.remotePort) (hr2 : x.remotePort < 65536)
    (hid : x.id ∉ cs.map TcpConnection.id) (hnew : ∀ c ∈ cs, c.openedAt ≤ x.openedAt) :
    ∃ cs' accepted, AcceptConnection p ports cs x cs' accepted := by
  have hlt := listening_lt hcs hport
  have hcon : TcpConnectionsOk ports (cs ++ [x]) :=
    connectionsOk_append hcs hid hlt hr1 hr2 (by rw [hrole]; exact hport) (fun h => by rw [hrole] at h; cases h)
  have pre := fun cs' acc (h1 : TcpConnectionsOk ports cs') (h2 : PoolsOk p cs')
      (hb : if ¬ ConnectionAuthorized p.securityMode p.permission x.peer then acc = false ∧ cs' = cs
        else if p.marked x.peer then
          if (poolConnections p true cs).length < p.priorityCapacity ∧
             ((poolConnections p true cs).filter fun c => c.peer = x.peer).length <
               p.priorityPeerLimit x.peer then acc = true ∧ cs' = cs ++ [x]
          else acc = false ∧ cs' = cs
        else if (poolConnections p false cs).length < p.ordinaryCapacity then acc = true ∧ cs' = cs ++ [x]
        else if p.ordinaryCapacity = 0 then acc = false ∧ cs' = cs
        else acc = true ∧ ∃ oldest ∈ poolConnections p false cs,
          (∀ c ∈ poolConnections p false cs, oldest.openedAt ≤ c.openedAt) ∧
          cs' = (cs.filter fun c => c.id ≠ oldest.id) ++ [x]) =>
    (⟨cs', acc, hcs, hp, h1, h2, hrole, hport, hr1, hr2, hid, hnew, hb⟩ :
      ∃ cs' accepted, AcceptConnection p ports cs x cs' accepted)
  by_cases ha : ConnectionAuthorized p.securityMode p.permission x.peer
  · by_cases hm : p.marked x.peer = true
    · by_cases hroom : (poolConnections p true cs).length < p.priorityCapacity ∧
          ((poolConnections p true cs).filter fun c => c.peer = x.peer).length < p.priorityPeerLimit x.peer
      · exact pre (cs ++ [x]) true hcon
          (poolsOk_append hp hrole (by simp only [hm, ↓reduceIte]; exact hroom.1) (fun _ => hroom.2))
          (by simp [ha, hm, hroom])
      · exact pre cs false hcs hp (by simp only [ha, hm, hroom]; simp)
    · have hm' : p.marked x.peer = false := by simpa using hm
      by_cases hroom : (poolConnections p false cs).length < p.ordinaryCapacity
      · exact pre (cs ++ [x]) true hcon
          (poolsOk_append hp hrole (by simp only [hm', Bool.false_eq_true, ↓reduceIte]; exact hroom)
            (fun h => by rw [hm'] at h; cases h))
          (by simp [ha, hm', hroom])
      · by_cases hz : p.ordinaryCapacity = 0
        · exact pre cs false hcs hp (by simp [ha, hm', hz])
        · -- the ordinary pool is full: the oldest ordinary connection makes room
          have hne : poolConnections p false cs ≠ [] := by
            intro he; rw [he] at hroom; simp at hroom; omega
          obtain ⟨o, ho, hmin⟩ := exists_oldest _ hne
          let cs1 := cs.filter fun c => c.id ≠ o.id
          have hcs1 := connectionsOk_filter (fun c => decide (c.id ≠ o.id)) hcs
          have hp1 := poolsOk_filter (fun c => decide (c.id ≠ o.id)) hp
          have hid1 : x.id ∉ cs1.map TcpConnection.id := fun hm1 =>
            hid ((List.filter_sublist.map _).subset hm1)
          have hcon1 : TcpConnectionsOk ports (cs1 ++ [x]) :=
            connectionsOk_append hcs1 hid1 hlt hr1 hr2 (by rw [hrole]; exact hport)
              (fun h => by rw [hrole] at h; cases h)
          have hshrink : (poolConnections p false cs1).length < (poolConnections p false cs).length := by
            unfold poolConnections
            rw [List.filter_filter]
            rw [show (fun a : TcpConnection => (a.role = .server && p.marked a.peer = false) &&
                decide (a.id ≠ o.id)) = fun a => decide (a.id ≠ o.id) &&
                (a.role = .server && p.marked a.peer = false) from funext fun a => Bool.and_comm _ _,
              ← List.filter_filter]
            rw [List.length_filter_lt_length_iff_exists]
            exact ⟨o, ho, by simp⟩
          have hpool := hp.2.2.2.1
          refine pre (cs1 ++ [x]) true hcon1
            (poolsOk_append hp1 hrole (by simp only [hm', Bool.false_eq_true, ↓reduceIte]; omega)
              (fun h => by rw [hm'] at h; cases h)) ?_
          simp only [ha, hm', hroom, hz, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, o, ho, hmin, rfl⟩
  · exact pre cs false hcs hp (by simp [ha])

/-- A client can open a connection whenever it picks a fresh source port
above 1024 ([TCP] 4.2.1.1, 4.2.1.2, figure 7). -/
theorem open_total (p : ConnectionPolicy) (ports : List Nat) (cs : List TcpConnection)
    (x : TcpConnection) (established : Bool) (hcs : TcpConnectionsOk ports cs) (hp : PoolsOk p cs)
    (hrole : x.role = .client) (hlo : 1024 < x.localPort) (hhi : x.localPort < 65536)
    (hr1 : 1 ≤ x.remotePort) (hr2 : x.remotePort < 65536) (hid : x.id ∉ cs.map TcpConnection.id)
    (hnew : ∀ c ∈ cs, c.openedAt ≤ x.openedAt)
    (hfresh : x.localPort ∉ (cs.filter fun c => c.role = .client).map TcpConnection.localPort) :
    ∃ cs' opened, OpenClientConnection p ports cs x cs' opened established := by
  have pre := fun cs' op (h1 : TcpConnectionsOk ports cs') (h2 : PoolsOk p cs')
      (hb : if established = false then op = false ∧ cs' = cs
        else if (cs.filter fun c => c.role = .client).length < p.clientCapacity then
          op = true ∧ cs' = cs ++ [x]
        else (op = false ∧ cs' = cs) ∨
          (op = true ∧ ∃ unused ∈ (cs.filter fun c => c.role = .client).filter TcpConnection.unused,
            cs' = (cs.filter fun c => c.id ≠ unused.id) ++ [x])) =>
    (⟨cs', op, hcs, hp, h1, h2, hrole, hlo, hhi, hr1, hr2, hid, hnew, hb⟩ :
      ∃ cs' opened, OpenClientConnection p ports cs x cs' opened established)
  by_cases he : established = false
  · exact pre cs false hcs hp (by simp [he])
  by_cases hroom : (cs.filter fun c => c.role = .client).length < p.clientCapacity
  · have hcon : TcpConnectionsOk ports (cs ++ [x]) :=
      connectionsOk_append hcs hid hhi hr1 hr2 (by rw [hrole]; exact hlo) (fun _ => hfresh)
    have hpools : PoolsOk p (cs ++ [x]) := by
      obtain ⟨hw, hc, hpr, hor, hpeer⟩ := hp
      have hsame : ∀ b, poolConnections p b (cs ++ [x]) = poolConnections p b cs :=
        fun b => pool_append_same p b cs x (fun ⟨h, _⟩ => by rw [hrole] at h; cases h)
      refine ⟨hw, ?_, by rw [hsame]; exact hpr, by rw [hsame]; exact hor, fun peer hm => by
        rw [hsame]; exact hpeer peer hm⟩
      rw [List.filter_append]
      simp [hrole]
      omega
    exact pre (cs ++ [x]) true hcon hpools (by simp [he, hroom])
  · exact pre cs false hcs hp (by simp [he, hroom])

/-! ## Everything at once -/

/-- A new client: up to four transactions, two retries, no connection yet. -/
def newClient : Client :=
  { maxTransactions := 4, maxRetries := 2, pending := [], connected := false, deviceIdStreams := [] }

theorem newClient_initial : ClientInitial newClient :=
  ⟨⟨⟨by simp [newClient], by decide, by decide, by simp [newClient], by simp [newClient]⟩,
    by simp [newClient], by simp [newClient]⟩, rfl, rfl, rfl⟩

/-- The connection policy: no access control, no marked peers, two
ordinary server connections and one client connection. -/
def demoPolicy : ConnectionPolicy :=
  { securityMode := false, permission := fun _ => none, marked := fun _ => false,
    priorityCapacity := 0, ordinaryCapacity := 2, priorityPeerLimit := fun _ => 0,
    prioritySlots := [], clientCapacity := 1 }

/-- A server connection from 10.0.0.2 and a client connection to 10.0.0.3. -/
def demoConnections : List TcpConnection :=
  [⟨1, 0x0A000002, 502, 40000, .server, 0, false⟩, ⟨2, 0x0A000003, 1025, 502, .client, 1, false⟩]

/-- A read request and its response, each one ADU in one TCP segment. -/
def demoRequestAdu : Adu := ⟨1, 0, 0xFF, [0x03, 0x00, 0x00, 0x00, 0x01]⟩

theorem demoPolicy_wf : demoPolicy.WellFormed :=
  ⟨by simp [demoPolicy], fun peer => by simp [demoPolicy]⟩

theorem demo_connections_ok : TcpConnectionsOk [502] demoConnections := by
  refine ⟨⟨by simp [defaultServerPort], by simp, by simp⟩, by decide, by decide, ?_⟩
  intro c hc
  simp only [demoConnections, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl <;> decide

theorem demo_pools_ok : PoolsOk demoPolicy demoConnections := by
  refine ⟨demoPolicy_wf, by decide, by decide, by decide, ?_⟩
  intro peer hm
  simp [demoPolicy] at hm

/-- The rules of the Modbus documents are satisfiable at once by behaviour
that does the work. A device that starts as a new server ([APP] 6.8.1,
6.9) has, for every request PDU, the step of `serve`, which the server
rules allow, and an allowed step for every request ADU; it answers a read
of a register it has with that register's value. A new client has, for
every event, the step of `act`, which the client rules allow, and sends a
read request on a demand. The configuration meets every connection, port,
address, socket and flow rule of [TCP] 4.1-4.3 and accepts a new peer. -/
theorem modbus_satisfiable :
    ServerInitial demoServer ∧
      (∀ pdu, ServerStep demoServer pdu (serve demoServer pdu).1 (serve demoServer pdu).2) ∧
      (∀ a, ∃ s' rsp, ServerAduStep demoServer a s' rsp) ∧
      (serve demoServer demoRequestAdu.pdu).2 = .normal (.readHoldingRegisters [42]) ∧
      ClientInitial newClient ∧
      (∀ ev, (∀ tg rq op, ev = .demand tg rq op → DemandOk newClient tg rq op) →
        ClientStep newClient ev (act newClient ev).1 (act newClient ev).2) ∧
      (act newClient (.demand .direct (.readHoldingRegisters 0 1))).2 =
        [.send ⟨0, 0, 0xFF, encodeRequest (.readHoldingRegisters 0 1)⟩] ∧
      ListeningPortsOk defaultServerPort [502] ∧ TcpConnectionsOk [502] demoConnections ∧
      PoolsOk demoPolicy demoConnections ∧
      AcceptConnection demoPolicy [502] demoConnections ⟨3, 0x0A000004, 502, 40001, .server, 2, false⟩
        (demoConnections ++ [⟨3, 0x0A000004, 502, 40001, .server, 2, false⟩]) true ∧
      IpConfigurationOk 0x0A000001 0xFF000000 0x0A0000FE ∧
      SocketBuffersOk 4096 4096 65536 ∧ SocketOptionsRecommended true true true ∧
      SeparateFlows [(1, FlowRole.server), (2, FlowRole.client)]
        [(1, false, AduKind.request), (1, true, AduKind.response),
         (2, true, AduKind.request), (2, false, AduKind.response)] ∧
      OneAduPerSegment [encodeAdu demoRequestAdu] ∧
      ClientConnectionLifetime false false false ∧
      AutomaticManagementByDefault false true ∧
      ClientConnectionsMinimal (fun _ => 1) demoConnections ∧
      RebootSourcePortsFresh [1024] demoConnections := by
  refine ⟨demoServer_initial, fun pdu => serve_step _ pdu demoServer_initial.1,
    fun a => serverAdu_total _ a demoServer_initial.1, by cbv, newClient_initial,
    fun ev hd => act_step _ ev (inv_initial newClient_initial) hd, rfl,
    by unfold ListeningPortsOk defaultServerPort; decide, demo_connections_ok, demo_pools_ok, ?_,
    by unfold IpConfigurationOk; decide, by unfold SocketBuffersOk; decide,
    by unfold SocketOptionsRecommended; decide, ?_, ?_, by unfold ClientConnectionLifetime; decide,
    by unfold AutomaticManagementByDefault; decide, ?_, ?_⟩
  · refine ⟨demo_connections_ok, demo_pools_ok, ?_, ?_, rfl, by simp, by decide, by decide, by decide,
      ?_, ?_⟩
    · refine ⟨⟨by simp [defaultServerPort], by simp, by simp⟩, by decide, by decide, ?_⟩
      intro c hc
      simp only [demoConnections, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    · refine ⟨demoPolicy_wf, by decide, by decide, by decide, ?_⟩
      intro peer hm
      simp [demoPolicy] at hm
    · intro c hc
      simp only [demoConnections, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · simp [ConnectionAuthorized, demoPolicy, poolConnections, demoConnections]
  · refine ⟨by decide, ?_⟩
    intro conn sent k hm
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨.server, by simp, rfl⟩
    · exact ⟨.server, by simp, rfl⟩
    · exact ⟨.client, by simp, rfl⟩
    · exact ⟨.client, by simp, rfl⟩
  · refine ⟨[demoRequestAdu], fun a ha => ?_, by simp, fun b hb => hb⟩
    simp only [List.mem_singleton] at ha
    subst ha
    decide
  · intro peer
    simp only [demoConnections, List.filter_cons, List.filter_nil]
    split <;> split <;> simp_all
  · intro c hc
    simp only [demoConnections, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> simp

end Modbus.Witness

end
