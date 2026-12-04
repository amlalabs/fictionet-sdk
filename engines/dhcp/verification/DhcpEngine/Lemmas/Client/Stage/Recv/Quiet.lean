import DhcpEngine.Lemmas.Client.Stage.Recv.Round

/-! # A receive starts where the pump settled

`ReceiveOk` runs from a client the pump left with no timer to fire
(`Quiet`), with room for an output (`Client.room`). Then no timer is due at
all (`quiet_timer_none`): every lease deadline is still ahead, and so is the
retransmission moment of an exchange with no lease under check
(`none_facts`). Read through `stateOf`, a message taken at the client's
clock is therefore not one `Dhcp.ClientExpiryMust` or
`Dhcp.ClientTimersMust` forbids (`quiet_expiry`, `quiet_timers`), and comes
before the retransmission deadline of the outstanding exchange
(`quiet_deadline`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

section Quiet

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- With room for an output, a client with no timer to fire has no timer
due. -/
theorem quiet_timer_none (entropy : E) (c : Client B M V D W S OFFERS OUT) (hcalm : Calm c)
    (hroom : Client.output_room asRef cl inst c = ok true)
    (hq : Quiet asRef cl inst EInst entropy c) : timerOf c = none := by
  cases ht : timerOf c with
  | none => rfl
  | some t =>
    exfalso
    have hs := calm_start c hcalm
    cases hk : leaseKind t with
    | true =>
      have := fire_lease_true asRef cl inst EInst entropy c c t hs ht hk false hq
      cases this
    | false =>
      unfold Quiet at hq
      rw [fire_eq_some asRef cl inst EInst entropy c t hs ht] at hq
      cases t <;> simp only [leaseKind, Bool.true_eq_false] at hk <;>
        simp only [fireBody] at hq <;> unfold Client.fire_ordinary at hq <;>
        rw [hroom, bind_ok] at hq <;> simp only [↓reduceIte] at hq
      · obtain ⟨row, -, hq⟩ := bind_ok_inv _ _ _ hq
        split at hq
        · obtain ⟨c1, -, hq⟩ := bind_ok_inv _ _ _ hq
          simp at hq
        · simp at hq
      all_goals
        obtain ⟨c1, -, hq⟩ := bind_ok_inv _ _ _ hq
        simp at hq

/-- What no due timer says: no lease deadline has come, none of the lease
under check, and, with no lease under check, no retransmission moment in a
phase that has one. -/
theorem none_facts (c : Client B M V D W S OFFERS OUT) (h : timerOf c = none) :
    (∀ l, c.lease = some l → rch c.now l.expires = false ∧
      (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false)) ∧
    (∀ l, c.candidate = some l → rch c.now l.expires = false) ∧
    (c.candidate = none → retryOf c ≠ none → rch c.now c.next_at = false) := by
  have hfree : ∀ h0 : (∃ L, c.lease = some L ∧ (rch c.now L.expires = true ∨
        (c.phase = .Bound ∧ rch c.now L.t1 = true) ∨ (c.phase = .Renewing ∧ rch c.now L.t2 = true))) ∨
      (∃ L, c.candidate = some L ∧ rch c.now L.expires = true), False := by
    intro h0
    obtain ⟨t, ht, -⟩ := lease_due_timer c h0
    rw [h] at ht; cases ht
  refine ⟨fun l hl => ⟨?_, fun hp => ?_, fun hp => ?_⟩, fun l hl => ?_, fun hc hr => ?_⟩
  · cases hx : rch c.now l.expires
    · rfl
    · exact (hfree (Or.inl ⟨l, hl, Or.inl hx⟩)).elim
  · cases hx : rch c.now l.t1
    · rfl
    · exact (hfree (Or.inl ⟨l, hl, Or.inr (Or.inl ⟨hp, hx⟩)⟩)).elim
  · cases hx : rch c.now l.t2
    · rfl
    · exact (hfree (Or.inl ⟨l, hl, Or.inr (Or.inr ⟨hp, hx⟩)⟩)).elim
  · cases hx : rch c.now l.expires
    · rfl
    · exact (hfree (Or.inr ⟨l, hl, hx⟩)).elim
  · cases hn : rch c.now c.next_at
    · rfl
    · exfalso
      have hlx : ∀ l, c.lease = some l → rch c.now l.expires = false ∧
          (c.phase = .Bound → rch c.now l.t1 = false) ∧
          (c.phase = .Renewing → rch c.now l.t2 = false) := by
        intro l hl
        refine ⟨?_, fun hp => ?_, fun hp => ?_⟩
        · cases hx : rch c.now l.expires
          · rfl
          · exact (hfree (Or.inl ⟨l, hl, Or.inl hx⟩)).elim
        · cases hx : rch c.now l.t1
          · rfl
          · exact (hfree (Or.inl ⟨l, hl, Or.inr (Or.inl ⟨hp, hx⟩)⟩)).elim
        · cases hx : rch c.now l.t2
          · rfl
          · exact (hfree (Or.inl ⟨l, hl, Or.inr (Or.inr ⟨hp, hx⟩)⟩)).elim
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hr
      have hsome : ∃ t', timerOf c = some t' := by
        unfold timerOf candOf
        cases hl : c.lease with
        | none =>
          rw [hc]
          unfold afterOf idleOf
          cases hp : c.phase <;> simp only [hn, ↓reduceIte, Bool.false_eq_true] <;>
            first
            | exact ⟨t, ht⟩
            | (split_ifs <;> first | exact ⟨_, rfl⟩ | exact ⟨t, ht⟩)
        | some l =>
          obtain ⟨hx, -, -⟩ := hlx l hl
          dsimp only
          rw [hx, hc]
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold afterOf idleOf
          cases hp : c.phase <;> simp only [hn, ↓reduceIte, Bool.false_eq_true] <;>
            first
            | exact ⟨t, ht⟩
            | (split_ifs <;> first | exact ⟨_, rfl⟩ | exact ⟨t, ht⟩)
      obtain ⟨t', ht'⟩ := hsome
      rw [h] at ht'; cases ht'

/-- A moment not reached is ahead of the clock. -/
theorem lt_of_rch_false (now x : U64) (h : rch now (some x) = false) : now.val < x.val := by
  by_contra hc
  have : rch now (some x) = true := (rch_iff _ _).2 ⟨x, rfl, by omega⟩
  rw [h] at this; cases this

/-- A message at the client's clock with no lease deadline come is not one
the expiry rule forbids. -/
theorem quiet_expiry (c : Client B M V D W S OFFERS OUT) (g : Ghost) (e : Dhcp.ClientEvent)
    (he : e.time = c.now.val)
    (hl : ∀ l, c.lease = some l → rch c.now l.expires = false) :
    Dhcp.ClientExpiryMust (stateOf asRef inst c g) e := by
  intro l x _ hsl hx hle
  exfalso
  obtain ⟨L, hL, rfl⟩ := state_lease asRef inst c g l hsl
  obtain ⟨y, hy, rfl⟩ := map_val_some _ _ hx
  have := lt_of_rch_false c.now y (by rw [← hy]; exact hl L hL)
  omega

/-- Nor one the T1 and T2 rule forbids, whatever state it leads to. -/
theorem quiet_timers (c : Client B M V D W S OFFERS OUT) (g : Ghost) (e : Dhcp.ClientEvent)
    (s' : Dhcp.ClientState) (he : e.time = c.now.val)
    (hl : ∀ l, c.lease = some l →
      (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false)) :
    Dhcp.ClientTimersMust (stateOf asRef inst c g) e s' := by
  refine ⟨fun l t hp hsl _ ht hle => ?_, fun l t hp hsl _ ht hle => ?_⟩
  · exfalso
    obtain ⟨L, hL, rfl⟩ := state_lease asRef inst c g l hsl
    obtain ⟨y, hy, rfl⟩ := map_val_some _ _ ht
    have := lt_of_rch_false c.now y (by rw [← hy]; exact (hl L hL).1 (phaseOf_bound _ hp))
    omega
  · exfalso
    obtain ⟨L, hL, rfl⟩ := state_lease asRef inst c g l hsl
    obtain ⟨y, hy, rfl⟩ := map_val_some _ _ ht
    have := lt_of_rch_false c.now y (by rw [← hy]; exact (hl L hL).2 (phaseOf_renewing _ hp))
    omega

/-- A waiting client whose retransmission moment has not come is before
the deadline of its outstanding exchange. -/
theorem quiet_deadline {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hn : c.candidate = none → retryOf c ≠ none → rch c.now c.next_at = false) :
    (stateOf asRef inst c g).retryWaiting = true → ∀ start count sent,
      Dhcp.clientRetryContext (T.map (·.1)) = some (start, count, sent) →
      c.now.val < sent + pol count ((srcOf EInst entropy T).jitter start count) := by
  intro hw start count sent hctx
  obtain ⟨hcn, hb, hi, hs⟩ := state_waiting asRef inst c g hw
  obtain ⟨-, -, t, ⟨ht, htv⟩⟩ := hinv.retry start count sent hctx
  have hr : retryOf c ≠ none := by
    unfold retryOf
    cases hp : c.phase <;> simp_all <;> split_ifs <;> simp
  have := lt_of_rch_false c.now t (by rw [← ht]; exact hn hcn hr)
  omega

end Quiet

end DhcpClientRecv
