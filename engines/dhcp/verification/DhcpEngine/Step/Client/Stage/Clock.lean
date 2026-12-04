import DhcpEngine.Lemmas.Client.Stage.Timers.Parts

/-! # The stages that make no step: the clock, a drain, an idle client

`TickOk`: the clock moves to a moment no later than the wake moment the
client asked for (`Timely`), so no deadline of the spec is passed and the
pump that follows settles. `DrainOk`: an output taken changes nothing the
spec sees. `IdleOk`: a client with no timer to fire has no lease deadline
reached, since a lease timer that is due always fires
(`fire_lease_true`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientTimers

open DhcpClientView

theorem map_val_some {ty : UScalarTy} (o : Option (UScalar ty)) (t : Nat)
    (h : o.map (·.val) = some t) : ∃ x, o = some x ∧ x.val = t := by
  cases o with
  | none => simp at h
  | some x => exact ⟨x, rfl, by simpa using h⟩

theorem phaseOf_bound (p : Phase) (h : phaseOf p = .bound) : p = .Bound := by
  cases p <;> first | rfl | (simp [phaseOf] at h)

theorem phaseOf_renewing (p : Phase) (h : phaseOf p = .renewing) : p = .Renewing := by
  cases p <;> first | rfl | (simp [phaseOf] at h)

section Clock

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The fields `Shape` reads include the clock only through the process
start and the lease origin, which stay at or before it. -/
theorem shape_now (c : Client B M V D W S OFFERS OUT) (n : U64) (h : Shape asRef c)
    (hle : c.started_at.val ≤ n.val) (hreq : c.request_at.val ≤ n.val) :
    Shape asRef { c with now := n } :=
  { h with started_le := hle, request_le := hreq }

/-- The fields `Shape` reads do not include the output queue. -/
theorem shape_outputs (c : Client B M V D W S OFFERS OUT) (q : fictionet_core.queue.Queue (Output B) OUT)
    (ra : Usize) (h : Shape asRef c) : Shape asRef { c with outputs := q, release_ahead := ra } :=
  { h with started_le := h.started_le }

/-- The lease read through `stateOf`. -/
theorem state_lease (c : Client B M V D W S OFFERS OUT) (g : Ghost) (l : Dhcp.Lease)
    (h : (stateOf asRef inst c g).lease = some l) : ∃ L, c.lease = some L ∧ leaseOf L = l := by
  simp only [stateOf] at h
  cases hc : c.lease with
  | none => rw [hc] at h; cases h
  | some L => rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨L, rfl, h⟩

/-- The lease under check read through `stateOf`. -/
theorem state_checking (c : Client B M V D W S OFFERS OUT) (g : Ghost) (l : Dhcp.Lease)
    (h : (stateOf asRef inst c g).checking = some l) : ∃ L, c.candidate = some L ∧ leaseOf L = l := by
  simp only [stateOf] at h
  cases hc : c.candidate with
  | none => rw [hc] at h; cases h
  | some L => rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨L, rfl, h⟩

/-- A waiting exchange: no lease under check, in a phase with a
retransmission moment. -/
theorem state_waiting (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (h : (stateOf asRef inst c g).retryWaiting = true) :
    c.candidate = none ∧ c.phase ≠ .Bound ∧ c.phase ≠ .Informed ∧ c.phase ≠ .Stopped := by
  simp only [Dhcp.ClientState.retryWaiting, stateOf, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨hp, hc⟩ := h
  refine ⟨?_, ?_⟩
  · cases hcc : c.candidate with
    | none => rfl
    | some _ => rw [hcc] at hc; cases hc
  · cases hph : c.phase <;> rw [hph] at hp <;> simp [phaseOf] at hp ⊢

/-- A due lease deadline is a lease timer. -/
theorem lease_due_timer (c : Client B M V D W S OFFERS OUT)
    (h : (∃ L, c.lease = some L ∧ (rch c.now L.expires = true ∨
        (c.phase = .Bound ∧ rch c.now L.t1 = true) ∨ (c.phase = .Renewing ∧ rch c.now L.t2 = true))) ∨
      (∃ L, c.candidate = some L ∧ rch c.now L.expires = true)) :
    ∃ t, timerOf c = some t ∧ leaseKind t = true := by
  unfold timerOf candOf
  rcases h with ⟨L, hL, hd⟩ | ⟨L, hL, hd⟩
  · rw [hL]
    by_cases hx : rch c.now L.expires = true
    · exact ⟨.Expire, by simp [hx], rfl⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      rcases hd with hd | ⟨hp, hd⟩ | ⟨hp, hd⟩
      · exact absurd hd hx
      · cases hcc : c.candidate with
        | none => exact ⟨.Renew, by simp [afterOf, hp, hd], rfl⟩
        | some l' =>
          by_cases hy : rch c.now l'.expires = true
          · exact ⟨.CandidateExpire, by simp [hy], rfl⟩
          · exact ⟨.Renew, by simp [hy, afterOf, hp, hd], rfl⟩
      · cases hcc : c.candidate with
        | none => exact ⟨.Rebind, by simp [afterOf, hp, hd], rfl⟩
        | some l' =>
          by_cases hy : rch c.now l'.expires = true
          · exact ⟨.CandidateExpire, by simp [hy], rfl⟩
          · exact ⟨.Rebind, by simp [hy, afterOf, hp, hd], rfl⟩
  · cases hlc : c.lease with
    | none => exact ⟨.CandidateExpire, by simp [hL, hd], rfl⟩
    | some l =>
      by_cases hx : rch c.now l.expires = true
      · exact ⟨.Expire, by simp [hx], rfl⟩
      · exact ⟨.CandidateExpire, by simp [hx, hL, hd], rfl⟩

/-- A client with no timer to fire has no lease deadline reached. -/
theorem idle_ok : IdleOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c g T hinv hq r hr
  have hcalm : Calm c := ⟨hinv.shape.started_le, hinv.now_le⟩
  obtain ⟨hs', -⟩ := hinv.last_state r hr
  have hdue := hinv.due r hr
  have hno : ∀ t, timerOf c = some t → leaseKind t = false := by
    intro t ht
    cases hk : leaseKind t
    · rfl
    · have := fire_lease_true asRef cl inst EInst entropy c c t (calm_start c hcalm) ht hk false hq
      cases this
  have hnot : ∀ (x : U64), c.now.val < x.val ∨ rch c.now (some x) = true := by
    intro x
    by_cases hlt : c.now.val < x.val
    · exact Or.inl hlt
    · exact Or.inr ((rch_iff _ _).2 ⟨x, rfl, by omega⟩)
  have hfree : ∀ h0 : (∃ L, c.lease = some L ∧ (rch c.now L.expires = true ∨
        (c.phase = .Bound ∧ rch c.now L.t1 = true) ∨ (c.phase = .Renewing ∧ rch c.now L.t2 = true))) ∨
      (∃ L, c.candidate = some L ∧ rch c.now L.expires = true), False := by
    intro h0
    obtain ⟨t, ht, hk⟩ := lease_due_timer c h0
    rw [hno t ht] at hk; cases hk
  refine ⟨?_, ?_, hdue.2.2⟩
  · intro l hl
    rw [hs'] at hl ⊢
    obtain ⟨L, hL, rfl⟩ := state_lease asRef inst c g l hl
    refine ⟨fun hp t ht => ?_, fun hp t ht => ?_, fun _ t ht => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
      rcases hnot x with h1 | h1
      · exact h1
      · rw [← hx] at h1
        exact (hfree (Or.inl ⟨L, hL, Or.inr (Or.inl ⟨phaseOf_bound _ hp, h1⟩)⟩)).elim
    · obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
      rcases hnot x with h1 | h1
      · exact h1
      · rw [← hx] at h1
        exact (hfree (Or.inl ⟨L, hL, Or.inr (Or.inr ⟨phaseOf_renewing _ hp, h1⟩)⟩)).elim
    · obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
      rcases hnot x with h1 | h1
      · exact h1
      · rw [← hx] at h1
        exact (hfree (Or.inl ⟨L, hL, Or.inl h1⟩)).elim
  · intro l t hl ht
    rw [hs'] at hl
    obtain ⟨L, hL, rfl⟩ := state_checking asRef inst c g l hl
    obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
    rcases hnot x with h1 | h1
    · exact h1
    · rw [← hx] at h1
      exact (hfree (Or.inr ⟨L, hL, h1⟩)).elim

/-- The wake moment bounds the clock a timely tick moves to. -/
theorem tick_le (c : Client B M V D W S OFFERS OUT) (ms n : U64) (hn : n.val = c.now.val + ms.val)
    (hti : Timely asRef cl inst c (.Tick ms)) (t : Nat) (hb : Below (wakeOf c) t) : n.val ≤ t := by
  obtain ⟨w, hw, hwt⟩ := hb
  have := hti w (by rw [wake_eq asRef cl inst c, hw])
  omega

/-- The clock moves: no step, and nothing the spec requires by then is
missed. -/
theorem tick_ok : TickOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c g T ms n hinv _ hn hn62 hti
  have hle : c.now.val ≤ n.val := by omega
  have hdue : DueLe (srcOf EInst entropy T) (T.map (·.1)) n.val := by
    intro r hr
    obtain ⟨hs', -⟩ := hinv.last_state r hr
    have hd := hinv.due r hr
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      rw [hs'] at hl ⊢
      obtain ⟨L, hL, rfl⟩ := state_lease asRef inst c g l hl
      refine ⟨fun hp t ht => ?_, fun hp t ht => ?_, fun _ t ht => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
        exact le_max_of_le_right (tick_le asRef cl inst c ms n hn hti _
          (wake_le_t1 c L x hL (phaseOf_bound _ hp) hx))
      · obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
        exact le_max_of_le_right (tick_le asRef cl inst c ms n hn hti _
          (wake_le_t2 c L x hL (phaseOf_renewing _ hp) hx))
      · obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
        exact le_max_of_le_right (tick_le asRef cl inst c ms n hn hti _ (wake_le_expiry c L x hL hx))
    · intro l t hl ht
      rw [hs'] at hl
      obtain ⟨L, hL, rfl⟩ := state_checking asRef inst c g l hl
      obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
      exact le_max_of_le_right (tick_le asRef cl inst c ms n hn hti _ (wake_le_candidate c L x hL hx))
    · intro hw start count sent hctx
      rw [hs'] at hw
      obtain ⟨hcn, hp⟩ := state_waiting asRef inst c g hw
      obtain ⟨-, -, t, ht, htv⟩ := hinv.retry start count sent hctx
      rw [← htv]
      exact tick_le asRef cl inst c ms n hn hti _ (wake_le_next c t hcn ht hp)
  have hinv' : Inv asRef inst EInst config vals entropy { c with now := n } g T :=
    { hinv with
      shape := shape_now asRef c n hinv.shape (le_trans hinv.shape.started_le hle)
        (le_trans hinv.shape.request_le hle)
      last_state := fun r hr => ⟨(hinv.last_state r hr).1, le_trans (hinv.last_state r hr).2 hle⟩
      due := hdue
      now_le := hn62 }
  exact ⟨hinv', settles3 asRef cl inst EInst entropy _ ⟨le_trans hinv.shape.started_le hle, hn62⟩⟩

/-- An output taken: no step; the queue holds one item less. -/
theorem drain_ok : DrainOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c g T x q ra hinv _ _ hpop _
  obtain ⟨q', hq', hhold⟩ := QueueProofs.pop_spec c.outputs (itemsOf c.outputs) hinv.queue
  rw [hpop] at hq'
  simp only [Result.ok.injEq, Prod.mk.injEq] at hq'
  obtain ⟨hx, rfl⟩ := hq'
  have hit : itemsOf q = (itemsOf c.outputs).tail := items_of_holds q _ hhold
  have hinv' : Inv asRef inst EInst config vals entropy { c with outputs := q, release_ahead := ra } g T :=
    { hinv with
      shape := shape_outputs asRef c q ra hinv.shape
      queue := by rw [hit]; exact hhold
      queue_room := by
        have := hinv.queue_room
        rw [hit, List.length_tail]
        show (itemsOf c.outputs).length - 1 + unchecked c ≤ OUT.val
        omega }
  exact ⟨hinv', settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩

end Clock

end DhcpClientTimers
