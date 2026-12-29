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

section Clock

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)


/-- A client with no timer to fire has no lease deadline reached. -/
theorem idle_ok : IdleOk (OUT := OUT) asRef cl inst EInst := by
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
theorem tick_le (c : Client B M O Q V W S) (ms n : U64) (hn : n.val = c.now.val + ms.val)
    (hti : Timely asRef cl inst c (.Tick ms)) (t : Nat) (hb : Below (wakeOf c) t) : n.val ≤ t := by
  obtain ⟨w, hw, hwt⟩ := hb
  have := hti w (by rw [wake_eq asRef cl inst c, hw])
  omega

/-- The clock moves: no step, and nothing the spec requires by then is
missed. -/
theorem tick_ok : TickOk (OUT := OUT) asRef cl inst EInst := by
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
      obtain ⟨-, -, t, ⟨ht, htv⟩⟩ := hinv.retry start count sent hctx
      rw [← htv]
      exact tick_le asRef cl inst c ms n hn hti _ (wake_le_next c t hcn ht hp)
  have hinv' : Inv asRef inst OUT EInst config vals entropy { c with now := n } g T :=
    DhcpClientInvFrame.inv_frame asRef inst EInst hinv [.now]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
      (by
        intro f hf
        cases f with
        | shape =>
          exact shape_now asRef inst c n hinv.shape (le_trans hinv.shape.started_le hle)
            (le_trans hinv.shape.request_le hle)
        | lastState =>
          exact fun r hr => ⟨(hinv.last_state r hr).1, le_trans (hinv.last_state r hr).2 hle⟩
        | due => exact hdue
        | nowLe => exact hn62
        | _ => exact absurd hf (by decide))
  exact ⟨hinv', settles3 asRef cl inst EInst entropy _ ⟨le_trans hinv.shape.started_le hle, hn62⟩⟩

/-- An output taken: no step; the queue holds one item less. -/
theorem drain_ok : DrainOk (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c g T x q ra hinv _ _ hpop _
  obtain ⟨q', hq', hhold⟩ := RingProofs.pop_spec hinv.queue.1 hinv.queue.2
  rw [hpop] at hq'
  simp only [Result.ok.injEq, Prod.mk.injEq] at hq'
  obtain ⟨hx, rfl⟩ := hq'
  have hhold : Queued inst OUT q (itemsOf inst c.outputs).tail := ⟨hinv.queue.1, hhold⟩
  have hit : itemsOf inst q = (itemsOf inst c.outputs).tail := itemsOf_of_queued hhold
  have hinv' : Inv asRef inst OUT EInst config vals entropy { c with outputs := q, release_ahead := ra } g T :=
    DhcpClientInvFrame.inv_frame asRef inst EInst hinv [.outputs, .releaseAhead]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
      (by
        intro f hf
        cases f with
        | queue =>
          dsimp only [DhcpClientInvFrame.Fld.holds]
          rw [hit]; exact hhold
        | queueRoom =>
          dsimp only [DhcpClientInvFrame.Fld.holds]
          have := hinv.queue_room
          rw [hit, List.length_tail]
          show (itemsOf inst c.outputs).length - 1 + unchecked c ≤ OUT
          omega
        | _ => exact absurd hf (by decide))
  exact ⟨hinv', settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩

end Clock

end DhcpClientTimers
