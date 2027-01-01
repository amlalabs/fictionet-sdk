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
theorem no_lease_due {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M O Q V W S} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (hq : Quiet asRef cl inst EInst entropy c)
    (due : (∃ L, c.lease = some L ∧ (rch c.now L.expires = true ∨
        (c.phase = .Bound ∧ rch c.now L.t1 = true) ∨ (c.phase = .Renewing ∧ rch c.now L.t2 = true))) ∨
      (∃ L, c.candidate = some L ∧ rch c.now L.expires = true)) : False := by
  have hcalm : Calm c := ⟨hinv.shape.started_le, hinv.now_le⟩
  obtain ⟨t, ht, hk⟩ := lease_due_timer c due
  cases fire_lease_true asRef cl inst EInst entropy c c t (calm_start c hcalm) ht hk false hq

/-- What the client waits for while it sends again is not past. -/
theorem retransmission_ahead {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M O Q V W S} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (waiting : (stateOf asRef inst c g).retryWaiting = true) {w : U64}
    (next : c.next_at = some w) : c.now.val ≤ w.val := by
  obtain ⟨⟨start, count, sent⟩, ctx⟩ := Option.isSome_iff_exists.1 (hinv.ctx_some waiting)
  obtain ⟨-, -, t, same, value⟩ := hinv.retry start count sent ctx
  obtain rfl : t = w := Option.some.inj (same.symm.trans next)
  cases last : (T.map (·.1)).getLast? with
  | none => rw [List.getLast?_eq_none_iff.1 last] at ctx; simp [Dhcp.clientRetryContext] at ctx
  | some r =>
    rw [value]
    exact (hinv.due r last).2.2 (by rw [(hinv.last_state r last).1]; exact waiting) start count sent ctx

/-- What the client waits for with no lease under check is not past. -/
theorem idle_ahead {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M O Q V W S} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (free : c.candidate = none) {w : U64} (wake : idleWakeOf c = some w) : c.now.val ≤ w.val := by
  have again := @retransmission_ahead _ _ _ _ _ _ _ _ OUT asRef inst EInst _ _ _ _ _ _ hinv
  cases phase : c.phase <;>
    simp only [idleWakeOf, phase, stateOf, phaseOf, free, Dhcp.ClientState.retryWaiting]
      at wake again
  case Selecting =>
    split at wake
    · rcases Machines.earliest_or c.choose_at c.next_at with first | first <;> rw [first] at wake
      · exact (hinv.waits.window phase w wake).2
      · exact again (by rfl) wake
    · exact again (by rfl) wake
  case Requesting | Rebooting | Informing => exact again (by rfl) wake
  case Init | InitReboot | Renewing | Rebinding => exact hinv.waits.pause (by simp [phase]) w wake
  all_goals cases wake

/-- What the client waits for because of its lease is a deadline of the lease that `no_lease_due`
rules out once it is reached. -/
theorem lease_wake_due {c : Client B M O Q V W S} (times : ∀ l, c.lease = some l → TimesOk l)
    {w : U64} (wake : leaseWakeOf c = some w) (past : w.val ≤ c.now.val) :
    ∃ L, c.lease = some L ∧ (rch c.now L.expires = true ∨
      (c.phase = .Bound ∧ rch c.now L.t1 = true) ∨ (c.phase = .Renewing ∧ rch c.now L.t2 = true)) := by
  unfold leaseWakeOf at wake
  cases held : c.lease with
  | none => rw [held] at wake; cases wake
  | some L =>
    rw [held] at wake
    have reached {o : Option U64} (same : o = some w) : rch c.now o = true :=
      (rch_iff _ _).2 ⟨w, same, past⟩
    refine ⟨L, rfl, ?_⟩
    cases phase : c.phase <;> rw [phase] at wake <;> dsimp only at wake
    case Bound =>
      rcases Machines.earliest_or (Machines.earliest L.expires L.t2) L.t1 with first | first <;>
        rw [first] at wake
      · rcases Machines.earliest_or L.expires L.t2 with first | first <;> rw [first] at wake
        · exact Or.inl (reached wake)
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          rcases times L held with ⟨before, -⟩ | ⟨-, -, never⟩
          · cases early : L.t1 with
            | none => simp [leaseOf, early, wake, Dhcp.ltT] at before
            | some t =>
              simp only [leaseOf, early, wake, Option.map_some, Dhcp.ltT, decide_eq_true_eq] at before
              exact (rch_iff _ _).2 ⟨t, rfl, by omega⟩
          · simp [leaseOf, wake] at never
      · exact Or.inr (Or.inl ⟨rfl, reached wake⟩)
    case Renewing =>
      rcases Machines.earliest_or L.expires L.t2 with first | first <;> rw [first] at wake
      · exact Or.inl (reached wake)
      · exact Or.inr (Or.inr ⟨rfl, reached wake⟩)
    all_goals exact Or.inl (reached wake)

/-- A client with no timer to fire wakes no earlier than now. -/
theorem wake_ahead {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M O Q V W S} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (hq : Quiet asRef cl inst EInst entropy c) (w : U64) (wake : wakeOf c = some w) :
    c.now.val ≤ w.val := by
  by_contra late
  have past : w.val ≤ c.now.val := by omega
  have calm := no_lease_due asRef cl inst EInst hinv hq
  unfold wakeOf at wake
  cases held : c.candidate with
  | none =>
    simp only [held] at wake
    rcases Machines.earliest_or (leaseWakeOf c) (idleWakeOf c) with first | first <;>
      rw [first] at wake
    · exact calm (Or.inl (lease_wake_due hinv.shape.lease_times wake past))
    · exact late (idle_ahead asRef inst EInst hinv held wake)
  | some l =>
    simp only [held] at wake
    rcases Machines.earliest_or (leaseWakeOf c) l.expires with first | first <;> rw [first] at wake
    · exact calm (Or.inl (lease_wake_due hinv.shape.lease_times wake past))
    · exact calm (Or.inr ⟨l, held, (rch_iff _ _).2 ⟨w, wake, past⟩⟩)

/-- A client with no timer to fire has no deadline of the spec overdue, and wakes no earlier than
now. -/
theorem idle_ok : IdleOk (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c g T hinv hq
  refine ⟨?_, wake_ahead asRef cl inst EInst hinv hq⟩
  intro r hr
  obtain ⟨hs', -⟩ := hinv.last_state r hr
  have hdue := hinv.due r hr
  have hnot : ∀ (x : U64), c.now.val < x.val ∨ rch c.now (some x) = true := by
    intro x
    by_cases hlt : c.now.val < x.val
    · exact Or.inl hlt
    · exact Or.inr ((rch_iff _ _).2 ⟨x, rfl, by omega⟩)
  have hfree := no_lease_due asRef cl inst EInst hinv hq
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
    (hti : Timely c (.Tick ms)) (t : Nat) (hb : Below (wakeOf c) t) : n.val ≤ t := by
  obtain ⟨w, hw, hwt⟩ := hb
  have := hti w hw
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
        exact le_max_of_le_right (tick_le c ms n hn hti _
          (wake_le_t1 c L x hL (phaseOf_bound _ hp) hx))
      · obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
        exact le_max_of_le_right (tick_le c ms n hn hti _
          (wake_le_t2 c L x hL (phaseOf_renewing _ hp) hx))
      · obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
        exact le_max_of_le_right (tick_le c ms n hn hti _ (wake_le_expiry c L x hL hx))
    · intro l t hl ht
      rw [hs'] at hl
      obtain ⟨L, hL, rfl⟩ := state_checking asRef inst c g l hl
      obtain ⟨x, hx, rfl⟩ := map_val_some _ _ ht
      exact le_max_of_le_right (tick_le c ms n hn hti _ (wake_le_candidate c L x hL hx))
    · intro hw start count sent hctx
      rw [hs'] at hw
      obtain ⟨hcn, hp⟩ := state_waiting asRef inst c g hw
      obtain ⟨-, -, t, ⟨ht, htv⟩⟩ := hinv.retry start count sent hctx
      rw [← htv]
      exact tick_le c ms n hn hti _ (wake_le_next c t hcn ht hp)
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
        | waits =>
          have free (h : c.phase ≠ .Requesting ∧ c.phase ≠ .Rebooting) : c.candidate = none :=
            Option.not_isSome_iff_eq_none.1 fun held =>
              (hinv.shape.candidate_phase held).1.elim h.1 h.2
          refine ⟨fun h t next => ?_, fun h t next => ?_⟩ <;> dsimp only at h next ⊢
          · refine tick_le c ms n hn hti _ (wake_le_next c t (free ?_) next ?_) <;>
              rcases h with h | h | h | h <;> simp [h]
          · have offers := (hinv.waits.window h t next).1
            exact ⟨offers, tick_le c ms n hn hti _
              (wake_le_window c t (free (by simp [h])) h offers next)⟩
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
