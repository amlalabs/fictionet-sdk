import SshWork.Decode
import SshWork.Reach
import SshMemory.KexSteps

/-! # Check 5: our own KEXINIT is a configured offer

RFC 4253 section 7.1 negotiation matches the client's name-lists against
our own KEXINIT. That offer is made only by `beginExchange`, from
`Config.offer` at the send epoch; every later change to the exchange keeps
it. `reachable_own` proves this on every reachable state, so the width of
the offer a received KEXINIT is matched against is the width of a
configured offer (`ownOffer_configured`). With `decode_kexinit_names`,
`receive_kexinit_config` bounds a received KEXINIT by configuration and
the bytes of its payload alone. -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace SshSpec.Counted

open Ssh SshSpec SshSpec.Memory

/-- The width of the active exchange's own offer. -/
def ownKey (s : State) : Option Nat := s.exchange.map (fun x => offerWidth x.own)

/-- An exchange step keeps the own offer, ends the exchange, or starts one
from a configured offer. -/
def OwnStep (c : Config) (s t : State) : Prop :=
  ownKey t = ownKey s ∨ ownKey t = none ∨ ∃ e, ownKey t = some (offerWidth (c.offer e))

/-- Every own offer has a configured offer's width. -/
def OwnOk (c : Config) (s : State) : Prop := ∀ w, ownKey s = some w → ∃ e, w = offerWidth (c.offer e)

theorem OwnStep.ok {c : Config} {s t : State} (step : OwnStep c s t) (ok : OwnOk c s) : OwnOk c t := by
  intro w hw
  rcases step with same | gone | ⟨e, fresh⟩
  · exact ok w (same ▸ hw)
  · rw [gone] at hw; cases hw
  · rw [fresh] at hw; cases hw; exact ⟨e, rfl⟩

theorem OwnStep.refl (c : Config) (s : State) : OwnStep c s s := Or.inl rfl

theorem OwnStep.trans {c : Config} {s t u : State} (a : OwnStep c s t) (b : OwnStep c t u) :
    OwnStep c s u := by
  rcases b with same | gone | fresh
  · rw [OwnStep, same]; exact a
  · exact Or.inr (Or.inl gone)
  · exact Or.inr (Or.inr fresh)

theorem own_same {c : Config} {s t : State} (same : t.exchange = s.exchange) : OwnStep c s t := by
  left; simp [ownKey, same]

theorem own_svc {c : Config} {s t : State} (step : Svc s t) : OwnStep c s t := own_same step.1

theorem own_disconnect (c : Config) (s : State) (r : UInt32) : OwnStep c s (disconnect s r) :=
  own_same (disconnect_exchange s r)

theorem own_disconnect_of {c : Config} {s s' : State} (same : s'.exchange = s.exchange)
    (r : UInt32) : OwnStep c s (disconnect s' r) :=
  (own_same same).trans (own_disconnect c s' r)

theorem own_begin (c : Config) (s : State) : OwnStep c s (beginExchange c s) :=
  Or.inr (Or.inr ⟨s.sendEpoch, rfl⟩)

theorem own_finish (c : Config) (s : State) : OwnStep c s (finishExchange s) := by
  unfold finishExchange
  split
  · split
    · exact Or.inr (Or.inl rfl)
    · exact OwnStep.refl c s
  · exact OwnStep.refl c s

/-- Replacing the exchange by a record update of itself keeps the offer. -/
theorem own_with {c : Config} {s t : State} {x y : Exchange} (hx : s.exchange = some x)
    (hy : t.exchange = some y) (same : y.own = x.own) : OwnStep c s t := by
  left; simp [ownKey, hx, hy, same]

theorem own_dh (c : Config) (s : State) (e : Int) : OwnStep c s (receiveDh c s e) := by
  unfold receiveDh
  split
  · exact own_disconnect c s 2
  · rename_i x hx
    split
    · exact own_disconnect c s 2
    · split
      · exact own_disconnect c s 2
      · split
        · exact own_with hx rfl rfl
        · split
          · exact own_disconnect c s 2
          · split
            · exact own_disconnect c s 3
            · dsimp only
              split
              · exact own_disconnect c s 3
              · split
                · exact own_disconnect c s 3
                · exact own_with hx rfl rfl

theorem own_kexinit (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    OwnStep c s (receiveKexinit c s k payload) := by
  have first : OwnStep c s (if s.exchange.isNone then beginExchange c s else s) := by
    split
    · exact own_begin c s
    · exact OwnStep.refl c s
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at first ⊢
  have second : OwnStep c u (firstKexinitRefused u k).2 := own_same (by simp)
  generalize firstKexinitRefused u k = f at second ⊢
  obtain ⟨r, v⟩ := f
  refine first.trans (second.trans ?_)
  dsimp only
  split
  · exact own_disconnect c v 2
  · split
    · exact own_disconnect c v 3
    · rename_i x hx
      split
      · exact own_disconnect c v 2
      · split
        · exact own_disconnect c v 3
        · exact own_with hx rfl rfl

theorem own_newkeys (c : Config) (s : State) : OwnStep c s (receiveNewkeys s) := by
  unfold receiveNewkeys
  split
  · exact own_disconnect c s 2
  · rename_i x hx
    split
    · exact own_disconnect c s 2
    · split
      · exact own_disconnect c s 2
      · refine OwnStep.trans ?_ (own_finish c _)
        exact own_with hx rfl rfl

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem own_receiveMessage (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : OwnStep c s (receiveMessage c s p seq e) := by
  rcases p with ⟨m, payload⟩
  cases m <;> simp only [receiveMessage]
  all_goals first
    | exact own_svc (svc_stop _ _)
    | exact own_kexinit c _ _ _
    | exact own_dh c _ _
    | exact own_newkeys c _
    | exact OwnStep.refl c _
    | (split <;> exact own_same rfl)
    | exact own_same rfl

theorem own_receive (c : Config) (s : State) (p : Received) : OwnStep c s (SshSpec.receive c s p) := by
  have packet : OwnStep c s (receivePacket c s p) := by
    apply receivePacket_cases c s p (fun t => OwnStep c s t)
    · exact own_disconnect_of rfl 2
    · intro x hx _
      exact own_with hx rfl rfl
    · exact (own_same rfl).trans (own_receiveMessage c _ _ _ _)
  rw [SshSpec.receive]
  refine packet.trans ?_
  unfold rekeyOnReceipt
  split
  · exact own_begin c _
  · exact OwnStep.refl c _

end

theorem own_sent (c : Config) (s : State) (m : Message) : OwnStep c s (sentEffects c s m) := by
  cases m
  case kexinit k =>
    simp only [sentEffects]
    have mark : OwnStep c s { s with exchange := s.exchange.map (fun x =>
        { x with ownSent := true, pendingDh := none }) } := by
      left; simp only [ownKey, Option.map_map]; rfl
    split
    · exact mark
    · exact mark.trans (own_dh c _ _)
  case kexdhReply =>
    simp only [sentEffects]
    left; simp only [ownKey, Option.map_map]; rfl
  case newkeys =>
    simp only [sentEffects]
    split
    · exact OwnStep.refl c s
    · rename_i x hx
      refine OwnStep.trans ?_ (own_finish c _)
      exact own_with hx rfl rfl
  case disconnect => simp only [sentEffects]; exact own_svc (svc_stop _ _)
  case userauthFailure =>
    simp only [sentEffects]
    repeat' first
      | exact own_disconnect_of rfl _
      | exact own_same rfl
      | split
  all_goals simp only [sentEffects]
  all_goals repeat' first
    | exact own_same rfl
    | (unfold putChannel; exact own_same rfl)
    | split

theorem own_flushTransport (c : Config) (s : State) : OwnStep c s (flushTransport c s) := by
  unfold flushTransport
  split
  · exact OwnStep.refl c s
  · exact (own_same rfl).trans (own_sent c _ _)

theorem own_flushService (c : Config) (s : State) : OwnStep c s (flushService c s) := by
  unfold flushService
  split
  · exact OwnStep.refl c s
  · exact (own_same rfl).trans (own_sent c _ _)

theorem own_tick (c : Config) (s : State) (elapsed : Nat) : OwnStep c s (tick c s elapsed) := by
  have bump : OwnStep c s { s with now := s.now + elapsed } := own_same rfl
  unfold tick
  dsimp only
  split
  · exact bump.trans (own_disconnect c _ _)
  · split
    · exact bump.trans (own_begin c _)
    · exact bump

theorem own_transmitted (c : Config) (s : State) (epoch bytes : Nat) :
    OwnStep c s (transmitted c s epoch bytes) := by
  unfold transmitted
  dsimp only
  have bump : ∀ t : State, t.exchange = s.exchange → OwnStep c s t := fun _ h => own_same h
  split
  · split
    · exact (bump _ rfl).trans (own_begin c _)
    · exact bump _ rfl
  · split
    · exact (bump _ rfl).trans (own_begin c _)
    · exact bump _ rfl

theorem step_own {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t) :
    OwnStep c s t := by
  cases step
  case receive => exact own_receive c s _
  case process => exact own_svc (svc_process c s)
  case rekey => exact own_begin c s
  case flushTransport => exact own_flushTransport c s
  case flushService => exact own_flushService c s
  case transmitted => exact own_transmitted c s _ _
  case tick => exact own_tick c s _
  case answerOpen => exact own_svc (svc_answerOpen _ _ _ _ _)
  case answerGlobal => exact own_svc (svc_answerGlobal _ _ _ _)
  case answerRequest => exact own_svc (svc_answerRequest _ _ _ _)
  case openLocal => exact own_svc (svc_openLocal _ _ _ _)
  case channelRequest => exact own_svc (svc_localRequest _ _ _ _ _)
  case sendData => exact own_same rfl
  case closeChannel => exact own_svc (svc_closeChannel _ _)
  case closeAfterExit => exact own_svc (svc_closeChannel _ _)
  case read => exact own_svc (svc_readData _ _ _)
  case programExit => exact own_svc (svc_reportExit _ _ _)
  case transportLost => exact own_svc (svc_stop _ _)
  all_goals first
    | exact own_disconnect c _ _
    | exact own_same rfl

theorem reachable_own {c : Config} {s : State} (reachable : Capacity.Steps c (initial c) s) :
    OwnOk c s := by
  induction reachable with
  | refl => intro w hw; simp [ownKey, initial] at hw
  | tail _ edge ih =>
    obtain ⟨i, o, step⟩ := edge
    cases step with
    | step _ _ _ hs => exact (step_own hs).ok ih
    | refused | emptyTransport | emptyNotice => exact ih
    | silentFailure _ _ _ _ _ _ _ hs => exact ((step_own hs).trans (own_same rfl)).ok ih

/-- RFC 4253 section 7.1: on every reachable state the offer a received
KEXINIT is negotiated against has the width of a configured offer. -/
theorem ownOffer_configured {c : Config} {s : State} (reachable : Capacity.Steps c (initial c) s) :
    ∃ e, offerWidth (ownOffer c s) = offerWidth (c.offer e) := by
  unfold ownOffer
  split
  · rename_i x hx
    exact reachable_own reachable (offerWidth x.own) (by simp [ownKey, hx])
  · exact ⟨s.sendEpoch, rfl⟩

/-- Check 5 for a received KEXINIT, in configuration and payload bytes: on
every reachable state, the receive step's work is linear in the bytes of
the payload the KEXINIT was decoded from, times the width of a configured
offer. -/
theorem receive_kexinit_config {c : Config} {s : State} {payload : Bytes} {k : KexInit}
    (reachable : Capacity.Steps c (initial c) s)
    (decoded : Ssh.decodeMsg (Interface.recvCtx s payload) payload = .ok (.kexinit k)) :
    ∃ e, receiveBound c s (.kexinit k) ≤
      4 * (offerWidth (c.offer e) + 25) * (payload.length + 1) +
        56 * offerWidth (c.offer e) + payload.length + 50 := by
  obtain ⟨e, same⟩ := ownOffer_configured reachable
  exact ⟨e, same ▸ receive_kexinit_per_byte decoded⟩

#print axioms reachable_own
#print axioms receive_kexinit_config

end SshSpec.Counted
