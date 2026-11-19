import SshMemory.KexSteps
import SshCapacity

/-! The transport queue holds only transport messages.

RFC 4253 sections 7-11: the transport queue receives the exchange's
KEXINIT, KEXDH_REPLY and NEWKEYS, UNIMPLEMENTED replies and the generic
IGNORE and DEBUG messages (`transportKind`); every service and connection
message goes to the service queue. `reachable_kinds`: this holds in every
state the engine reaches. A flush of the transport queue therefore never
sends a message whose effects touch the service or connection tables. -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace SshSpec.Memory

open Ssh SshSpec

def KindsOk (s : State) : Prop := s.transportReady.all transportKind = true

theorem Svc.kinds {s t : State} (step : Svc s t) (h : KindsOk s) : KindsOk t :=
  step.2.2.2.2.2 h

theorem kinds_same {s t : State} (ht : t.transportReady = s.transportReady) (h : KindsOk s) :
    KindsOk t := by
  unfold KindsOk; rw [ht]; exact h

theorem kinds_append {s t : State} {ms : List Message}
    (ht : t.transportReady = s.transportReady ++ ms) (hms : ms.all transportKind = true)
    (h : KindsOk s) : KindsOk t := by
  unfold KindsOk at h ⊢; rw [ht, List.all_append, h, hms]; rfl

theorem kinds_stop (s : State) (r : UInt32) : KindsOk (stop s r) := by
  simp [KindsOk]

theorem kinds_disconnect (s : State) (r : UInt32) : KindsOk (disconnect s r) := by
  simp [KindsOk]

theorem kinds_begin {c : Config} {s : State} (h : KindsOk s) : KindsOk (beginExchange c s) :=
  kinds_append (ms := [.kexinit _]) rfl rfl h

theorem kinds_receiveKexinit {c : Config} {s : State} (h : KindsOk s) (k : KexInit)
    (payload : Bytes) : KindsOk (receiveKexinit c s k payload) := by
  have started : KindsOk (if s.exchange.isNone then beginExchange c s else s) := by
    split
    · exact kinds_begin h
    · exact h
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at started ⊢
  repeat' split
  all_goals first
    | exact kinds_disconnect _ _
    | exact kinds_same rfl started

/-- RFC 4253 section 8: the answer queues the reply and NEWKEYS. -/
theorem kinds_receiveDh {c : Config} {s : State} (h : KindsOk s) (e : Int) :
    KindsOk (receiveDh c s e) := by
  unfold receiveDh
  repeat' (split <;> try dsimp only)
  all_goals first
    | exact kinds_disconnect _ _
    | exact kinds_same rfl h
    | exact kinds_append (ms := [.kexdhReply _ _ _, .newkeys]) rfl rfl h

theorem kinds_finishExchange {s : State} (h : KindsOk s) : KindsOk (finishExchange s) := by
  unfold finishExchange
  repeat' split
  all_goals exact kinds_same rfl h

theorem kinds_receiveNewkeys {s : State} (h : KindsOk s) : KindsOk (receiveNewkeys s) := by
  unfold receiveNewkeys
  repeat' split
  all_goals first
    | exact kinds_disconnect _ _
    | exact kinds_finishExchange (kinds_same rfl h)

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem kinds_receive {c : Config} {s : State} (h : KindsOk s) (p : Received) :
    KindsOk (SshSpec.receive c s p) := by
  have h' : KindsOk { s with receiveSequence := s.receiveSequence + 1 } := kinds_same rfl h
  revert h'
  unfold SshSpec.receive
  generalize ({ s with receiveSequence := s.receiveSequence + 1 } : State) = u
  intro h'
  rcases p with ⟨m, payload⟩
  dsimp only
  split
  · split
    · exact kinds_same rfl h'
    · cases m
      all_goals dsimp only
      all_goals first
        | exact h'
        | exact kinds_stop _ _
        | exact kinds_receiveKexinit h' _ _
        | exact kinds_receiveDh h' _
        | exact kinds_receiveNewkeys h'
        | exact kinds_same rfl h'
        | (split <;> first | exact h' | exact kinds_same rfl h')
  · cases m
    all_goals dsimp only
    all_goals first
      | exact h'
      | exact kinds_stop _ _
      | exact kinds_receiveKexinit h' _ _
      | exact kinds_receiveDh h' _
      | exact kinds_receiveNewkeys h'
      | exact kinds_same rfl h'
      | (split <;> first | exact h' | exact kinds_same rfl h')

end

theorem kinds_sentEffects (c : Config) (s : State) (m : Message) (h : KindsOk s) :
    KindsOk (sentEffects c s m) := by
  unfold sentEffects
  split
  all_goals try dsimp only
  all_goals repeat' split
  all_goals first
    | exact kinds_disconnect _ _
    | exact kinds_stop _ _
    | (refine kinds_receiveDh ?_ _; exact kinds_same (s := s) rfl h)
    | (refine kinds_finishExchange ?_; exact kinds_same (s := s) rfl h)
    | exact kinds_same (s := s) rfl h

theorem kinds_flushTransport {c : Config} {s : State} (h : KindsOk s) :
    KindsOk (flushTransport c s) := by
  unfold flushTransport
  split
  · exact h
  · rename_i m tail head
    unfold KindsOk at h
    rw [head, List.all_cons, Bool.and_eq_true] at h
    exact kinds_sentEffects c _ m (kinds_same (s := { s with transportReady := tail }) rfl h.2)

theorem kinds_flushService {c : Config} {s : State} (h : KindsOk s) :
    KindsOk (flushService c s) := by
  unfold flushService
  split
  · exact h
  · exact kinds_sentEffects c _ _ (kinds_same rfl h)

theorem kinds_tick {c : Config} {s : State} (h : KindsOk s) (elapsed : Nat) :
    KindsOk (tick c s elapsed) := by
  unfold tick
  dsimp only
  repeat' split
  all_goals first
    | exact kinds_disconnect _ _
    | exact kinds_begin (kinds_same rfl h)
    | exact kinds_same rfl h

theorem kinds_transmitted {c : Config} {s : State} (h : KindsOk s) (epoch bytes : Nat) :
    KindsOk (transmitted c s epoch bytes) := by
  unfold transmitted
  dsimp only
  repeat' split
  all_goals first
    | exact kinds_begin (kinds_same rfl h)
    | exact kinds_same rfl h

/-- Every engine step keeps the transport queue to transport messages. -/
theorem step_kinds {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t)
    (h : KindsOk s) : KindsOk t := by
  cases step
  case transportLost => exact kinds_stop _ _
  case receive => exact kinds_receive h _
  case process => exact (svc_process _ _).kinds h
  case rekey => exact kinds_begin h
  case flushTransport => exact kinds_flushTransport h
  case flushService => exact kinds_flushService h
  case transmitted => exact kinds_transmitted h _ _
  case tick => exact kinds_tick h _
  case sendGeneric kind _ _ => exact kinds_append (ms := [_]) rfl (by simp [genericSend_kind kind]) h
  case answerOpen => exact (svc_answerOpen _ _ _ _ _).kinds h
  case answerGlobal => exact (svc_answerGlobal _ _ _ _).kinds h
  case answerRequest => exact (svc_answerRequest _ _ _ _).kinds h
  case openLocal => exact (svc_openLocal _ _ _ _).kinds h
  case channelRequest => exact (svc_localRequest _ _ _ _ _).kinds h
  case sendData => exact (svc_sendData _ _ _ _).kinds h
  case closeChannel => exact (svc_closeChannel _ _).kinds h
  case closeAfterExit => exact (svc_closeChannel _ _).kinds h
  case read => exact (svc_readData _ _ _).kinds h
  case programExit => exact (svc_reportExit _ _ _).kinds h
  all_goals first
    | exact kinds_disconnect _ _
    | exact kinds_same rfl h
    | exact Svc.kinds (s := s) (by svc_fields) h

theorem transition_kinds {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (h : KindsOk s) : KindsOk t := by
  cases step with
  | step _ _ _ hs => exact step_kinds hs h
  | refused => exact h
  | emptyTransport => exact h
  | emptyNotice => exact h
  | silentFailure _ _ _ _ _ _ _ hs =>
    have base := step_kinds hs h
    exact kinds_same rfl base

theorem initial_kinds (c : Config) : KindsOk (initial c) := rfl

/-- In every reachable state the transport queue holds only transport
messages. -/
theorem reachable_kinds {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) : KindsOk s := by
  induction reachable with
  | refl => exact initial_kinds c
  | tail _ edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_kinds step ih

end SshSpec.Memory
