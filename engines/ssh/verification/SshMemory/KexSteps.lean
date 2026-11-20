import SshMemory.Kex

/-! `KexOk` holds in every state the engine reaches. -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace SshSpec.Memory

open Ssh SshSpec

theorem svc_stop (s : State) (r : UInt32) : Svc s (stop s r) := by
  refine ⟨rfl, ?_, ?_, ?_, fun m hm => ?_, fun _ => ?_⟩ <;> (try simp at hm) <;> simp

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem kex_receiveMessage {c : Config} {s : State} (h : KexOk s) (p : Received) (seq : UInt32)
    (e : ExtInfo) : KexOk (receiveMessage c s p seq e) := by
  rcases p with ⟨m, payload⟩
  cases m
  all_goals simp only [receiveMessage]
  all_goals first
    | exact h
    | exact kex_stop h _
    | exact kex_receiveKexinit h _ _
    | exact kex_receiveDh h _
    | exact kex_receiveNewkeys h
    | exact (svc_same rfl rfl rfl).kex h
    | (split <;> first | exact h | exact (svc_same rfl rfl rfl).kex h)

theorem kex_receive {c : Config} {s : State} (h : KexOk s) (p : Received) :
    KexOk (SshSpec.receive c s p) := by
  have h1 : KexOk { s with receiveSequence := s.receiveSequence + 1 } :=
    (svc_same rfl rfl rfl).kex h
  have h2 : KexOk { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo } :=
    (svc_same rfl rfl rfl).kex h
  have packet : KexOk (receivePacket c s p) := by
    apply receivePacket_cases c s p KexOk
    · exact kex_disconnect h1 _
    · intro x hx _
      unfold KexOk at h ⊢
      rw [hx] at h
      exact h.flags rfl rfl rfl rfl rfl
    · exact kex_receiveMessage h2 _ _ _
  show KexOk (rekeyOnReceipt c (receivePacket c s p))
  unfold rekeyOnReceipt
  split
  · rename_i go
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Option.isNone_iff_eq_none] at go
    exact kex_begin packet go.2
  · exact packet

end

/-- Sending a message that is not a key exchange packet leaves the exchange
alone. -/
theorem svc_sentEffects (c : Config) (s : State) (m : Message) (hm : isKex m = false) :
    Svc s (sentEffects c s m) := by
  unfold sentEffects
  split
  all_goals try (simp [isKex, isKexinit, isReply, isNewkeys] at hm; done)
  all_goals try dsimp only
  all_goals repeat' split
  all_goals first
    | exact Svc.refl _
    | exact svc_stop _ _
    | exact svc_same rfl rfl rfl
    | exact Svc.trans (svc_same rfl rfl rfl) (svc_disconnect _ _)
    | svc_fields

theorem owedReply_le (x : Option Exchange) : owedReply x ≤ 1 := by
  unfold owedReply
  repeat' split
  all_goals omega

theorem owedNewkeys_le (x : Option Exchange) : owedNewkeys x ≤ 1 := by
  unfold owedNewkeys
  repeat' split
  all_goals omega

theorem KexInv.popTransport {x : Option Exchange} {m : Message} {tail rd : List Message}
    (h : KexInv x (m :: tail) rd) (hm : isKex m = false) : KexInv x tail rd := by
  simp only [isKex, Bool.or_eq_false_iff] at hm
  obtain ⟨hk, hr, hw, hf, hs⟩ := h
  simp only [List.countP_cons, hm.1.1, hm.1.2, hm.2, Bool.false_eq_true, ite_false,
    Nat.add_zero] at hk hr hw
  exact ⟨hk, hr, hw, hf, hs⟩

/-- RFC 4253 sections 7.1, 7.3, 8: sending the head of the transport queue
discharges what the exchange owed for it. -/
theorem kex_flushTransport {c : Config} {s : State} {m : Message} {tail : List Message}
    (h : KexOk s) (head : s.transportReady = m :: tail) : KexOk (flushTransport c s) := by
  unfold flushTransport
  rw [head]
  dsimp only
  unfold KexOk at h
  rw [head] at h
  cases hm : isKex m with
  | false =>
    exact (svc_sentEffects c _ m hm).kex (h.popTransport hm)
  | true =>
    obtain ⟨hk, hr, hw, flags, hs⟩ := h
    cases m <;> simp [isKex, isKexinit, isReply, isNewkeys] at hm
    case kexinit k =>
      simp only [List.countP_cons, isKexinit, isReply, isNewkeys, ite_true, Bool.false_eq_true,
        ite_false, Nat.add_zero] at hk hr hw
      cases hx : s.exchange with
      | none => rw [hx] at hk; simp [owedKexinit] at hk
      | some x =>
        rw [hx] at hk hr hw flags
        obtain ⟨own, fresh, recv⟩ := flags
        have ownFalse : x.ownSent = false := by
          cases ho : x.ownSent with
          | false => rfl
          | true => simp [owedKexinit, ho] at hk
        have noK : tail.countP isKexinit = 0 := by
          have : owedKexinit (some x) = 1 := by simp [owedKexinit, ownFalse]
          omega
        have base : KexOk { emit { s with transportReady := tail } (.kexinit k) with
            exchange := some { x with ownSent := true, pendingDh := none } } :=
          ⟨by simp [owedKexinit, noK], hr, hw, ⟨fun _ => rfl, fresh, recv⟩, hs⟩
        simp only [sentEffects, emit_exchange, hx, Option.map_some, Option.bind_some]
        split
        · exact base
        · exact kex_receiveDh base _
    case kexdhReply host f sig =>
      simp only [List.countP_cons, isKexinit, isReply, isNewkeys, ite_true, Bool.false_eq_true,
        ite_false, Nat.add_zero] at hk hr hw
      cases hx : s.exchange with
      | none => rw [hx] at hr; simp [owedReply] at hr
      | some x =>
        rw [hx] at hk hr hw flags
        obtain ⟨own, fresh, recv⟩ := flags
        have material : x.material.isSome = true := by
          cases hmat : x.material.isSome with
          | true => rfl
          | false => simp [owedReply, hmat] at hr
        have noR : tail.countP isReply = 0 := by
          have := owedReply_le (some x)
          omega
        have noneAbsurd : x.material ≠ none := by
          intro hnone
          simp [hnone] at material
        simp only [sentEffects, emit_exchange, hx, Option.map_some]
        exact ⟨hk, by simp [owedReply, noR], by simpa [owedNewkeys] using hw,
          ⟨own, fun hnone => absurd hnone noneAbsurd, fun _ => rfl⟩, hs⟩
    case newkeys =>
      simp only [List.countP_cons, isKexinit, isReply, isNewkeys, ite_true, Bool.false_eq_true,
        ite_false, Nat.add_zero] at hk hr hw
      cases hx : s.exchange with
      | none => rw [hx] at hw; simp [owedNewkeys] at hw
      | some x =>
        rw [hx] at hk hr hw flags
        obtain ⟨own, fresh, recv⟩ := flags
        have material : x.material.isSome = true := by
          cases hmat : x.material.isSome with
          | true => rfl
          | false => simp [owedNewkeys, hmat] at hw
        have noW : tail.countP isNewkeys = 0 := by
          have := owedNewkeys_le (some x)
          omega
        have noneAbsurd : x.material ≠ none := by
          intro hnone
          simp [hnone] at material
        simp only [sentEffects, emit_exchange, hx]
        apply kex_finishExchange
        exact ⟨hk, by simpa [owedReply] using hr, by simp [owedNewkeys, noW],
          ⟨own, fun hnone => absurd hnone noneAbsurd, recv⟩, hs⟩

theorem kex_flushService {c : Config} {s : State} {m : Message} {tail : List Message}
    (h : KexOk s) (head : s.ready = m :: tail) : KexOk (flushService c s) := by
  unfold flushService
  rw [head]
  dsimp only
  obtain ⟨hk, hr, hw, hf, hs⟩ := h
  rw [head] at hs
  simp only [List.all_cons, Bool.and_eq_true] at hs
  have hm : isKex m = false := by simpa [nonKex] using hs.1
  exact (svc_sentEffects c _ m hm).kex ⟨hk, hr, hw, hf, hs.2⟩

theorem kex_tick {c : Config} {s : State} (h : KexOk s) (elapsed : Nat) :
    KexOk (tick c s elapsed) := by
  have h' : KexOk { s with now := s.now + elapsed } := (svc_same rfl rfl rfl).kex h
  revert h'
  unfold tick
  generalize ({ s with now := s.now + elapsed } : State) = u
  intro h'
  dsimp only
  split
  · exact kex_disconnect h' _
  · split
    · rename_i due
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at due
      exact kex_begin h' due.2
    · exact h'

theorem kex_transmitted {c : Config} {s : State} (h : KexOk s) (epoch bytes : Nat) :
    KexOk (transmitted c s epoch bytes) := by
  have h' : KexOk (if epoch = s.sendEpoch then
      { { s with unaccounted := none } with transmitted := s.transmitted + bytes }
      else { s with unaccounted := none }) := by
    split <;> exact (svc_same rfl rfl rfl).kex h
  revert h'
  unfold transmitted
  dsimp only
  generalize (if epoch = s.sendEpoch then
      ({ { s with unaccounted := none } with transmitted := s.transmitted + bytes } : State)
      else { s with unaccounted := none }) = u
  intro h'
  split
  · rename_i due
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at due
    exact kex_begin h' due.2
  · exact h'

theorem svc_forwardResult (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : Svc s (forwardResult c s q accepted allocated).1 := by
  unfold forwardResult
  repeat' (split <;> try dsimp only)
  all_goals first
    | exact Svc.refl _
    | exact svc_same rfl rfl rfl

theorem svc_answerGlobal (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    Svc s (answerGlobal c s accepted allocated) := by
  unfold answerGlobal
  split
  · exact Svc.refl s
  · rename_i q tail _
    dsimp only
    have inner := svc_forwardResult c { s with globalIn := tail } q accepted allocated
    generalize forwardResult c { s with globalIn := tail } q accepted allocated = r at inner ⊢
    obtain ⟨u, ok, data⟩ := r
    refine Svc.trans (Svc.trans (svc_same rfl rfl rfl) inner) (svc_ready rfl rfl rfl ?_)
    split
    · split <;> rfl
    · rfl

theorem svc_answerOpen (c : Config) (s : State) (o : Opening) (accepted : Bool)
    (reason : UInt32) : Svc s (answerOpen c s o accepted reason) := by
  unfold answerOpen
  split
  · exact Svc.refl s
  · dsimp only
    split <;> svc_fields

theorem svc_answerRequest (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    Svc s (answerRequest c s ch accepted) := by
  unfold answerRequest
  split
  · exact Svc.refl s
  · extract_lets ok s1 s2
    have inner : Svc s s2 :=
      svc_ite (Svc.trans (svc_same rfl rfl rfl) (svc_applyRequest _ _ _ _)) (svc_same rfl rfl rfl)
    exact Svc.trans inner (svc_ready rfl rfl rfl (requestReply_fresh _ _ _))

theorem svc_openLocal (c : Config) (s : State) (id : UInt32) (kind : ChanType) :
    Svc s (openLocal c s id kind) := by
  unfold openLocal
  extract_lets inner
  have first : Svc s inner := by
    unfold inner
    split
    · exact svc_same rfl rfl rfl
    · exact Svc.refl s
  exact Svc.trans first (by svc_fields)

theorem svc_localRequest (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq) :
    Svc s (localRequest c s ch reply r) := by
  unfold localRequest
  dsimp only
  split <;> svc_fields

/-- `sendData` is not `Svc`: it is the step that puts data in the service
queue. It leaves the exchange and the transport queue alone and adds no key
exchange packet. -/
theorem kex_sendData {s : State} (h : KexOk s) (ch : Channel) (kind : Option UInt32)
    (bytes : Bytes) : KexOk (sendData s ch kind bytes) := by
  obtain ⟨hk, hr, hw, hf, hs⟩ := h
  refine ⟨hk, hr, hw, hf, ?_⟩
  cases kind <;> simpa [sendData, List.all_append, nonKex, isKex, isKexinit, isReply,
    isNewkeys] using hs

theorem svc_readData (s : State) (ch : Channel) (n : Nat) : Svc s (readData s ch n) := by
  unfold readData
  split
  · exact Svc.refl s
  · exact svc_same rfl rfl rfl

theorem svc_reportExit (s : State) (ch : Channel) (r : ChanReq) : Svc s (reportExit s ch r) := by
  svc_fields

theorem genericSend_nonKex {m : Message} (h : genericSend m = true) : nonKex m = true := by
  cases m <;> simp_all [genericSend, nonKex, isKex, isKexinit, isReply, isNewkeys]

theorem genericSend_kind {m : Message} (h : genericSend m = true) : transportKind m = true := by
  cases m <;> simp_all [genericSend, transportKind]

/-- RFC 4253 sections 7.1, 7.3, 8: every engine step keeps the transport
queue within what the active exchange owes. -/
theorem step_kex {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t)
    (h : KexOk s) : KexOk t := by
  cases step
  case transportLost =>
    exact kex_stop (s := { s with output := [], unaccounted := none }) h
      Ssh.SSH_DISCONNECT_CONNECTION_LOST
  case receive => exact kex_receive h _
  case process => exact (svc_process _ _).kex h
  case rekey idle => exact kex_begin h idle
  case flushTransport head _ _ _ _ => exact kex_flushTransport h head
  case flushService head _ _ _ _ => exact kex_flushService h head
  case transmitted => exact kex_transmitted h _ _
  case tick => exact kex_tick h _
  case sendGeneric kind _ _ =>
    exact Svc.kex (s := s) (svc_transport rfl rfl rfl (genericSend_nonKex kind)
      (genericSend_kind kind)) h
  case answerOpen => exact (svc_answerOpen _ _ _ _ _).kex h
  case answerGlobal => exact (svc_answerGlobal _ _ _ _).kex h
  case answerRequest => exact (svc_answerRequest _ _ _ _).kex h
  case openLocal => exact (svc_openLocal _ _ _ _).kex h
  case channelRequest => exact (svc_localRequest _ _ _ _ _).kex h
  case sendData => exact kex_sendData h _ _ _
  case closeChannel => exact (svc_closeChannel _ _).kex h
  case closeAfterExit => exact (svc_closeChannel _ _).kex h
  case read => exact (svc_readData _ _ _).kex h
  case programExit => exact (svc_reportExit _ _ _).kex h
  case splitData peer bytes tail kind _ _ _ _ head _ _ _ _ _ _ =>
    obtain ⟨hk, hr, hw, hf, hs⟩ := h
    rw [head] at hs
    refine ⟨hk, hr, hw, hf, ?_⟩
    cases kind <;> simpa [emit, dataMsg, nonKex, isKex, isKexinit, isReply, isNewkeys] using hs
  all_goals first
    | exact kex_disconnect h _
    | exact Svc.kex (s := s) (by svc_fields) h

theorem transition_kex {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (h : KexOk s) : KexOk t := by
  cases step with
  | step _ _ _ hs => exact step_kex hs h
  | refused => exact h
  | emptyTransport => exact h
  | emptyNotice => exact h
  | silentFailure _ _ _ _ _ _ _ hs =>
    have base := step_kex hs h
    exact (svc_same rfl rfl rfl).kex base

theorem initial_kex (c : Config) : KexOk (initial c) :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, trivial, rfl⟩

end SshSpec.Memory
