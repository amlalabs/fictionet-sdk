import Http1Refines.Contracts

namespace HttpSpec

set_option autoImplicit false

theorem emit_now (s : State) (wire : List TransportOut) (user : List UserOut) :
    (emit s wire user).now = s.now := rfl

theorem active_now (s : State) : (active s).now = s.now := rfl

theorem cancelRequests_now (s : State) : (cancelRequests s).now = s.now := rfl

theorem close_now (s : State) : (close s).now = s.now := by
  simp only [close, emit_now]
  split <;> rfl

theorem halfClose_now (s : State) : (halfClose s).now = s.now := rfl

theorem finishClosure_now (s : State) : (finishClosure s).now = s.now := by
  dsimp only [finishClosure]
  split
  · exact close_now s
  · rfl

theorem update_now (s : State) (n : Nat) (f : Exchange → Exchange) :
    (update s n f).now = s.now := rfl

theorem receiveRequest_now (s : State) (r : Request) (kind : BodyKind) (persist : Bool) :
    (receiveRequest s r kind persist).now = s.now := rfl

theorem startResponse_now (s : State) (e : Exchange) (rest : List Exchange)
    (r : Response) (kind : BodyKind) : (startResponse s e rest r kind).now = s.now := by
  dsimp only [startResponse]
  split
  · split
    · rw [finishClosure_now, halfClose_now, emit_now, active_now]
    · rfl
  · rfl

theorem finishReceive_now (s : State) (rd : Receiving) (trailers : List Field) :
    (finishReceive s rd trailers).now = s.now := by
  dsimp only [finishReceive]
  split
  · rw [close_now, emit_now]
    rfl
  · rfl

theorem failBody_now (s : State) (rd : Receiving) (reason : Error) (status : Nat) :
    (failBody s rd reason status).now = s.now := by
  dsimp only [failBody]
  split
  · rfl
  · rw [close_now, emit_now]

theorem stopBody_now (s : State) : (stopBody s).now = s.now := by
  dsimp only [stopBody]
  split <;> rfl

theorem abandonResponse_now (s : State) : (abandonResponse s).now = s.now := by
  dsimp only [abandonResponse]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem receiveResponse_now (cfg : Config) (s : State) (e : Exchange)
    (rest : List Exchange) (r : Response) (kind : BodyKind) (persist : Bool) :
    (receiveResponse cfg s e rest r kind persist).now = s.now := by
  dsimp only [receiveResponse]
  split
  · rw [finishReceive_now, emit_now]
    split
    · rw [stopBody_now, active_now]
    · rfl
  · simp only [emit_now]
    split
    · rw [stopBody_now]
      rfl
    · rfl

theorem receiveInterim_now (cfg : Config) (s : State) (e : Exchange)
    (r : Response) (display : Bool) : (receiveInterim cfg s e r display).now = s.now := by
  dsimp only [receiveInterim]
  rw [emit_now, active_now]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem sendContinue_now (s : State) (e : Exchange) : (sendContinue s e).now = s.now := rfl

theorem handOver_now (s : State) (h : Handoff) : (handOver s h).now = s.now := rfl

theorem acceptUpgrade_now (s : State) (h : Handoff) : (acceptUpgrade s h).now = s.now := by
  dsimp only [acceptUpgrade]
  split
  · rw [handOver_now]
  · rfl

theorem resumeAfterConnect_now (s : State) (e : Exchange) :
    (resumeAfterConnect s e).now = s.now := by
  dsimp only [resumeAfterConnect]
  split <;> rfl

theorem beginRequest_now (cfg : Config) (s : State) (r : Request) (kind : BodyKind)
    (wait automatic : Bool) : (beginRequest cfg s r kind wait automatic).now = s.now := rfl

theorem finishSending_now (s : State) (w : Sending) (trailers : List Field) :
    (finishSending s w trailers).now = s.now := by
  dsimp only [finishSending]
  split
  · rw [finishClosure_now, halfClose_now, emit_now, active_now]
    split <;> rfl
  · split
    · rw [handOver_now]
      dsimp only
      rw [emit_now, active_now]
      split <;> rfl
    · dsimp only
      rw [emit_now, active_now]
      split <;> rfl

theorem sendContent_now (s : State) (w : Sending) (data : Bytes) :
    (sendContent s w data).now = s.now := by
  dsimp only [sendContent]
  split
  · split
    · rw [finishSending_now, emit_now, active_now]
    · rfl
  · rfl

theorem tick_now_le (s : State) (elapsed : Nat) : s.now ≤ (tick s elapsed).now := by
  dsimp only [tick]
  split
  · split
    · split
      · rw [emit_now]
        exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

theorem Move.now_le {cfg : Config} {facts : ApplicationFacts} {s t : State} {i : Input}
    (h : Move cfg facts s i t) : s.now ≤ t.now := by
  cases h with
  | time elapsed => exact tick_now_le _ elapsed
  | clientInterim =>
    split <;> simp only [close_now, emit_now, receiveInterim_now, Nat.le_refl]
  | serverInterim =>
    split <;> simp only [finishClosure_now, halfClose_now, emit_now, active_now,
      update_now, Nat.le_refl]
  | _ =>
    simp only [receiveRequest_now, active_now, update_now, emit_now, finishReceive_now,
      failBody_now, close_now, finishClosure_now, beginRequest_now, receiveResponse_now,
      acceptUpgrade_now, handOver_now, sendContinue_now, startResponse_now,
      resumeAfterConnect_now, sendContent_now, finishSending_now, halfClose_now,
      abandonResponse_now, Nat.le_refl]

end HttpSpec

namespace Http1Machine

open HttpSpec HttpSpec.Interface

set_option autoImplicit false

variable {ε : Type} {P : Setup ε}

theorem Follows.now {sf : SendFacts} {a a' : Conn ε} {wait : Bool} {t : State}
    {es : List Entry} (h : Follows P sf a wait t es a') : a'.core.now = t.now := by
  obtain ⟨us, kept, outs, w', -, -, -, -, -, rfl⟩ := h
  rfl

theorem AppliesWith.now_le {sf : SendFacts} {a a' : Conn ε} {i : Input} {es : List Entry}
    (h : AppliesWith P sf a i es a') : a.core.now ≤ a'.core.now := by
  obtain ⟨t, -, move, follows⟩ := h
  rw [follows.now]
  exact move.now_le

theorem Lowers.now_le {a a' : Conn ε} {i : Input} (h : Lowers P a i a') :
    a.core.now ≤ a'.core.now := by
  obtain ⟨-, es, a₁, applies, rfl⟩ := h
  exact applies.now_le

theorem UpTo.now_le {a a' : Conn ε} (h : UpTo P a a') : a.core.now ≤ a'.core.now := by
  rcases h with rfl | ⟨i, lowers⟩
  · exact Nat.le_refl _
  · exact lowers.now_le

theorem Reported.now_le {a a' : Conn ε} {said : Bool} (h : Reported P a said a') :
    a.core.now ≤ a'.core.now := by
  cases h with
  | nothing => exact Nat.le_refl _
  | input _ lowers => exact lowers.now_le
  | kept _ _ => exact Nat.le_refl _
  | content _ _ _ lowers => exact lowers.now_le

theorem Nexts.now {a a' : Conn ε} (h : Nexts P a a') : a'.core.now = a.core.now := by
  obtain ⟨side, rest, -, -, -, -, rfl⟩ := h
  rfl

theorem Reads.now_le {a a' : Conn ε} (h : Reads P a a') : a.core.now ≤ a'.core.now := by
  cases h with
  | release _ _ _ _ => exact Nat.le_refl _
  | eof _ _ _ first second => exact Nat.le_trans first.now_le second.now_le
  | carry _ _ _ lowers => exact lowers.now_le
  | discard _ _ _ lowers => exact lowers.now_le
  | extra _ _ _ _ _ _ lowers => exact lowers.now_le
  | step _ _ _ _ reported next _ _ =>
    rcases next with rfl | next
    · exact reported.now_le
    · rw [next.now]
      exact reported.now_le

theorem Does.now_le {a a' : Conn ε} {w : Work} (h : Does P a w a') :
    a.core.now ≤ a'.core.now := by
  cases w with
  | release =>
    have e : a' = released a := h
    rw [e]
    exact Nat.le_refl _
  | failed =>
    obtain ⟨es, a₁, applies, rfl⟩ := h
    exact applies.now_le
  | tick =>
    obtain ⟨es, applies⟩ := h
    exact applies.now_le
  | drive =>
    obtain ⟨es, applies⟩ := h
    exact applies.now_le
  | read => exact Reads.now_le h

theorem Step.now_le {a a' : Conn ε} (h : Step P a a') : a.core.now ≤ a'.core.now := by
  obtain ⟨w, -, does, -⟩ := h
  exact does.now_le

theorem Commands.now_le {a a' : Conn ε} {c : Cmd} (h : Commands P a c a') :
    a.core.now ≤ a'.core.now := by
  obtain ⟨-, ⟨-, rfl⟩ | ⟨sf, i, es, -, applies⟩ | ⟨-, -, rfl⟩⟩ := h
  · exact Nat.le_refl _
  · exact applies.now_le
  · exact Nat.le_refl _

theorem clock (ε : Type) : Contract.Clock ε :=
  ⟨fun _ _ _ h => h.now_le, fun _ _ _ _ h => h.now_le⟩

end Http1Machine

#print axioms HttpSpec.Move.now_le
#print axioms Http1Machine.clock
