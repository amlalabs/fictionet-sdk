import SshReceiveKeys

/-! Ordinary engine work preserves the receive cipher while the owned
adapter is collecting or authenticating a packet. -/

namespace SshSpec.ReceiveKeys

open Ssh

theorem apply_keys (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    keys (applyRequest c s ch r) = keys s := by
  cases r <;> rfl

theorem authReply_keys (s : State) (m : Message) (continuation : Bool) :
    keys (authReply s m continuation) = keys s := rfl

theorem authResult_keys (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    keys (authResult c s method ok) = keys s := by
  unfold authResult
  dsimp only
  repeat' first | rfl | split

theorem authenticate_keys (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) :
    keys (authenticate c s user service m) = keys s := by
  unfold authenticate
  dsimp only
  repeat' first | apply authResult_keys | rfl | split

theorem receiveData_keys (s : State) (ch : Channel) (kind : Option UInt32) (bytes : Bytes) :
    keys (receiveData s ch kind bytes) = keys s := by
  unfold receiveData
  split
  · exact disconnect_keys _ _
  · rfl

theorem close_keys (s : State) (ch : Channel) : keys (closeChannel s ch) = keys s := rfl

theorem receiveClose_keys (s : State) (ch : Channel) : keys (receiveClose s ch) = keys s := rfl

theorem requestReply_keys (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    keys (receiveRequestReply c s ch accepted) = keys s := by
  unfold receiveRequestReply
  repeat' first | apply disconnect_keys | apply apply_keys | rfl | split

theorem queueRequest_keys (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq) :
    keys (queueChannelRequest c s ch reply r) = keys s := by
  unfold queueChannelRequest
  dsimp only
  repeat' first | rfl | split

section
attribute [local irreducible] receiveData receiveClose applyRequest queueChannelRequest
  receiveRequestReply disconnect

theorem receiveChannel_keys (c : Config) (s : State) (ch : Channel) (m : Message) :
    keys (receiveChannel c s ch m) = keys s := by
  cases m <;> simp only [receiveChannel]
  all_goals repeat' first
    | apply disconnect_keys
    | apply receiveData_keys
    | apply receiveClose_keys
    | apply apply_keys
    | apply queueRequest_keys
    | apply requestReply_keys
    | rfl
    | split

end

theorem queueGlobal_keys (c : Config) (s : State) (reply : Bool) (r : GlobalReq) :
    keys (queueGlobal c s reply r) = keys s := by
  unfold queueGlobal
  dsimp only
  repeat' first | rfl | split

theorem globalReply_keys (c : Config) (s : State) (success : Bool) (data : Bytes) :
    keys (receiveGlobalReply c s success data) = keys s := by
  unfold receiveGlobalReply
  repeat' first | apply disconnect_keys | rfl | split

theorem open_keys (c : Config) (s : State) (peer window maxPacket : UInt32) (kind : ChanType) :
    keys (receiveOpen c s peer window maxPacket kind) = keys s := by
  unfold receiveOpen
  repeat' first | apply disconnect_keys | rfl | split

theorem confirmation_keys (c : Config) (s : State) (id peer window maxPacket : UInt32)
    (data : Bytes) : keys (receiveConfirmation c s id peer window maxPacket data) = keys s := by
  unfold receiveConfirmation
  repeat' first | apply disconnect_keys | rfl | split

theorem openFailure_keys (s : State) (id reason : UInt32) :
    keys (receiveOpenFailure s id reason) = keys s := by
  unfold receiveOpenFailure
  split
  · rfl
  · exact disconnect_keys _ _

theorem connection_keys (c : Config) (s : State) (m : Message) :
    keys (connectionMessage c s m) = keys s := by
  unfold connectionMessage
  repeat' first
    | apply queueGlobal_keys
    | apply globalReply_keys
    | apply open_keys
    | apply confirmation_keys
    | apply openFailure_keys
    | apply receiveChannel_keys
    | apply disconnect_keys
    | split

theorem process_keys (c : Config) (s : State) : keys (process c s) = keys s := by
  unfold process
  split
  · rfl
  dsimp only
  repeat' first
    | apply disconnect_keys
    | apply authenticate_keys
    | apply connection_keys
    | rfl
    | split

theorem sent_keys (c : Config) (s : State) (m : Message) :
    keys (sentEffects c s m) = keys s := by
  cases m <;> simp only [sentEffects]
  all_goals repeat' first
    | apply disconnect_keys
    | apply dh_keys
    | apply finish_keys
    | rfl
    | split

theorem flushTransport_keys (c : Config) (s : State) :
    keys (flushTransport c s) = keys s := by
  unfold flushTransport
  split
  · rfl
  · exact sent_keys c _ _

theorem flushService_keys (c : Config) (s : State) :
    keys (flushService c s) = keys s := by
  unfold flushService
  split
  · rfl
  · exact sent_keys c _ _

theorem tick_keys (c : Config) (s : State) (elapsed : Nat) : keys (tick c s elapsed) = keys s := by
  unfold tick
  dsimp only
  repeat' first | apply disconnect_keys | rfl | split

theorem transmitted_keys (c : Config) (s : State) (epoch bytes : Nat) :
    keys (transmitted c s epoch bytes) = keys s := by
  unfold transmitted
  dsimp only
  repeat' first | rfl | split

theorem forward_keys (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : keys (forwardResult c s q accepted allocated).1 = keys s := by
  unfold forwardResult
  repeat' (split <;> try dsimp only)
  all_goals rfl

theorem answerGlobal_keys (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    keys (answerGlobal c s accepted allocated) = keys s := by
  unfold answerGlobal
  split
  · rfl
  · exact forward_keys c _ _ _ _

theorem answerRequest_keys (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    keys (answerRequest c s ch accepted) = keys s := by
  unfold answerRequest
  split
  · rfl
  · dsimp only
    split
    · exact apply_keys c _ ch _
    · rfl

/-- No ordinary input installs receive keys. That installation belongs to
the authenticated peer-packet handoff at NEWKEYS. -/
theorem local_step {c : Config} {s t : State} {i : Input}
    (step : EngineStep c s i t) (ordinary : ∀ packet, i ≠ .receive packet) :
    keys t = keys s := by
  cases step
  case receive packet _ _ _ _ => exact False.elim (ordinary packet rfl)
  case process => exact process_keys c s
  case flushTransport => exact flushTransport_keys c s
  case flushService => exact flushService_keys c s
  case tick => exact tick_keys c s _
  case transmitted => exact transmitted_keys c s _ _
  case answerGlobal => exact answerGlobal_keys c s _ _
  case answerRequest => exact answerRequest_keys c s _ _
  case answerOpen =>
    unfold answerOpen
    split
    · rfl
    · dsimp only
      split <;> rfl
  case openLocal => unfold openLocal; split <;> rfl
  case channelRequest => unfold localRequest; dsimp only; split <;> rfl
  case read => unfold readData; split <;> rfl
  all_goals first | exact disconnect_keys _ _ | rfl

theorem local_transition {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (ordinary : ∀ packet, i ≠ .receive packet) :
    keys t = keys s := by
  cases step with
  | step _ _ _ hs => exact local_step hs ordinary
  | refused | emptyTransport | emptyNotice => rfl
  | silentFailure _ _ _ _ _ _ _ hs =>
    simpa only [keys] using local_step hs ordinary

#print axioms process_keys
#print axioms local_transition

end SshSpec.ReceiveKeys
