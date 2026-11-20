import SshWork.Local
import SshMemory.Auth
import SshReadyCapacity
import SshTransportCapacity

/-! # Check 5: the reachable sizes the work bounds use

`reach_of_steps` collects, for every state reachable from `initial`, the
tables a step walks: the channel table within `channelLimit`, the service
queue within `readyLimit`, the transport queue within `transportLimit + 3`,
each channel's undecided requests within `requestLimit`, and the
authentication budget: completed methods never exceed the configured plans
of the current user and service (`Memory.AuthBudget`, RFC 4252 section
5.1). The last is proved here over every step: only an authentication
request changes the completed methods, user or service, and
`Memory.authenticate_budget` covers it. -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace SshSpec.Counted

open Ssh SshSpec SshSpec.Channels SshSpec.Memory

/-- The authentication fields the budget reads. -/
def authKey (s : State) : List Bytes × Bytes × Bytes :=
  (s.auth.completed, s.auth.user, s.auth.service)

theorem budget_of_key {c : Config} {s t : State} (same : authKey t = authKey s)
    (budget : AuthBudget c s.auth) : AuthBudget c t.auth := by
  simp only [authKey, Prod.mk.injEq] at same
  unfold AuthBudget at budget ⊢
  rw [same.1, same.2.1, same.2.2]
  exact budget

theorem key_disconnect (s : State) (r : UInt32) : authKey (disconnect s r) = authKey s := by
  simp [authKey]

theorem key_stop (s : State) (r : UInt32) : authKey (stop s r) = authKey s := rfl

theorem key_finish (s : State) : authKey (finishExchange s) = authKey s := by
  simp [authKey]

theorem key_dh (c : Config) (s : State) (e : Int) : authKey (receiveDh c s e) = authKey s := by
  unfold receiveDh
  repeat' first | exact key_disconnect _ _ | rfl | split | dsimp only

theorem key_kexinit (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    authKey (receiveKexinit c s k payload) = authKey s := by
  have same : authKey (if s.exchange.isNone then beginExchange c s else s) = authKey s := by
    split <;> rfl
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at same ⊢
  repeat' first
    | (rw [key_disconnect]; simpa [authKey] using same)
    | (simpa [authKey] using same)
    | split

theorem key_newkeys (s : State) : authKey (receiveNewkeys s) = authKey s := by
  unfold receiveNewkeys
  repeat' first | apply key_disconnect | (rw [key_finish]; rfl) | rfl | split

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem key_receiveMessage (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : authKey (receiveMessage c s p seq e) = authKey s := by
  rcases p with ⟨m, payload⟩
  cases m <;> simp only [receiveMessage]
  all_goals first
    | rfl
    | exact key_stop _ _
    | exact key_kexinit _ _ _ _
    | exact key_dh _ _ _
    | exact key_newkeys _
    | (split <;> rfl)

theorem key_receive (c : Config) (s : State) (p : Received) :
    authKey (SshSpec.receive c s p) = authKey s := by
  have rekey : authKey (rekeyOnReceipt c (receivePacket c s p)) =
      authKey (receivePacket c s p) := by
    simp [authKey]
  rw [SshSpec.receive, rekey]
  apply receivePacket_cases c s p (fun t => authKey t = authKey s)
  · exact key_disconnect _ _
  · intro _ _ _; rfl
  · exact key_receiveMessage _ _ _ _ _

end

theorem key_apply (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    authKey (applyRequest c s ch r) = authKey s := by
  cases r <;> rfl

theorem key_receiveData (s : State) (ch : Channel) (kind : Option UInt32) (bytes : Bytes) :
    authKey (receiveData s ch kind bytes) = authKey s := by
  unfold receiveData
  split
  · exact key_disconnect _ _
  · rfl

theorem key_requestReply (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    authKey (receiveRequestReply c s ch accepted) = authKey s := by
  unfold receiveRequestReply
  repeat' first | apply key_disconnect | apply key_apply | rfl | split

theorem key_queueRequest (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq) :
    authKey (queueChannelRequest c s ch reply r) = authKey s := by
  unfold queueChannelRequest
  dsimp only
  repeat' first | rfl | split

theorem key_receiveClose (s : State) (ch : Channel) : authKey (receiveClose s ch) = authKey s := rfl

section
attribute [local irreducible] receiveData receiveClose applyRequest queueChannelRequest
  receiveRequestReply disconnect

theorem key_receiveChannel (c : Config) (s : State) (ch : Channel) (m : Message) :
    authKey (receiveChannel c s ch m) = authKey s := by
  cases m <;> simp only [receiveChannel]
  all_goals repeat' first
    | apply key_disconnect
    | apply key_receiveData
    | apply key_receiveClose
    | apply key_apply
    | apply key_queueRequest
    | apply key_requestReply
    | rfl
    | split

end

theorem key_queueGlobal (c : Config) (s : State) (reply : Bool) (r : GlobalReq) :
    authKey (queueGlobal c s reply r) = authKey s := by
  unfold queueGlobal
  dsimp only
  repeat' first | rfl | split

theorem key_globalReply (c : Config) (s : State) (success : Bool) (data : Bytes) :
    authKey (receiveGlobalReply c s success data) = authKey s := by
  unfold receiveGlobalReply
  repeat' first | apply key_disconnect | rfl | split

theorem key_open (c : Config) (s : State) (peer window maxPacket : UInt32) (kind : ChanType) :
    authKey (receiveOpen c s peer window maxPacket kind) = authKey s := by
  unfold receiveOpen
  repeat' first | apply key_disconnect | rfl | split

theorem key_confirmation (c : Config) (s : State) (id peer window maxPacket : UInt32)
    (data : Bytes) : authKey (receiveConfirmation c s id peer window maxPacket data) = authKey s := by
  unfold receiveConfirmation
  repeat' first | apply key_disconnect | rfl | split

theorem key_openFailure (s : State) (id reason : UInt32) :
    authKey (receiveOpenFailure s id reason) = authKey s := by
  unfold receiveOpenFailure
  split
  · rfl
  · exact key_disconnect _ _

theorem key_connection (c : Config) (s : State) (m : Message) :
    authKey (connectionMessage c s m) = authKey s := by
  unfold connectionMessage
  repeat' first
    | apply key_queueGlobal
    | apply key_globalReply
    | apply key_open
    | apply key_confirmation
    | apply key_openFailure
    | apply key_receiveChannel
    | apply key_disconnect
    | split

theorem budget_authResult {c : Config} {s : State} (budget : AuthBudget c s.auth)
    (method : Bytes) (ok : Bool) : AuthBudget c (authResult c s method ok).auth :=
  authResult_budget budget method ok

theorem budget_process {c : Config} {s : State} (budget : AuthBudget c s.auth) :
    AuthBudget c (process c s).auth := by
  unfold process
  split
  · exact budget
  · rename_i p tail _
    dsimp only
    have b1 : AuthBudget c ({ s with inbox := tail } : State).auth := budget
    repeat' first
      | exact budget_of_key (key_disconnect { s with inbox := tail } _) b1
      | exact authenticate_budget b1 _ _ _
      | exact budget_of_key (key_connection c { s with inbox := tail } _) b1
      | split
      | exact b1

theorem key_sent (c : Config) (s : State) (m : Message) :
    authKey (sentEffects c s m) = authKey s := by
  cases m <;> simp only [sentEffects]
  all_goals repeat' first
    | apply key_disconnect
    | apply key_dh
    | apply key_finish
    | (rw [key_disconnect]; rfl)
    | (rw [key_dh]; rfl)
    | (rw [key_finish]; rfl)
    | rfl
    | split

theorem key_tick (c : Config) (s : State) (elapsed : Nat) :
    authKey (tick c s elapsed) = authKey s := by
  unfold tick
  dsimp only
  repeat' first | (rw [key_disconnect]; rfl) | rfl | split

theorem key_transmitted (c : Config) (s : State) (epoch bytes : Nat) :
    authKey (transmitted c s epoch bytes) = authKey s := by
  unfold transmitted
  dsimp only
  repeat' first | rfl | split

theorem key_answerGlobal (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    authKey (answerGlobal c s accepted allocated) = authKey s := by
  unfold answerGlobal
  split
  · rfl
  · rename_i q tail _
    dsimp only
    have same : authKey (forwardResult c { s with globalIn := tail } q accepted allocated).1 =
        authKey s := by
      unfold forwardResult
      repeat' first | rfl | split | dsimp only
    generalize forwardResult c { s with globalIn := tail } q accepted allocated = r at same ⊢
    obtain ⟨u, ok, data⟩ := r
    exact same

theorem key_answerRequest (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    authKey (answerRequest c s ch accepted) = authKey s := by
  unfold answerRequest
  split
  · rfl
  · dsimp only
    split
    · exact key_apply c _ ch _
    · rfl

theorem step_budget {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t)
    (budget : AuthBudget c s.auth) : AuthBudget c t.auth := by
  cases step
  case receive => exact budget_of_key (key_receive c s _) budget
  case process => exact budget_process budget
  case flushTransport =>
    unfold flushTransport
    split
    · exact budget
    · exact budget_of_key (key_sent c _ _) budget
  case flushService =>
    unfold flushService
    split
    · exact budget
    · exact budget_of_key (key_sent c _ _) budget
  case tick => exact budget_of_key (key_tick c s _) budget
  case transmitted => exact budget_of_key (key_transmitted c s _ _) budget
  case answerGlobal => exact budget_of_key (key_answerGlobal c s _ _) budget
  case answerRequest => exact budget_of_key (key_answerRequest c s _ _) budget
  case answerOpen =>
    refine budget_of_key ?_ budget
    unfold answerOpen
    split
    · rfl
    · dsimp only
      split <;> rfl
  case openLocal => refine budget_of_key ?_ budget; unfold openLocal; split <;> rfl
  case channelRequest => refine budget_of_key ?_ budget; unfold localRequest; dsimp only; split <;> rfl
  case read => refine budget_of_key ?_ budget; unfold readData; split <;> rfl
  all_goals first
    | exact budget_of_key (key_disconnect _ _) budget
    | exact budget

theorem transition_budget {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (budget : AuthBudget c s.auth) : AuthBudget c t.auth := by
  cases step with
  | step _ _ _ hs => exact step_budget hs budget
  | refused | emptyTransport | emptyNotice => exact budget
  | silentFailure _ _ _ _ _ _ _ hs =>
    have h := step_budget hs budget
    exact h

/-- RFC 4252 section 5.1: on every reachable state the completed methods fit
the configured plans of the current user and service. -/
theorem reachable_budget {c : Config} {s : State} (reachable : Capacity.Steps c (initial c) s) :
    AuthBudget c s.auth := by
  induction reachable with
  | refl => exact authBudget_initial c _ rfl
  | tail _ edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_budget step ih

/-! ## The reachable sizes together -/

structure Reach (c : Config) (s : State) : Prop where
  held : held s ≤ c.channelLimit
  ready : s.ready.length ≤ c.readyLimit
  transport : s.transportReady.length ≤ c.transportLimit + 3
  requests : ∀ id, (s.requestsIn id).length ≤ c.requestLimit
  budget : AuthBudget c s.auth

theorem reach_of_steps {c : Config} {s : State} (reachable : Capacity.Steps c (initial c) s) :
    Reach c s :=
  ⟨reachable_channel_bound reachable, reachable_ready_bound reachable,
    reachable_transport_length reachable, Capacity.Requests.reachable_bound c s reachable,
    reachable_budget reachable⟩

/-- The completed methods a request keeps fit the configured plans of its
user and service. -/
theorem completedFor_le {c : Config} {s : State} (budget : AuthBudget c s.auth) (user service : Bytes) :
    completedFor s user service ≤ planNames c user service := by
  unfold completedFor
  split
  · rename_i same
    obtain ⟨hu, hs⟩ := same
    unfold AuthBudget at budget
    rw [hu, hs] at budget
    have flat : (c.plans user service).flatten.length ≤ planNames c user service := by
      unfold planNames
      generalize c.plans user service = plans
      induction plans with
      | nil => simp
      | cons p ps ih =>
        have := length_le_names p
        simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
        omega
    omega
  · exact Nat.zero_le _

#print axioms reachable_budget
#print axioms reach_of_steps

end SshSpec.Counted
