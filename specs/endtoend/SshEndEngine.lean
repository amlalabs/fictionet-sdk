import SshSatisfiable

/-! # The SSH server engine of the control run

The SSH engine spec (`SshSpec`, engines/ssh/verification) is the server
role of RFC 4253, 4252 and 4254. Its example engine
(`SshSpec.Satisfiable.impl`) takes, for each input, some transition the spec
allows, chosen classically. Where the spec allows more than one, which one
it takes is not known: on a protocol error it may send the DISCONNECT
farewell or close silently (`Transition.silentFailure`, RFC 4253 §11.1), and
a data message may be split before it is sent (`EngineStep.splitData`).

`ctl` is the same engine with one change: whenever the spec's step for the
input's own rule (`canon`) is allowed, it takes that step. So it sends the
farewell, and sends data whole. Otherwise it takes what `impl` takes.
`ctl_obligations` proves it meets every field of the spec's
`Interface.Obligations`, under the same primitives as the example.

`check` is a computable test of the rule's premises for the inputs the
control uses, and `check_sound` proves that a passing test is the spec's
step, so `ctl` takes it (`ctl_step`). -/

namespace EndToEnd.SecureShell
open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable

/-! ## The canonical step of each input -/

/-- The state each input's own engine rule gives (`EngineStep`). Inputs the
control does not use are left as they are. -/
def canon (c : Config) (s : State) : Input → State
  | .identify => { s with identificationSent := true, output := s.output ++ [.identification c.identification] }
  | .peerIdentification v => { s with peerIdentification := some v }
  | .receive p => SshSpec.receive c s p
  | .transportError r => SshSpec.disconnect s r
  | .process => SshSpec.process c s
  | .rekey => beginExchange c s
  | .flushTransport => SshSpec.flushTransport c s
  | .flushService => SshSpec.flushService c s
  | .transmitted e b => SshSpec.transmitted c s e b
  | .answerOpen id accepted reason => match s.openings.find? (fun o => o.localId == id) with
    | some o => SshSpec.answerOpen c s o accepted reason
    | none => s
  | .answerRequest id accepted => match channel s id with
    | some ch => SshSpec.answerRequest c s ch accepted
    | none => s
  | .sendData id kind bytes => match channel s id with
    | some ch => SshSpec.sendData s ch kind bytes
    | none => s
  | .read id n => match channel s id with
    | some ch => readData s ch n
    | none => s
  | .drainTransport => { s with output := s.output.tail }
  | .drainNotice => { s with notices := s.notices.tail }
  | _ => s

open Classical in
/-- The rule's own step when the spec allows it, otherwise the example's. -/
noncomputable def ctlStep (cs : Config × State) (i : Input) : Option (Observation × (Config × State)) :=
  if EngineStep cs.1 cs.2 i (canon cs.1 cs.2 i) then
    some (observe cs.2 i, (cs.1, canon cs.1 cs.2 i))
  else stepOf cs i

/-- The control's server engine: the example engine (its reader, writer,
identification reader and payload delivery), stepping with `ctlStep`. -/
noncomputable def ctl : Engine (Config × State) := { impl with step := ctlStep }

theorem ctlStep_spec {cs : Config × State} {i : Input} {o : Observation} {cs' : Config × State}
    (valid : cs.1.Valid) (h : ctlStep cs i = some (o, cs')) :
    Transition cs.1 cs.2 i o cs'.2 ∧ cs'.1 = cs.1 := by
  unfold ctlStep at h
  split at h
  · rename_i rule
    cases h
    exact ⟨.step _ _ _ valid rule, rfl⟩
  · exact stepOf_spec h

theorem ctl_reachable_config {c : Config} {cs : Config × State} (valid : c.Valid)
    (h : Engine.Reachable ctl c cs) : cs.1 = c := by
  induction h with
  | start => rfl
  | step _ hs ih =>
    have := (ctlStep_spec (by rw [ih]; exact valid) hs).2
    rw [this, ih]

/-- The control's engine meets every obligation of the engine spec, under
the example's primitives (`Session.prims`). -/
theorem ctl_obligations :
    Obligations Session.prims identMode ownLimits defaultPeerLimits config ctl where
  start := Session.obligations_prims.start
  step valid st i o st' hr hs := by
    have same := ctl_reachable_config valid hr
    have h := ctlStep_spec (by rw [same]; exact valid) hs
    rw [same] at h
    exact h.1
  accepts valid st i o t hr ht := by
    have same := ctl_reachable_config valid hr
    show (ctlStep st i).isSome = true
    unfold ctlStep
    split
    · rfl
    · unfold stepOf
      rw [dite_eq_left ⟨o, t, by rw [same]; exact ht⟩]
      rfl
  services := Session.obligations_prims.services
  limits := Session.obligations_prims.limits
  identify := Session.obligations_prims.identify
  deliver := Session.obligations_prims.deliver
  readSound := Session.obligations_prims.readSound
  readComplete := Session.obligations_prims.readComplete
  readPrefix := Session.obligations_prims.readPrefix
  write := Session.obligations_prims.write
  writePrefix := Session.obligations_prims.writePrefix

/-- The rule's own step is the one `ctl` takes. -/
theorem ctl_step {s : State} {i : Input} (rule : EngineStep config s i (canon config s i)) :
    ctl.step (config, s) i = some (observe s i, (config, canon config s i)) := by
  show ctlStep (config, s) i = _
  unfold ctlStep
  simp only [rule, ↓reduceIte]

/-! ## Testing the premises -/

instance (c : Config) (s : State) : Decidable (receiveRoom c s) := by
  unfold receiveRoom; infer_instance
instance (c : Config) (s : State) : Decidable (transportRoom c s) := by
  unfold transportRoom; infer_instance
instance (c : Config) (s : State) : Decidable (outputRoom c s) := by
  unfold outputRoom; infer_instance
instance (c : Config) (s : State) : Decidable (readyRoom c s) := by
  unfold readyRoom; infer_instance
instance (c : Config) (s : State) : Decidable (readyBatchRoom c s) := by
  unfold readyBatchRoom; infer_instance
instance (c : Config) (s : State) : Decidable (noticeRoom c s) := by
  unfold noticeRoom; infer_instance
instance (k : Ssh.KexInit) : Decidable k.SendValid := by
  unfold KexInit.SendValid; infer_instance

/-- RFC 4253 §4.2 sender rules of an identification, as a test. -/
def identOk (v : Ident) : Bool :=
  v.proto == nm "2.0" && v.software.all versionChar &&
    (match v.comments with
     | none => true
     | some c => !c.contains 0 && !c.contains 10) &&
    decide ((identLine v).length ≤ 255)

theorem identOk_sound {v : Ident} (h : identOk v = true) : v.SendValid := by
  unfold identOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨proto, software⟩, comments⟩, length⟩ := h
  refine ⟨proto, software, ?_, length⟩
  intro c hc
  rw [hc] at comments
  simpa using comments

/-- The messages the control's server sends from its queues, with the
RFC sender rules each must follow (`Ssh.MaySend .server`). -/
def sendOk : Message → Bool
  | .kexinit k => decide k.SendValid
  | .kexdhReply .. | .newkeys | .userauthSuccess | .requestFailure
  | .channelOpenConfirmation .. | .channelSuccess _ | .channelData .. => true
  | .serviceAccept n => validAlgName n
  | _ => false

theorem sendOk_sound {m : Message} (h : sendOk m = true) : MaySend .server m := by
  refine ⟨?_, ?_⟩
  · cases m <;> simp_all [sendOk, senderOf]
  · cases m <;> simp only [sendOk, Bool.false_eq_true] at h <;> simp only [Msg.SendValid] <;>
      first | trivial | exact of_decide_eq_true h

theorem valid_of_sendOk {m : Message} (h : sendOk m = true) :
    config.codec.messageSendValid m = true :=
  (services.messageSendValid m).mpr (sendOk_sound h)

/-- The premises of a queue flush: a head whose sending is permitted and
fits. -/
noncomputable def flushable (s : State) (queue : List Message) (allowed : Message → Bool) : Bool :=
  match queue with
  | [] => false
  | m :: _ => allowed m && sendOk m && config.codec.sendFits s.sendMaterial m

/-- A test of the premises of each input's own engine rule. Inputs the
control does not use fail it. -/
noncomputable def check (s : State) : Input → Bool
  | .identify => !s.closed && !s.identificationSent && decide (outputRoom config s)
  | .peerIdentification v => !s.closed && s.peerIdentification.isNone && identOk v &&
      v.proto == nm "2.0"
  | .receive _ => !s.closed && s.peerIdentification.isSome && s.identificationSent &&
      decide (receiveRoom config s)
  | .transportError r => !s.closed && (!s.identificationSent || disconnectReasonSendable r)
  | .process => !s.closed && processEnabled s && decide (transportRoom config s) &&
      !bufferFull config s && !requestFull config s &&
      decide (readyBatchRoom config s) && decide (noticeRoom config s)
  | .rekey => !s.closed && s.identificationSent && s.exchange.isNone
  | .flushTransport => !s.closed && decide (outputRoom config s) && decide (noticeRoom config s) &&
      s.unaccounted.isNone && !keysSpent s && flushable s s.transportReady (transportSendAllowed s)
  | .flushService => !s.closed && decide (outputRoom config s) && decide (noticeRoom config s) &&
      s.unaccounted.isNone && !keysSpent s && maySendService s &&
      flushable s s.ready (fun _ => true)
  | .transmitted e _ => !s.closed && s.unaccounted == some e
  | .answerOpen id _ reason => match s.openings.find? (fun o => o.localId == id) with
    | some o => !s.closed && decide (readyRoom config s) && o.peer.isSome &&
        decide (1 ≤ reason.toNat ∧ reason.toNat ≤ 4 ∨ 0xFE000000 ≤ reason.toNat)
    | none => false
  | .answerRequest id _ => match channel s id with
    | some ch => !s.closed && decide (readyRoom config s) && decide (noticeRoom config s) &&
        !ch.closing && !(s.requestsIn id).isEmpty
    | none => false
  | .sendData id none bytes => match channel s id with
    | some ch => !s.closed && decide (readyRoom config s) && ch.confirmed && !ch.closing &&
        !ch.receivedClose && !ch.sentEof && decide (bytes.length ≤ ch.sendWindow) &&
        decide (bytes.length ≤ ch.peerMax.toNat) &&
        config.codec.sendFits s.sendMaterial (.channelData ch.peer bytes)
    | none => false
  | .read id n => match channel s id with
    | some ch => decide (noticeRoom config s) && match ch.buffered with
      | (_, bytes) :: _ => decide (0 < n ∧ n ≤ bytes.length)
      | [] => false
    | none => false
  | .drainTransport => !s.output.isEmpty
  | .drainNotice => !s.notices.isEmpty
  | _ => false

theorem find_id {l : List Opening} {id : UInt32} {o : Opening}
    (h : l.find? (fun o => o.localId == id) = some o) : o ∈ l ∧ o.localId = id := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

theorem channel_id {s : State} {id : UInt32} {ch : Channel} (h : channel s id = some ch) :
    ch.localId = id := by
  unfold channel at h
  simpa using List.find?_some h

theorem flushable_sound {s : State} {queue : List Message} {allowed : Message → Bool}
    (h : flushable s queue allowed = true) :
    ∃ m tail, queue = m :: tail ∧ allowed m = true ∧ config.codec.messageSendValid m = true ∧
      config.codec.sendFits s.sendMaterial m = true := by
  unfold flushable at h
  split at h
  · cases h
  · rename_i m tail
    simp only [Bool.and_eq_true] at h
    exact ⟨m, tail, rfl, h.1.1, valid_of_sendOk h.1.2, h.2⟩

/-- A passing test is the engine rule's step to `canon`. -/
theorem check_sound {s : State} {i : Input} (h : check s i = true) :
    EngineStep config s i (canon config s i) := by
  cases i with
  | identify =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact .identify s h.1.1 h.1.2 h.2
  | peerIdentification v =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, beq_iff_eq] at h
    exact .peerIdentification s v h.1.1.1 h.1.1.2
      ((services.identificationValid v).mpr (identOk_sound h.1.2)) h.2
  | receive p =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact .receive s p h.1.1.1 h.1.1.2 h.1.2 h.2
  | transportError r =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
    refine .transportError s r h.1 fun sent => ?_
    rcases h.2 with notSent | ok
    · rw [sent] at notSent; cases notSent
    · exact ok
  | process =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact .process s h.1.1.1.1.1.1 h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.2 h.2 h.1.1.1.2 h.1.1.2
  | rekey =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    exact .rekey s h.1.1 h.1.2 h.2
  | flushTransport =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Option.isNone_iff_eq_none] at h
    obtain ⟨m, tail, head, allowed, valid, fits⟩ := flushable_sound h.2
    exact .flushTransport s m tail h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 head h.1.2 allowed valid
      fits
  | flushService =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Option.isNone_iff_eq_none] at h
    obtain ⟨m, tail, head, _, valid, fits⟩ := flushable_sound h.2
    exact .flushService s m tail h.1.1.1.1.1.1 h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 head h.1.1.2
      h.1.2 valid fits
  | transmitted e b =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact .transmitted s e b h.1 h.2
  | answerOpen id accepted reason =>
    simp only [check] at h
    split at h
    · rename_i o found
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨member, same⟩ := find_id found
      have step := EngineStep.answerOpen (c := config) s o accepted reason h.1.1.1 h.1.1.2 member h.1.2 h.2
      rw [same] at step
      simpa [canon, found] using step
    · cases h
  | answerRequest id accepted =>
    simp only [check] at h
    split at h
    · rename_i ch found
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      have same := channel_id found
      have known : channel s ch.localId = some ch := by rw [same]; exact found
      have pending : s.requestsIn ch.localId ≠ [] := by
        rw [same]; intro empty; rw [empty] at h; simp at h
      have step := EngineStep.answerRequest (c := config) s ch accepted h.1.1.1.1 h.1.1.1.2 h.1.1.2
        known h.1.2 pending
      rw [same] at step
      simpa [canon, found] using step
    · cases h
  | sendData id kind bytes =>
    cases kind with
    | some k => simp [check] at h
    | none =>
      simp only [check] at h
      split at h
      · rename_i ch found
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        have same := channel_id found
        have known : channel s ch.localId = some ch := by rw [same]; exact found
        have valid : config.codec.messageSendValid (.channelData ch.peer bytes) = true :=
          valid_of_sendOk rfl
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨live, room⟩, confirmed⟩, closing⟩, received⟩, eof⟩, window⟩, packet⟩, fits⟩ := h
        have step := EngineStep.sendData (c := config) s ch none bytes live room known confirmed
          ⟨closing, received, eof⟩ window packet valid fits
        rw [same] at step
        simpa [canon, found] using step
      · cases h
  | read id n =>
    simp only [check] at h
    split at h
    · rename_i ch found
      have same := channel_id found
      have known : channel s ch.localId = some ch := by rw [same]; exact found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      split at h
      · rename_i kind bytes tail head
        have step := EngineStep.read (c := config) s ch n kind bytes tail h.1 known head
          (of_decide_eq_true h.2)
        rw [same] at step
        simpa [canon, found] using step
      · simp at h
    · cases h
  | drainTransport =>
    simp only [check, Bool.not_eq_true'] at h
    cases head : s.output with
    | nil => rw [head] at h; cases h
    | cons out tail =>
      have := EngineStep.drainTransport (c := config) s out tail head
      simpa [canon, head] using this
  | drainNotice =>
    simp only [check, Bool.not_eq_true'] at h
    cases head : s.notices with
    | nil => rw [head] at h; cases h
    | cons out tail =>
      have := EngineStep.drainNotice (c := config) s out tail head
      simpa [canon, head] using this
  | _ => simp [check] at h

/-- So `ctl` takes the step a passing test names. -/
theorem ctl_checked {s : State} {i : Input} (h : check s i = true) :
    ctl.step (config, s) i = some (observe s i, (config, canon config s i)) :=
  ctl_step (check_sound h)

end EndToEnd.SecureShell
