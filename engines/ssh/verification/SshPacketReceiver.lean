import SshPacketOpening
import SshLocalKeys

/-!
The receive adapter owns its cipher cursor and unread range. Input events
cannot replace them. Packet dispatch advances the engine first, then selects
the next packet's context. Unsupported locally negotiated methods have an
explicit failure phase; they do not leave a ready packet spinning forever.
This adapter supports CBC/none encryption and none compression.
-/

namespace SshSpec.ByteStream.PacketReceiver

open Ssh

def supported (epoch : EpochState) (iv : Bytes) : Bool :=
  epoch.comp == .none && epoch.cipher != .arcfour &&
    iv.length == epoch.cipher.ivLen &&
    epoch.iv.length == epoch.cipher.ivLen &&
    epoch.encKey.length == epoch.cipher.keyLen && epoch.macKey.length == epoch.mac.keyLen

inductive Phase where
  | active (epoch : EpochState) (iv : Bytes) (ingress : PacketFraming.Ingress)
  | unsupported
  | stopped

structure Receiver where
  engine : State
  phase : Phase

def cipher (P : Prims) (epoch : EpochState) (iv : Bytes) : Cipher :=
  epoch.cipher.cipher P epoch.encKey iv

def prepare (limits : PacketOpening.Limits) (engine : State)
    (iv : EpochState → Bytes) (held : Option _root_.ByteStream.Service.Range) : Phase :=
  if engine.closed then .stopped
  else match Interface.epochOf engine.receiveMaterial .c2s with
    | none => .unsupported
    | some epoch =>
        if supported epoch (iv epoch) then
          .active epoch (iv epoch) ⟨PacketFraming.initial (PacketOpening.config epoch limits.total), held⟩
        else .unsupported

/-- Called at the identification-to-packet handoff. Later packets use
dispatch, which preserves the continuing cipher cursor instead. -/
def initial (limits : PacketOpening.Limits) (engine : State)
    (held : Option _root_.ByteStream.Service.Range) : Receiver :=
  ⟨engine, prepare limits engine (·.iv) held⟩

def Receiver.room (s : Receiver) : Bool :=
  match s.phase with
  | .active _ _ ingress => !s.engine.closed && ingress.room
  | _ => false

def Receiver.admit (limits : _root_.ByteStream.Ownership.Limits) (s : Receiver)
    (span : _root_.ByteStream.Service.Range) : Option Receiver := do
  if s.engine.closed then none
  else match s.phase with
    | .active epoch iv ingress =>
        let next ← ingress.admit limits span
        some { s with phase := .active epoch iv next }
    | _ => none

def Receiver.advance (P : Prims) (limits : PacketOpening.Limits) (s : Receiver) :
    Option Receiver := do
  if s.engine.closed then none
  else match s.phase with
    | .active epoch iv ingress =>
        let next ← ingress.advance (PacketOpening.config epoch limits.total) (cipher P epoch iv)
        some { s with phase := .active epoch iv next }
    | _ => none

/-- Only inputs produced by the packet adapter are interpreted here.
The guards are exactly the corresponding engine constructors' premises. -/
def takeInput (c : SshSpec.Config) (s : State) : Input → Option State
  | .receive packet =>
      if !s.closed && s.peerIdentification.isSome && s.identificationSent &&
          s.inbox.length < c.inboxLimit &&
          (s.inbox.filter (fun p => SshSpec.Message.kept p.packet.message)).length < c.keptLimit &&
          SshSpec.recordPayload s < c.inboxPayloadLimit && s.notices.length < c.noticeLimit then
        some (receive c s packet)
      else none
  | .transportError reason =>
      if !s.closed && (!s.identificationSent || disconnectReasonSendable reason) then
        some (disconnect s reason)
      else none
  | _ => none

theorem takeInput_refines {c : SshSpec.Config} (valid : c.Valid) {s next : State} {i : Input}
    (taken : takeInput c s i = some next) : Transition c s i .none next := by
  cases i <;> simp only [takeInput] at taken
  all_goals try contradiction
  case receive packet =>
    split at taken
    · rename_i enabled
      cases taken
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at enabled
      exact .step _ _ _ valid (.receive s packet enabled.1.1.1.1.1.1 enabled.1.1.1.1.1.2
        enabled.1.1.1.1.2 ⟨enabled.1.1.1.2, enabled.1.1.2, enabled.1.2, enabled.2⟩)
    · contradiction

  case transportError reason =>
    split at taken
    · rename_i enabled
      cases taken
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at enabled
      exact .step _ _ _ valid (.transportError s reason enabled.1 (by
        intro sent
        rcases enabled.2 with unsent | allowed
        · simp [sent] at unsent
        · exact allowed))
    · contradiction

theorem takeInput_same_epoch {c : SshSpec.Config} {s next : State} {i : Input}
    (taken : takeInput c s i = some next) (same : next.receiveEpoch = s.receiveEpoch) :
    next.receiveMaterial = s.receiveMaterial := by
  cases i <;> simp only [takeInput] at taken
  all_goals try contradiction
  case receive packet =>
    split at taken
    · cases taken; exact ReceiveKeys.same_epoch same
    · contradiction
  case transportError reason =>
    split at taken
    · cases taken; exact congrArg Prod.snd (ReceiveKeys.disconnect_keys s reason)
    · contradiction

/-- Ciphertext only, with the MAC excluded. None encryption has no cursor. -/
def afterPacket (epoch : EpochState) (iv : Bytes) (frame : PacketFraming.Framer) : Bytes :=
  if epoch.cipher = .none then []
  else match frame with
    | .ready wire =>
        PacketCipher.lastCipher iv
          (blocksOf epoch.cipher.framingBlock (wire.take (wire.length - epoch.mac.len)))
    | _ => iv

def Receiver.dispatch (P : Prims) (codec : Ssh.Interface.Codec) (c : SshSpec.Config)
    (limits : PacketOpening.Limits) (s : Receiver) : Option Receiver := do
  match s.phase with
  | .active epoch iv ingress =>
      let result ← PacketOpening.input P codec limits (cipher P epoch iv) s.engine ingress.frame
      let next ← takeInput c s.engine (PacketOpening.resultInput result)
      let nextIV := fun newEpoch =>
        if next.receiveEpoch = s.engine.receiveEpoch then afterPacket epoch iv ingress.frame
        else newEpoch.iv
      some ⟨next, prepare limits next nextIV ingress.held⟩
  | _ => none

/-- A method unsupported by this concrete adapter is a local setup error.
It closes through the engine's key-exchange error transition, without Room. -/
def Receiver.failUnsupported (c : SshSpec.Config) (s : Receiver) : Option Receiver := do
  match s.phase with
  | .unsupported =>
      let next ← takeInput c s.engine (.transportError SSH_DISCONNECT_KEY_EXCHANGE_FAILED)
      some ⟨next, .stopped⟩
  | _ => none

theorem advance_cursor {P : Prims} {limits : PacketOpening.Limits}
    {s next : Receiver} (taken : s.advance P limits = some next) :
    next.engine = s.engine ∧ ∃ epoch iv before after,
      s.phase = .active epoch iv before ∧ next.phase = .active epoch iv after ∧
      before.advance (PacketOpening.config epoch limits.total) (cipher P epoch iv) = some after := by
  unfold Receiver.advance at taken
  split at taken
  · contradiction
  · cases phase : s.phase with
    | unsupported | stopped => simp [phase] at taken
    | active epoch iv ingress =>
      simp only [phase] at taken
      cases advanced : ingress.advance (PacketOpening.config epoch limits.total) (cipher P epoch iv) with
      | none => simp [advanced] at taken
      | some after =>
        simp [advanced] at taken
        cases taken
        exact ⟨rfl, epoch, iv, ingress, after, rfl, rfl, advanced⟩

theorem dispatch_refines {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (valid : c.Valid) {limits : PacketOpening.Limits} {s next : Receiver}
    (taken : s.dispatch P codec c limits = some next) :
    ∃ epoch iv ingress result,
      s.phase = .active epoch iv ingress ∧
      PacketOpening.input P codec limits (cipher P epoch iv) s.engine ingress.frame = some result ∧
      takeInput c s.engine (PacketOpening.resultInput result) = some next.engine ∧
      Transition c s.engine (PacketOpening.resultInput result) .none next.engine ∧
      next.phase = prepare limits next.engine
        (fun newEpoch => if next.engine.receiveEpoch = s.engine.receiveEpoch then
          afterPacket epoch iv ingress.frame else newEpoch.iv) ingress.held := by
  unfold Receiver.dispatch at taken
  cases phase : s.phase with
  | unsupported | stopped => simp [phase] at taken
  | active epoch iv ingress =>
    simp only [phase] at taken
    cases opened : PacketOpening.input P codec limits (cipher P epoch iv) s.engine ingress.frame with
    | none => simp [opened] at taken
    | some result =>
      simp only [opened, Bind.bind, Option.bind] at taken
      cases engineStep : takeInput c s.engine (PacketOpening.resultInput result) with
      | none => simp [engineStep] at taken
      | some after =>
        simp [engineStep] at taken
        cases taken
        exact ⟨epoch, iv, ingress, result, rfl, opened, engineStep, takeInput_refines valid engineStep, rfl⟩

theorem unsupported_refines {c : SshSpec.Config} (valid : c.Valid) {s next : Receiver}
    (taken : s.failUnsupported c = some next) :
    Transition c s.engine (.transportError SSH_DISCONNECT_KEY_EXCHANGE_FAILED) .none next.engine ∧
      next.phase = .stopped := by
  unfold Receiver.failUnsupported at taken
  cases phase : s.phase with
  | active | stopped => simp [phase] at taken
  | unsupported =>
    simp only [phase] at taken
    cases engineStep : takeInput c s.engine (.transportError SSH_DISCONNECT_KEY_EXCHANGE_FAILED) with
    | none => simp [engineStep] at taken
    | some after =>
      simp [engineStep] at taken
      cases taken
      exact ⟨takeInput_refines valid engineStep, rfl⟩

def Phase.Valid (P : Prims) (limits : PacketOpening.Limits)
    (stream : _root_.ByteStream.Ownership.Limits) (engine : State) : Phase → Prop
  | .active epoch iv ingress =>
      engine.closed = false ∧ Interface.epochOf engine.receiveMaterial .c2s = some epoch ∧
      supported epoch iv = true ∧
      ingress.Valid (PacketOpening.config epoch limits.total) (cipher P epoch iv) stream
  | .unsupported => engine.closed = false
  | .stopped => engine.closed = true

def Receiver.Valid (P : Prims) (limits : PacketOpening.Limits)
    (stream : _root_.ByteStream.Ownership.Limits) (s : Receiver) : Prop :=
  s.phase.Valid P limits stream s.engine

theorem prepare_valid (P : Prims) (limits : PacketOpening.Limits)
    (stream : _root_.ByteStream.Ownership.Limits) (engine : State) (iv : EpochState → Bytes)
    (held : Option _root_.ByteStream.Service.Range)
    (owners : ∀ span, held = some span → span.footprint.Fits stream) :
    (prepare limits engine iv held).Valid P limits stream engine := by
  unfold prepare
  split
  · assumption
  · rename_i live
    have live : engine.closed = false := Bool.eq_false_iff.mpr live
    split
    · exact live
    · rename_i epoch selected
      split
      · rename_i ready
        exact ⟨live, selected, ready,
          PacketFraming.initial_valid _ _, owners⟩
      · exact live

theorem initial_valid (P : Prims) (limits : PacketOpening.Limits)
    (stream : _root_.ByteStream.Ownership.Limits) (engine : State)
    (held : Option _root_.ByteStream.Service.Range)
    (owners : ∀ span, held = some span → span.footprint.Fits stream) :
    (initial limits engine held).Valid P limits stream :=
  prepare_valid P limits stream engine (·.iv) held owners

theorem admit_cursor {stream : _root_.ByteStream.Ownership.Limits}
    {s next : Receiver} {span : _root_.ByteStream.Service.Range}
    (taken : s.admit stream span = some next) :
    next.engine = s.engine ∧ ∃ epoch iv before after,
      s.phase = .active epoch iv before ∧ next.phase = .active epoch iv after ∧
      before.admit stream span = some after := by
  unfold Receiver.admit at taken
  split at taken
  · contradiction
  · cases phase : s.phase with
    | unsupported | stopped => simp [phase] at taken
    | active epoch iv ingress =>
      simp only [phase] at taken
      cases admitted : ingress.admit stream span with
      | none => simp [admitted] at taken
      | some after =>
        simp [admitted] at taken
        cases taken
        exact ⟨rfl, epoch, iv, ingress, after, rfl, rfl, admitted⟩

theorem admit_valid {P : Prims} {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {s next : Receiver}
    {span : _root_.ByteStream.Service.Range} (valid : s.Valid P limits stream)
    (taken : s.admit stream span = some next) : next.Valid P limits stream := by
  obtain ⟨same, epoch, iv, before, after, oldPhase, newPhase, admitted⟩ := admit_cursor taken
  simp only [Receiver.Valid, oldPhase, Phase.Valid] at valid
  simp only [Receiver.Valid, newPhase, Phase.Valid, same]
  exact ⟨valid.1, valid.2.1, valid.2.2.1,
    PacketFraming.ingress_admit_valid valid.2.2.2 admitted⟩

theorem advance_valid {P : Prims} {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {s next : Receiver}
    (valid : s.Valid P limits stream) (taken : s.advance P limits = some next) :
    next.Valid P limits stream := by
  obtain ⟨same, epoch, iv, before, after, oldPhase, newPhase, advanced⟩ := advance_cursor taken
  simp only [Receiver.Valid, oldPhase, Phase.Valid] at valid
  simp only [Receiver.Valid, newPhase, Phase.Valid, same]
  exact ⟨valid.1, valid.2.1, valid.2.2.1,
    PacketFraming.ingress_advance_valid valid.2.2.2 advanced⟩

theorem dispatch_valid {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (configValid : c.Valid) {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {s next : Receiver}
    (valid : s.Valid P limits stream) (taken : s.dispatch P codec c limits = some next) :
    next.Valid P limits stream := by
  obtain ⟨epoch, iv, ingress, _, oldPhase, _, _, _, newPhase⟩ := dispatch_refines configValid taken
  simp only [Receiver.Valid, oldPhase, Phase.Valid] at valid
  unfold Receiver.Valid
  rw [newPhase]
  exact prepare_valid P limits stream _ _ _ valid.2.2.2.2

theorem takeInput_error_closed {c : SshSpec.Config} {s next : State} {reason : UInt32}
    (taken : takeInput c s (.transportError reason) = some next) : next.closed = true := by
  simp only [takeInput] at taken
  split at taken
  · cases taken
    unfold disconnect
    split <;> rfl
  · contradiction

theorem unsupported_valid {P : Prims} {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {c : SshSpec.Config} {s next : Receiver}
    (taken : s.failUnsupported c = some next) : next.Valid P limits stream := by
  unfold Receiver.failUnsupported at taken
  cases phase : s.phase with
  | active | stopped => simp [phase] at taken
  | unsupported =>
    simp only [phase] at taken
    cases engineStep : takeInput c s.engine (.transportError SSH_DISCONNECT_KEY_EXCHANGE_FAILED) with
    | none => simp [engineStep] at taken
    | some after =>
      simp [engineStep] at taken
      cases taken
      exact takeInput_error_closed engineStep

/-- Every cipher admitted by the RFC name table has a fixed small key.
This is derived from negotiation, not a blanket cap on peer data. -/
theorem named_key_size {label : Bytes} {algorithm : CipherAlg}
    (selected : cipherAlgOf label = some algorithm) : algorithm.keyLen ≤ 32 := by
  have choose (p : Prop) [Decidable p] (left right : Option CipherAlg)
      (hl : ∀ a, left = some a → a.keyLen ≤ 32)
      (hr : ∀ a, right = some a → a.keyLen ≤ 32) :
      ∀ a, (if p then left else right) = some a → a.keyLen ≤ 32 := by
    intro a same
    split at same
    · exact hl a same
    · exact hr a same
  have bound : ∀ a, cipherAlgOf label = some a → a.keyLen ≤ 32 := by
    unfold cipherAlgOf
    repeat' apply choose
    all_goals intro a same
    all_goals cases same
    all_goals decide
  exact bound algorithm selected

theorem epoch_key_size {material : Option Material} {epoch : EpochState}
    (selected : Interface.epochOf material .c2s = some epoch) : epoch.cipher.keyLen ≤ 32 := by
  cases material with
  | none => simp [Interface.epochOf] at selected; cases selected; decide
  | some material =>
    simp only [Interface.epochOf, dirAlgNames] at selected
    cases enc : cipherAlgOf material.negotiated.encC2S with
    | none => simp [enc] at selected
    | some algorithm =>
      cases mac : macAlgOf material.negotiated.macC2S with
      | none => simp [enc, mac] at selected
      | some macAlgorithm =>
        cases comp : compAlgOf material.negotiated.compC2S with
        | none => simp [enc, mac, comp] at selected
        | some compression =>
          simp [enc, mac, comp] at selected
          cases selected
          exact named_key_size enc

def Phase.retained : Phase → Nat
  | .active epoch iv ingress =>
      ingress.backing + (PacketFraming.pending ingress.frame).length +
        iv.length + epoch.iv.length + epoch.encKey.length + epoch.macKey.length
  | _ => 0

/-- All byte storage belonging to this receive adapter, including both
the current CBC cursor and the epoch's initial IV. Engine queues and cipher
working storage are separate. The 84 bytes are 16 + 16 + 32 + 20. -/
theorem memory {P : Prims} {limits : PacketOpening.Limits} (limitsValid : limits.Valid)
    {stream : _root_.ByteStream.Ownership.Limits} {s : Receiver} (valid : s.Valid P limits stream) :
    s.phase.retained ≤ stream.backing + limits.total.toNat + 84 := by
  cases phase : s.phase with
  | stopped | unsupported => simp [Phase.retained]
  | active epoch iv ingress =>
    simp only [Receiver.Valid, phase, Phase.Valid] at valid
    have key := epoch_key_size valid.2.1
    have ivSize : epoch.cipher.ivLen ≤ 16 := by
      cases alg : epoch.cipher with
      | cbc b keyLen => cases b <;> simp [CipherAlg.ivLen, BlockAlg.blockLen]
      | none | des3Cbc | arcfour => decide
    have macSize : epoch.mac.keyLen ≤ 20 := by cases epoch.mac <;> decide
    have lengths := valid.2.2.1
    simp only [supported, Bool.and_eq_true, beq_iff_eq] at lengths
    have bytes := PacketFraming.ingress_memory (PacketOpening.config_valid epoch limitsValid) valid.2.2.2
    change ingress.backing + (PacketFraming.pending ingress.frame).length ≤
      stream.backing + limits.total.toNat at bytes
    simp only [Phase.retained]
    omega

theorem closed_persists {c : SshSpec.Config} {s next : State} {i : Input} {o : Observation}
    (step : Transition c s i o next) (closed : s.closed = true) : next.closed = true := by
  cases step with
  | step _ _ _ actual =>
    cases actual
    all_goals try exact closed
    all_goals try simp_all only [Bool.false_eq_true]
    unfold readData
    split <;> exact closed
  | refused | emptyTransport | emptyNotice => exact closed
  | silentFailure => assumption

def Receiver.withEngine (s : Receiver) (next : State) : Receiver :=
  ⟨next, if next.closed then .stopped else s.phase⟩

/-- Peer identification, packets and transport termination must enter by
their adapters. Ordinary engine work can proceed while a packet is held. -/
def localInput : Input → Bool
  | .receive _ | .peerIdentification _ | .invalidIdentification |
      .transportError _ | .transportLost => false
  | _ => true

inductive Local (c : SshSpec.Config) : Receiver → Input → Observation → Receiver → Prop
  | step {s : Receiver} {next : State} {i : Input} {o : Observation} :
      localInput i = true → Transition c s.engine i o next →
      Local c s i o (s.withEngine next)

theorem local_refines {c : SshSpec.Config} {s next : Receiver} {i : Input} {o : Observation}
    (step : Local c s i o next) : Transition c s.engine i o next.engine := by
  cases step with
  | step _ actual => exact actual

theorem local_valid {P : Prims} {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {c : SshSpec.Config}
    {s next : Receiver} {i : Input} {o : Observation} (valid : s.Valid P limits stream)
    (step : Local c s i o next) : next.Valid P limits stream := by
  cases step with
  | @step next i o allowed actual =>
    have same := ReceiveKeys.local_transition actual (by
      intro packet eq
      subst i
      simp [localInput] at allowed)
    have material := congrArg Prod.snd same
    change next.receiveMaterial = s.engine.receiveMaterial at material
    dsimp only [Receiver.withEngine, Receiver.Valid]
    split
    · assumption
    · rename_i live
      have live : next.closed = false := Bool.eq_false_iff.mpr live
      cases phase : s.phase with
      | active ctx iv ingress =>
        simp only [Receiver.Valid, phase, Phase.Valid] at valid
        exact ⟨live, material ▸ valid.2.1, valid.2.2⟩
      | unsupported => exact live
      | stopped =>
        have closed : s.engine.closed = true := by simpa only [Receiver.Valid, phase, Phase.Valid] using valid
        have := closed_persists actual closed
        simp [live] at this

theorem drain_notice (c : SshSpec.Config) (valid : c.Valid) (s : Receiver)
    {notice : Notice} {tail : List Notice} (queued : s.engine.notices = notice :: tail) :
    Local c s .drainNotice (.notice (some notice))
      (s.withEngine { s.engine with notices := tail }) := by
  apply Local.step rfl
  · simpa only [observe, queued, List.head?_cons] using
      Transition.step _ _ _ valid (EngineStep.drainNotice s.engine notice tail queued)

theorem drain_transport (c : SshSpec.Config) (valid : c.Valid) (s : Receiver)
    {output : TransportOutput} {tail : List TransportOutput} (queued : s.engine.output = output :: tail) :
    Local c s .drainTransport (.transport (some output))
      (s.withEngine { s.engine with output := tail }) := by
  apply Local.step rfl
  · simpa only [observe, queued, List.head?_cons] using
      Transition.step _ _ _ valid (EngineStep.drainTransport s.engine output tail queued)

def Receiver.lose (s : Receiver) : Receiver :=
  ⟨if s.engine.closed then { s.engine with output := [.close], unaccounted := none }
   else stop { s.engine with output := [], unaccounted := none } SSH_DISCONNECT_CONNECTION_LOST,
   .stopped⟩

theorem loss_refines (c : SshSpec.Config) (valid : c.Valid) (s : Receiver) :
    Transition c s.engine .transportLost .none s.lose.engine := by
  cases closed : s.engine.closed
  · simpa only [Receiver.lose, closed, Bool.false_eq_true, ite_false, observe] using
      (Transition.step _ _ _ valid (EngineStep.transportLost s.engine closed))
  · simpa only [Receiver.lose, closed, ite_true, observe] using
      (Transition.step _ _ _ valid (EngineStep.transportLostClosed s.engine closed))

theorem loss_valid (P : Prims) (limits : PacketOpening.Limits)
    (stream : _root_.ByteStream.Ownership.Limits) (s : Receiver) : s.lose.Valid P limits stream := by
  cases closed : s.engine.closed <;> simp [Receiver.Valid, Receiver.lose, closed, Phase.Valid, stop]

def Receiver.control (s : Receiver) : _root_.ByteStream.Service.Event → Option Receiver
  | .ended _ => if s.room then some s.lose else none
  | .readFailed _ | .writeFailed _ | .failed _ => some s.lose
  | _ => none

theorem control_refines {c : SshSpec.Config} (valid : c.Valid) {s next : Receiver}
    {event : _root_.ByteStream.Service.Event} (taken : s.control event = some next) :
    Transition c s.engine .transportLost .none next.engine ∧ next.phase = .stopped := by
  cases event <;> simp only [Receiver.control] at taken
  all_goals try contradiction
  case ended =>
    split at taken
    · cases taken; exact ⟨loss_refines c valid s, rfl⟩
    · contradiction
  all_goals cases taken; exact ⟨loss_refines c valid s, rfl⟩

theorem control_valid {P : Prims} {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {s next : Receiver}
    {event : _root_.ByteStream.Service.Event} (taken : s.control event = some next) :
    next.Valid P limits stream := by
  cases event <;> simp only [Receiver.control] at taken
  all_goals try contradiction
  case ended =>
    split at taken
    · cases taken; exact loss_valid P limits stream s
    · contradiction
  all_goals cases taken; exact loss_valid P limits stream s

/-- EOF cannot overtake owned bytes or a packet waiting for authentication. -/
theorem ended_waits {s : Receiver} {epoch : EpochState} {iv : Bytes}
    {ingress : PacketFraming.Ingress} (phase : s.phase = .active epoch iv ingress)
    (blocked : ingress.room = false) (origin : _root_.ByteStream.Service.ReceiveEnd) :
    s.control (.ended origin) = none := by
  simp [Receiver.control, Receiver.room, phase, blocked]

theorem room_takes {stream : _root_.ByteStream.Ownership.Limits} {s : Receiver}
    {span : _root_.ByteStream.Service.Range} (available : s.room = true)
    (fits : span.footprint.Fits stream) : ∃ next, s.admit stream span = some next := by
  cases phase : s.phase with
  | stopped | unsupported => simp [Receiver.room, phase] at available
  | active epoch iv ingress =>
    simp only [Receiver.room, phase, Bool.and_eq_true, Bool.not_eq_true'] at available
    have admitted := PacketFraming.ingress_room_takes available.2 fits
    exact ⟨{ s with phase := .active epoch iv { ingress with held := some span } },
      by simp [Receiver.admit, available.1, phase, admitted]⟩

theorem prepare_active {limits : PacketOpening.Limits} {engine : State}
    {supply : EpochState → Bytes} {held : Option _root_.ByteStream.Service.Range}
    {epoch : EpochState} {iv : Bytes} {ingress : PacketFraming.Ingress}
    (prepared : prepare limits engine supply held = .active epoch iv ingress) :
    engine.closed = false ∧ Interface.epochOf engine.receiveMaterial .c2s = some epoch ∧
      iv = supply epoch ∧
      ingress = ⟨PacketFraming.initial (PacketOpening.config epoch limits.total), held⟩ := by
  unfold prepare at prepared
  split at prepared
  · contradiction
  · rename_i live
    have live : engine.closed = false := Bool.eq_false_iff.mpr live
    split at prepared
    · contradiction
    · rename_i selectedEpoch selected
      split at prepared
      · cases prepared; exact ⟨live, selected, rfl, rfl⟩
      · contradiction

theorem dispatch_context {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (valid : c.Valid) {limits : PacketOpening.Limits} {s next : Receiver}
    {epoch : EpochState} {iv : Bytes} {ingress : PacketFraming.Ingress}
    (taken : s.dispatch P codec c limits = some next) (active : next.phase = .active epoch iv ingress) :
    ∃ oldEpoch oldIV oldIngress,
      s.phase = .active oldEpoch oldIV oldIngress ∧
      iv = (if next.engine.receiveEpoch = s.engine.receiveEpoch then
        afterPacket oldEpoch oldIV oldIngress.frame else epoch.iv) ∧
      ingress.frame = PacketFraming.initial (PacketOpening.config epoch limits.total) ∧
      ingress.held = oldIngress.held := by
  obtain ⟨oldEpoch, oldIV, oldIngress, _, oldPhase, _, _, _, newPhase⟩ := dispatch_refines valid taken
  obtain ⟨_, _, cursor, frame⟩ := prepare_active (newPhase.symm.trans active)
  exact ⟨oldEpoch, oldIV, oldIngress, oldPhase, cursor, by rw [frame], by rw [frame]⟩

/-- The NEWKEYS transition commits before the next packet starts. The
unread owner is preserved, but its next header uses the new epoch's IV. -/
theorem dispatch_rekeys {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (valid : c.Valid) {limits : PacketOpening.Limits} {s next : Receiver}
    {epoch : EpochState} {iv : Bytes} {ingress : PacketFraming.Ingress}
    (taken : s.dispatch P codec c limits = some next) (active : next.phase = .active epoch iv ingress)
    (changed : next.engine.receiveEpoch ≠ s.engine.receiveEpoch) : iv = epoch.iv := by
  obtain ⟨_, _, _, _, cursor, _, _⟩ := dispatch_context valid taken active
  simpa only [ite_eq_right changed] using cursor

theorem dispatch_same_material {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (valid : c.Valid) {limits : PacketOpening.Limits} {s next : Receiver}
    (taken : s.dispatch P codec c limits = some next)
    (same : next.engine.receiveEpoch = s.engine.receiveEpoch) :
    next.engine.receiveMaterial = s.engine.receiveMaterial := by
  obtain ⟨_, _, _, _, _, _, engineStep, _, _⟩ := dispatch_refines valid taken
  exact takeInput_same_epoch engineStep same

theorem dispatch_same_context {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (configValid : c.Valid) {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {s next : Receiver}
    (valid : s.Valid P limits stream) {epoch newEpoch : EpochState} {iv newIV : Bytes}
    {ingress newIngress : PacketFraming.Ingress}
    (oldPhase : s.phase = .active epoch iv ingress)
    (newPhase : next.phase = .active newEpoch newIV newIngress)
    (taken : s.dispatch P codec c limits = some next)
    (same : next.engine.receiveEpoch = s.engine.receiveEpoch) : newEpoch = epoch := by
  have nextValid := dispatch_valid configValid valid taken
  simp only [Receiver.Valid, oldPhase, Phase.Valid] at valid
  simp only [Receiver.Valid, newPhase, Phase.Valid] at nextValid
  have material := dispatch_same_material configValid taken same
  have selected := nextValid.2.1
  rw [material, valid.2.1] at selected
  exact (Option.some.inj selected).symm

inductive Step (P : Prims) (codec : Ssh.Interface.Codec) (c : SshSpec.Config)
    (limits : PacketOpening.Limits) (stream : _root_.ByteStream.Ownership.Limits) :
    Receiver → Receiver → Prop where
  | admit {s next span} : s.admit stream span = some next → Step P codec c limits stream s next
  | advance {s next} : s.advance P limits = some next → Step P codec c limits stream s next
  | dispatch {s next} : s.dispatch P codec c limits = some next → Step P codec c limits stream s next
  | unsupported {s next} : s.failUnsupported c = some next → Step P codec c limits stream s next
  | engine {s next i o} : Local c s i o next → Step P codec c limits stream s next
  | control {s next event} : s.control event = some next → Step P codec c limits stream s next

theorem step_valid {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (configValid : c.Valid) {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {s next : Receiver}
    (valid : s.Valid P limits stream) (step : Step P codec c limits stream s next) :
    next.Valid P limits stream := by
  cases step with
  | admit taken => exact admit_valid valid taken
  | advance taken => exact advance_valid valid taken
  | dispatch taken => exact dispatch_valid configValid valid taken
  | unsupported taken => exact unsupported_valid taken
  | engine taken => exact local_valid valid taken
  | control taken => exact control_valid taken

theorem run_valid {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (configValid : c.Valid) {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {s next : Receiver}
    (valid : s.Valid P limits stream)
    (run : Relation.ReflTransGen (Step P codec c limits stream) s next) :
    next.Valid P limits stream := by
  induction run with
  | refl => exact valid
  | tail _ step ih => exact step_valid configValid ih step

theorem run_memory {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (configValid : c.Valid) {limits : PacketOpening.Limits} (limitsValid : limits.Valid)
    {stream : _root_.ByteStream.Ownership.Limits} {s next : Receiver}
    (valid : s.Valid P limits stream)
    (run : Relation.ReflTransGen (Step P codec c limits stream) s next) :
    next.phase.retained ≤ stream.backing + limits.total.toNat + 84 :=
  memory limitsValid (run_valid configValid valid run)

#print axioms takeInput_refines
#print axioms takeInput_same_epoch
#print axioms advance_cursor
#print axioms dispatch_refines
#print axioms unsupported_refines
#print axioms initial_valid
#print axioms admit_valid
#print axioms advance_valid
#print axioms dispatch_valid
#print axioms unsupported_valid
#print axioms memory
#print axioms local_refines
#print axioms local_valid
#print axioms drain_notice
#print axioms drain_transport
#print axioms loss_refines
#print axioms loss_valid
#print axioms control_refines
#print axioms ended_waits
#print axioms room_takes
#print axioms dispatch_context
#print axioms dispatch_rekeys
#print axioms dispatch_same_material
#print axioms dispatch_same_context
#print axioms run_memory

end SshSpec.ByteStream.PacketReceiver
