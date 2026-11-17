import SshIdentification
import SshPacketReceiver

/-! Identification hands its unread owned suffix to the binary receiver. -/

namespace SshSpec.ByteStream.PacketReceiver

theorem identification_state {c : SshSpec.Config} {s next : State} {ident : Identification}
    (step : Transition c s (.peerIdentification ident) .none next) :
    next = { s with peerIdentification := some ident } := by
  cases step with
  | step _ _ _ actual => cases actual; rfl
  | silentFailure =>
    have impossible : (∃ p, Input.peerIdentification ident = .receive p) ∨
        Input.peerIdentification ident = .process ∨
        (∃ r, Input.peerIdentification ident = .transportError r) ∨
        Input.peerIdentification ident = .invalidIdentification := by assumption
    simp at impossible

theorem invalid_identification_closed {c : SshSpec.Config} {s next : State}
    (step : Transition c s .invalidIdentification .none next) : next.closed = true := by
  cases step with
  | step _ _ _ actual =>
    cases actual
    unfold disconnect
    split <;> rfl
  | silentFailure => assumption

theorem initial_context (limits : PacketOpening.Limits) (s : State)
    (owner : Option _root_.ByteStream.Service.Range)
    (live : s.closed = false) (keys : s.receiveMaterial = none) :
    (initial limits s owner).phase = .active Ssh.EpochState.initial []
      ⟨PacketFraming.initial (PacketOpening.config Ssh.EpochState.initial limits.total), owner⟩ := by
  simp [initial, prepare, live, keys, Interface.epochOf, supported, Ssh.EpochState.initial,
    Ssh.CipherAlg.ivLen, Ssh.CipherAlg.keyLen, Ssh.MacAlg.keyLen]

/-- Successful identification starts in the protocol's initial none epoch.
Invalid identification leaves a stopped receiver. In either case the exact
engine result is retained, including both sequence counters. -/
theorem identification_start {c : SshSpec.Config} {mode : Ssh.IdentMode}
    {s next : State} {ingress : Identification.Ingress}
    {owner : Option _root_.ByteStream.Service.Range}
    (handed : Identification.Handoff c mode s ingress next owner)
    (live : s.closed = false) (keys : s.receiveMaterial = none) (limits : PacketOpening.Limits) :
    (initial limits next owner).engine = next ∧
      ((initial limits next owner).phase = .stopped ∨
        (initial limits next owner).phase = .active Ssh.EpochState.initial []
          ⟨PacketFraming.initial (PacketOpening.config Ssh.EpochState.initial limits.total), owner⟩) := by
  constructor
  · rfl
  · cases handed with
    | ready _ decoded step =>
      rcases Identification.decode_cases decoded with ⟨ident, rfl, _⟩ | rfl
      · right
        obtain rfl := identification_state step
        exact initial_context limits _ _ live keys
      · left
        have closed := invalid_identification_closed step
        simp [initial, prepare, closed]

/-- The identification phase's held owner already meets the same stream
limits; no grant, lease number or new buffer is manufactured at handoff. -/
theorem identification_start_valid {P : Ssh.Prims} {c : SshSpec.Config} {mode : Ssh.IdentMode}
    {s next : State} {ingress : Identification.Ingress}
    {owner : Option _root_.ByteStream.Service.Range} {stream : _root_.ByteStream.Ownership.Limits}
    (valid : ingress.Valid stream) (handed : Identification.Handoff c mode s ingress next owner)
    (limits : PacketOpening.Limits) : (initial limits next owner).Valid P limits stream := by
  have ownerEq := (Identification.handoff_preserves handed).1
  apply initial_valid
  simpa only [ownerEq] using valid.2

#print axioms identification_state
#print axioms identification_start
#print axioms identification_start_valid

end SshSpec.ByteStream.PacketReceiver
