import SshPacketCipher

/-!
Opening uses the negotiated receive MAC and the engine's sequence number.
It produces compressed payloads only after the codec authenticates them.
Message delivery below covers the negotiated none compression method. The
zlib direction and the ARCFOUR cursor require their own stateful adapters.
-/

namespace SshSpec.ByteStream.PacketOpening

open Ssh

def config (epoch : EpochState) (limit : UInt64) : PacketFraming.Config :=
  ⟨UInt64.ofNat epoch.cipher.framingBlock, UInt64.ofNat epoch.mac.len, limit⟩

theorem block_exact (epoch : EpochState) (limit : UInt64) :
    (config epoch limit).block.toNat = epoch.cipher.framingBlock := by
  cases cipher : epoch.cipher with
  | cbc b key => cases b <;> simp [config, cipher, CipherAlg.framingBlock, BlockAlg.blockLen]
  | none | des3Cbc | arcfour => simp [config, cipher, CipherAlg.framingBlock]

theorem mac_exact (epoch : EpochState) (limit : UInt64) :
    (config epoch limit).mac.toNat = epoch.mac.len := by
  cases mac : epoch.mac <;> simp [config, mac, MacAlg.len]

theorem framing_exact (P : Prims) (epoch : EpochState) (limit : UInt64) :
    (config epoch limit).framing (epoch.mac.compute P epoch.macKey) = epoch.framing P := by
  simp only [PacketFraming.Config.framing, block_exact, mac_exact, EpochState.framing]

/-- Cipher snapshots are supplied by the receive cursor, fixed while the
packet is collected. The MAC function and sequence are never packet inputs. -/
def openReady (P : Prims) (codec : Ssh.Interface.Codec) (epoch : EpochState)
    (limit : UInt64) (seq : UInt32) (cipher : Cipher) : PacketFraming.Framer → Option Bytes
  | .ready wire =>
      let encrypted := wire.take (wire.length - epoch.mac.len)
      let tag := wire.drop (wire.length - epoch.mac.len)
      codec.openPacket (epoch.framing P) limit.toNat seq.toNat (cipher.decrypt encrypted) tag
  | _ => none

theorem opened_sound {P : Prims} {codec : Ssh.Interface.Codec}
    (law : Ssh.Interface.CodecObligations P codec) {epoch : EpochState}
    {limit : UInt64} {seq : UInt32} {cipher : Cipher} {wire payload : Bytes}
    (opened : openReady P codec epoch limit seq cipher (.ready wire) = some payload) :
    RecvPacketForm (epoch.framing P) limit.toNat seq.toNat payload
      (cipher.decrypt (wire.take (wire.length - epoch.mac.len)))
      (wire.drop (wire.length - epoch.mac.len)) :=
  law.openSound _ _ _ _ _ _ opened

theorem opened_complete {P : Prims} {codec : Ssh.Interface.Codec}
    (law : Ssh.Interface.CodecObligations P codec) {epoch : EpochState}
    {limit : UInt64} {seq : UInt32} {cipher : Cipher} {wire payload : Bytes}
    (packet : RecvPacketForm (epoch.framing P) limit.toNat seq.toNat payload
      (cipher.decrypt (wire.take (wire.length - epoch.mac.len)))
      (wire.drop (wire.length - epoch.mac.len))) :
    (openReady P codec epoch limit seq cipher (.ready wire)).isSome = true :=
  law.openComplete _ _ _ _ _ ⟨payload, packet⟩

/-- A ready allocation alone never authorizes a MAC mismatch. -/
theorem bad_mac_refused {P : Prims} {codec : Ssh.Interface.Codec}
    (law : Ssh.Interface.CodecObligations P codec) {epoch : EpochState}
    {limit : UInt64} {seq : UInt32} {cipher : Cipher} {wire : Bytes}
    (bad : wire.drop (wire.length - epoch.mac.len) ≠
      epoch.mac.compute P epoch.macKey seq.toNat
        (cipher.decrypt (wire.take (wire.length - epoch.mac.len)))) :
    openReady P codec epoch limit seq cipher (.ready wire) = none := by
  cases opened : openReady P codec epoch limit seq cipher (.ready wire) with
  | none => rfl
  | some payload =>
    obtain ⟨_, _, _, _, _, mac, _, _⟩ := opened_sound law opened
    exact False.elim (bad mac)

def deliver (codec : Ssh.Interface.Codec) (s : State) (payload : Bytes) : Input :=
  if SshSpec.skipping s then .receive ⟨.unrecognized (payload.headD 0) payload.tail, payload⟩
  else match codec.receive (Interface.recvCtx s payload) payload with
    | .accept message => .receive ⟨message, payload⟩
    | .reject _ | .rejectContent _ => .transportError SSH_DISCONNECT_PROTOCOL_ERROR

theorem deliver_allowed {P : Prims} {codec : Ssh.Interface.Codec}
    (law : Ssh.Interface.CodecObligations P codec) (s : State) (payload : Bytes) :
    Interface.PayloadInput s payload (deliver codec s payload) := by
  unfold deliver
  split
  · rename_i skip
    exact ⟨rfl, Or.inl ⟨skip, rfl⟩⟩
  · rename_i ordinary
    have noSkip : SshSpec.skipping s = false := Bool.eq_false_iff.mpr ordinary
    have received := law.receive (Interface.recvCtx s payload) payload
    cases decoded : codec.receive (Interface.recvCtx s payload) payload with
    | accept message => exact ⟨rfl, Or.inr ⟨noSkip, decoded ▸ received⟩⟩
    | reject error => exact ⟨noSkip, rfl, Or.inl ⟨error, decoded ▸ received⟩⟩
    | rejectContent message => exact ⟨noSkip, rfl, Or.inr ⟨message, decoded ▸ received⟩⟩

theorem deliver_taken {c : SshSpec.Config} (valid : c.Valid)
    (codec : Ssh.Interface.Codec) (s : State) (payload : Bytes)
    (live : s.closed = false) (identified : s.peerIdentification.isSome = true)
    (ours : s.identificationSent = true) (room : receiveRoom c s) :
    ∃ next, Transition c s (deliver codec s payload) .none next := by
  unfold deliver
  split
  · exact ⟨_, .step _ _ _ valid (.receive s _ live identified ours room)⟩
  · split
    · exact ⟨_, .step _ _ _ valid (.receive s _ live identified ours room)⟩
    · exact ⟨_, .step _ _ _ valid (.transportError s _ live (by intro _; decide))⟩
    · exact ⟨_, .step _ _ _ valid (.transportError s _ live (by intro _; decide))⟩

structure Limits where
  total : UInt64
  payload : UInt64
  deriving DecidableEq, Repr

def Limits.Valid (limits : Limits) : Prop :=
  35000 ≤ limits.total.toNat ∧ 32768 ≤ limits.payload.toNat

theorem limits_agree {limits : Limits} (valid : limits.Valid) :
    RecvLimits ⟨limits.payload.toNat, limits.total.toNat⟩ := ⟨valid.2, valid.1⟩

theorem config_valid (epoch : EpochState) {limits : Limits} (valid : limits.Valid) :
    (config epoch limits.total).Valid := by
  have blockBound : epoch.cipher.framingBlock ≤ 16 := by
    cases cipher : epoch.cipher with
    | cbc b key => cases b <;> simp [CipherAlg.framingBlock, BlockAlg.blockLen]
    | none | des3Cbc | arcfour => decide
  change (config epoch limits.total).header.toNat ≤ limits.total.toNat
  rw [PacketFraming.header_exact, block_exact]
  have := valid.1
  omega

/-- None compression is selected from the installed receive material.
Authentication failure and allocation refusal are terminal results, not
requests for more stream data. Incomplete framing or an unsupported epoch
returns none. The caller must use an adapter for its advertised algorithms. -/
def input (P : Prims) (codec : Ssh.Interface.Codec) (limits : Limits) (cipher : Cipher)
    (s : State) : PacketFraming.Framer → Option (Except UInt32 Input)
  | .rejected _ => some (.error SSH_DISCONNECT_PROTOCOL_ERROR)
  | .ready wire => do
      let epoch ← Interface.epochOf s.receiveMaterial .c2s
      if epoch.comp = .none then
        match openReady P codec epoch limits.total s.receiveSequence cipher (.ready wire) with
        | none => some (.error SSH_DISCONNECT_MAC_ERROR)
        | some payload =>
            if payload.length ≤ limits.payload.toNat then some (.ok (deliver codec s payload))
            else some (.error SSH_DISCONNECT_PROTOCOL_ERROR)
      else none
  | _ => none

def resultInput : Except UInt32 Input → Input
  | .ok i => i
  | .error reason => .transportError reason

theorem input_sound {P : Prims} {codec : Ssh.Interface.Codec}
    (law : Ssh.Interface.CodecObligations P codec) {limits : Limits} {cipher : Cipher}
    {s : State} {wire : Bytes} {i : Input}
    (accepted : input P codec limits cipher s (.ready wire) = some (.ok i)) :
    ∃ epoch payload,
      Interface.epochOf s.receiveMaterial .c2s = some epoch ∧ epoch.comp = .none ∧
      RecvPacketForm (epoch.framing P) limits.total.toNat s.receiveSequence.toNat payload
        (cipher.decrypt (wire.take (wire.length - epoch.mac.len)))
        (wire.drop (wire.length - epoch.mac.len)) ∧
      payload.length ≤ limits.payload.toNat ∧ Interface.PayloadInput s payload i := by
  unfold input at accepted
  cases selected : Interface.epochOf s.receiveMaterial .c2s with
  | none => simp [selected] at accepted
  | some epoch =>
    simp only [selected, Bind.bind, Option.bind] at accepted
    split at accepted
    · rename_i uncompressed
      cases opened : openReady P codec epoch limits.total s.receiveSequence cipher (.ready wire) with
      | none => simp [opened] at accepted
      | some payload =>
        simp only [opened] at accepted
        split at accepted
        · rename_i bounded
          cases accepted
          exact ⟨epoch, payload, rfl, uncompressed, opened_sound law opened,
            bounded, deliver_allowed law s payload⟩
        · simp at accepted
    · contradiction

theorem failure_reason {P : Prims} {codec : Ssh.Interface.Codec} {limits : Limits}
    {cipher : Cipher} {s : State} {frame : PacketFraming.Framer} {reason : UInt32}
    (failed : input P codec limits cipher s frame = some (.error reason)) :
    reason = SSH_DISCONNECT_PROTOCOL_ERROR ∨ reason = SSH_DISCONNECT_MAC_ERROR := by
  cases frame with
  | head | body => simp [input] at failed
  | rejected => simp [input] at failed; exact Or.inl failed.symm
  | ready wire =>
    unfold input at failed
    cases selected : Interface.epochOf s.receiveMaterial .c2s with
    | none => simp [selected] at failed
    | some epoch =>
      simp only [selected, Bind.bind, Option.bind] at failed
      split at failed
      · cases opened : openReady P codec epoch limits.total s.receiveSequence cipher (.ready wire) with
        | none => simp [opened] at failed; exact Or.inr failed.symm
        | some payload =>
          simp only [opened] at failed
          split at failed
          · simp at failed
          · cases failed; exact Or.inl rfl
      · contradiction

/-- Error disposal does not wait for application data room. -/
theorem failure_taken {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (valid : c.Valid) {limits : Limits} {cipher : Cipher} {s : State}
    {frame : PacketFraming.Framer} {reason : UInt32} (live : s.closed = false)
    (failed : input P codec limits cipher s frame = some (.error reason)) :
    ∃ next, Transition c s (.transportError reason) .none next := by
  have allowed : disconnectReasonSendable reason = true := by
    rcases failure_reason failed with rfl | rfl <;> decide
  exact ⟨_, .step _ _ _ valid (.transportError s reason live (fun _ => allowed))⟩

/-- No framer reset occurs without the actual engine transition.
Authentication and NEWKEYS dispatch precede initialization of the next frame.
The next cursor must be selected from that resulting engine state. -/
inductive Handoff (P : Prims) (codec : Ssh.Interface.Codec) (c : SshSpec.Config)
    (limits : Limits) (cipher : Cipher) : State → PacketFraming.Ingress → State →
      Option _root_.ByteStream.Service.Range → Prop where
  | taken {s next : State} {ingress : PacketFraming.Ingress} {result : Except UInt32 Input} :
      input P codec limits cipher s ingress.frame = some result →
      Transition c s (resultInput result) .none next →
      Handoff P codec c limits cipher s ingress next ingress.held

theorem handoff_taken {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (valid : c.Valid) {limits : Limits} {cipher : Cipher} {s : State}
    {ingress : PacketFraming.Ingress} {result : Except UInt32 Input}
    (live : s.closed = false) (identified : s.peerIdentification.isSome = true)
    (ours : s.identificationSent = true) (room : receiveRoom c s)
    (accepted : input P codec limits cipher s ingress.frame = some result) :
    ∃ next, Handoff P codec c limits cipher s ingress next ingress.held := by
  cases result with
  | error reason =>
    obtain ⟨next, step⟩ := failure_taken valid live accepted
    exact ⟨next, .taken accepted step⟩
  | ok i =>
    have original := accepted
    cases frame : ingress.frame with
    | head | body | rejected => simp [frame, input] at accepted
    | ready wire =>
      simp only [frame, input] at accepted
      cases selected : Interface.epochOf s.receiveMaterial .c2s with
      | none => simp [selected] at accepted
      | some epoch =>
        simp only [selected, Bind.bind, Option.bind] at accepted
        split at accepted
        · cases opened : openReady P codec epoch limits.total s.receiveSequence cipher (.ready wire) with
          | none => simp [opened] at accepted
          | some payload =>
            simp only [opened] at accepted
            split at accepted
            · cases accepted
              obtain ⟨next, step⟩ := deliver_taken valid codec s payload live identified ours room
              exact ⟨next, .taken original step⟩
            · simp at accepted
        · contradiction

theorem ready_available (P : Prims) (codec : Ssh.Interface.Codec) (limits : Limits)
    (cipher : Cipher) (s : State) (wire : Bytes) {epoch : EpochState}
    (selected : Interface.epochOf s.receiveMaterial .c2s = some epoch)
    (uncompressed : epoch.comp = .none) :
    ∃ result, input P codec limits cipher s (.ready wire) = some result := by
  simp only [input, selected, Bind.bind, Option.bind, uncompressed, ite_true]
  cases openReady P codec epoch limits.total s.receiveSequence cipher (.ready wire) with
  | none => exact ⟨_, rfl⟩
  | some payload =>
    dsimp only
    split <;> exact ⟨_, rfl⟩

theorem handoff_preserves {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    {limits : Limits} {cipher : Cipher} {s next : State} {ingress : PacketFraming.Ingress}
    {owner : Option _root_.ByteStream.Service.Range}
    (handed : Handoff P codec c limits cipher s ingress next owner) :
    owner = ingress.held ∧ ∃ result,
      input P codec limits cipher s ingress.frame = some result ∧
      Transition c s (resultInput result) .none next := by
  cases handed with
  | taken accepted step => exact ⟨rfl, _, accepted, step⟩

#print axioms framing_exact
#print axioms config_valid
#print axioms opened_sound
#print axioms opened_complete
#print axioms bad_mac_refused
#print axioms deliver_allowed
#print axioms input_sound
#print axioms failure_taken
#print axioms handoff_taken
#print axioms ready_available
#print axioms handoff_preserves

end SshSpec.ByteStream.PacketOpening
