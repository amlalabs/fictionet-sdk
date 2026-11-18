import SshPacketReceiver

/-! Actual receiver dispatch continues the protocol cipher across packets. -/

namespace SshSpec.ByteStream.PacketReceiver

open Ssh

def encrypted (epoch : EpochState) (wire : Bytes) : Bytes :=
  wire.take (wire.length - epoch.mac.len)

theorem encrypted_aligned {P : Prims} {epoch : EpochState} {iv wire : Bytes} {limit : UInt64}
    (valid : PacketFraming.Valid (PacketOpening.config epoch limit) (cipher P epoch iv) (.ready wire)) :
    epoch.cipher.framingBlock ∣ (encrypted epoch wire).length := by
  obtain ⟨n, _, _, _, size, _, aligned⟩ := PacketCipher.ready_partition valid
  rw [PacketOpening.mac_exact] at size
  rw [PacketFraming.header_exact, PacketOpening.block_exact] at aligned
  have minimum : 8 ≤ epoch.cipher.framingBlock := by
    cases alg : epoch.cipher with
    | cbc b keyLen => cases b <;> simp [CipherAlg.framingBlock, BlockAlg.blockLen]
    | none | des3Cbc | arcfour => decide
  rw [Nat.max_eq_left minimum] at aligned
  exact Nat.dvd_of_mod_eq_zero (by simpa only [encrypted, size] using aligned)

theorem afterPacket_continues {P : Prims} {epoch : EpochState} {iv wire : Bytes} {limit : UInt64}
    (available : supported epoch iv = true)
    (valid : PacketFraming.Valid (PacketOpening.config epoch limit) (cipher P epoch iv) (.ready wire))
    (following : Bytes) :
    (cipher P epoch iv).decrypt (encrypted epoch wire ++ following) =
      (cipher P epoch iv).decrypt (encrypted epoch wire) ++
        (cipher P epoch (afterPacket epoch iv (.ready wire))).decrypt following := by
  have aligned := encrypted_aligned valid
  cases alg : epoch.cipher with
  | none => simp [cipher, alg, CipherAlg.cipher, Cipher.none]
  | arcfour => simp [supported, alg] at available
  | des3Cbc =>
    simp only [alg, CipherAlg.framingBlock] at aligned
    simpa [cipher, afterPacket, alg, encrypted, CipherAlg.framingBlock] using
      PacketCipher.des3_checkpoint P epoch.encKey iv (encrypted epoch wire) following aligned
  | cbc b keyLen =>
    simp only [alg, CipherAlg.framingBlock] at aligned
    simpa [cipher, afterPacket, alg, encrypted, CipherAlg.framingBlock] using
      PacketCipher.cbc_checkpoint P b keyLen epoch.encKey iv (encrypted epoch wire) following aligned

/-- This is about the actual composed receiver, not a caller-supplied
replacement cipher. An unchanged engine epoch preserves its key material;
dispatch carries the last ciphertext block into the following packet. -/
theorem dispatch_continues {P : Prims} {codec : Ssh.Interface.Codec} {c : SshSpec.Config}
    (configValid : c.Valid) {limits : PacketOpening.Limits}
    {stream : _root_.ByteStream.Ownership.Limits} {s next : Receiver}
    (valid : s.Valid P limits stream) {epoch newEpoch : EpochState} {iv newIV wire : Bytes}
    {ingress newIngress : PacketFraming.Ingress}
    (oldPhase : s.phase = .active epoch iv ingress) (ready : ingress.frame = .ready wire)
    (newPhase : next.phase = .active newEpoch newIV newIngress)
    (taken : s.dispatch P codec c limits = some next)
    (same : next.engine.receiveEpoch = s.engine.receiveEpoch) (following : Bytes) :
    (cipher P epoch iv).decrypt (encrypted epoch wire ++ following) =
      (cipher P epoch iv).decrypt (encrypted epoch wire) ++
        (cipher P newEpoch newIV).decrypt following := by
  obtain rfl := dispatch_same_context configValid valid oldPhase newPhase taken same
  obtain ⟨oldEpoch, oldIV, oldIngress, phase, cursor, _, _⟩ := dispatch_context configValid taken newPhase
  rw [oldPhase] at phase
  cases phase
  simp only [ite_eq_left same, ready] at cursor
  rw [cursor]
  simp only [Receiver.Valid, oldPhase, Phase.Valid] at valid
  have framed := valid.2.2.2.1
  rw [ready] at framed
  exact afterPacket_continues valid.2.2.1 framed following

#print axioms encrypted_aligned
#print axioms afterPacket_continues
#print axioms dispatch_continues

end SshSpec.ByteStream.PacketReceiver
