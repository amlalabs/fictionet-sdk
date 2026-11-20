import SshEngineSpec

/-! Receive keys change only at the accepted NEWKEYS boundary. -/

namespace SshSpec.ReceiveKeys

def keys (s : State) : Nat × Option Material := (s.receiveEpoch, s.receiveMaterial)

theorem disconnect_keys (s : State) (reason : UInt32) : keys (disconnect s reason) = keys s := by
  unfold disconnect
  split <;> rfl

theorem finish_keys (s : State) : keys (finishExchange s) = keys s := by
  unfold finishExchange
  repeat' first | rfl | split

theorem kexinit_keys (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    keys (receiveKexinit c s k payload) = keys s := by
  unfold receiveKexinit
  dsimp only
  have u : keys (if s.exchange.isNone then beginExchange c s else s) = keys s := by
    split <;> rfl
  generalize (if s.exchange.isNone then beginExchange c s else s) = t at u ⊢
  have f : keys (firstKexinitRefused t k).2 = keys t := by simp [keys]
  generalize firstKexinitRefused t k = r at f ⊢
  rw [← u, ← f]
  repeat' first | exact disconnect_keys _ _ | rfl | split

theorem dh_keys (c : Config) (s : State) (e : Int) : keys (receiveDh c s e) = keys s := by
  unfold receiveDh
  repeat' first | exact disconnect_keys _ _ | rfl | split
  dsimp only
  split
  · exact disconnect_keys _ _
  · split
    · exact disconnect_keys _ _
    · rfl

theorem newkeys (s : State) :
    keys (receiveNewkeys s) = keys s ∨ (receiveNewkeys s).receiveEpoch = s.receiveEpoch + 1 := by
  unfold receiveNewkeys
  repeat' first | exact Or.inl (disconnect_keys _ _) | split
  right
  exact congrArg Prod.fst (finish_keys _)

theorem receiveMessage_keys (c : Config) (s : State) (packet : Received) (seq : UInt32)
    (e : ExtInfo) :
    keys (receiveMessage c s packet seq e) = keys s ∨
      (receiveMessage c s packet seq e).receiveEpoch = s.receiveEpoch + 1 := by
  cases message : packet.message <;> simp only [receiveMessage, message]
  all_goals repeat' first
    | exact Or.inl rfl
    | exact Or.inl trivial
    | (left; apply kexinit_keys)
    | (left; apply dh_keys)
    | apply newkeys
    | split

theorem receivePacket_keys (c : Config) (s : State) (packet : Received) :
    keys (receivePacket c s packet) = keys s ∨
      (receivePacket c s packet).receiveEpoch = s.receiveEpoch + 1 := by
  unfold receivePacket
  dsimp only
  split
  · left; exact disconnect_keys _ _
  · split
    · split
      · exact Or.inl rfl
      · exact receiveMessage_keys _ _ _ _ _
    · exact receiveMessage_keys _ _ _ _ _

theorem receive (c : Config) (s : State) (packet : Received) :
    keys (SshSpec.receive c s packet) = keys s ∨
      (SshSpec.receive c s packet).receiveEpoch = s.receiveEpoch + 1 := by
  have h := receivePacket_keys c s packet
  simpa [SshSpec.receive, keys] using h

theorem same_epoch {c : Config} {s : State} {packet : Received}
    (same : (SshSpec.receive c s packet).receiveEpoch = s.receiveEpoch) :
    (SshSpec.receive c s packet).receiveMaterial = s.receiveMaterial := by
  rcases receive c s packet with unchanged | changed
  · exact congrArg Prod.snd unchanged
  · omega

#print axioms newkeys
#print axioms receive
#print axioms same_epoch

end SshSpec.ReceiveKeys
