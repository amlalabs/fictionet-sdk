import SshSatisfiable.SessionWire
import SshSatisfiable.ChannelFacts

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem advertisement_case (j : Nat) (m : Msg) (mp : UInt32)
    (sent : events[j]? = some (.send m)) (advertised : advertisedMax m = some mp) :
    j = 13 ∧ mp = 32755 := by
  simp only [event_lookup] at sent
  simp [events, reply_value, indexed, indexedFrom] at sent
  rcases sent with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp_all [advertisedMax]

theorem receive_epoch_count (j : Nat) (lower : 13 ≤ j) (upper : j ≤ 21) :
    (recvPositions (events.take j) isNewkeysMsg).length = 1 := by
  have positions : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem channel_advertisement :
    MaxPacketAdvertTraceOk prims (connection.kexOutputs prims) ownLimits connection := by
  constructor
  · intro j m mp sent advertised
    change events[j]? = some (.send m) at sent
    obtain ⟨rfl, rfl⟩ := advertisement_case j m mp sent advertised
    have existsEpoch : ∃ s, epochAt prims .c2s [kexOutput] 1 = some s := epoch_exists .c2s 1 (by decide)
    obtain ⟨s, epoch⟩ := existsEpoch
    refine ⟨s, ?_, max_channel_packet s (epoch_compression_none .c2s 1 s epoch)⟩
    change epochAt prims .c2s (connection.kexOutputs prims)
      (recvPositions (events.take 13) isNewkeysMsg).length = some s
    rw [kex_outputs, receive_epoch_count 13 (by decide) (by decide)]
    exact epoch
  · intro ci channel j s lower upper _ epoch
    change ChannelAt events ci at channel
    have eq := (channel_shape ci).mp channel
    subst ci
    change 13 ≤ j at lower
    change j ≤ lifeEnd events sessionInfo at upper
    rw [channel_life] at upper
    change epochAt prims .c2s (connection.kexOutputs prims)
      (recvPositions (events.take j) isNewkeysMsg).length = some s at epoch
    rw [kex_outputs, receive_epoch_count j lower upper] at epoch
    exact max_channel_packet s (epoch_compression_none .c2s 1 s epoch)

#print axioms channel_advertisement

end SshSpec.Satisfiable.Session
