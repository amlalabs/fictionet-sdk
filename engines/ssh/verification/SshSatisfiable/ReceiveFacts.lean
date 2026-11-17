import SshSatisfiable.Protocol

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem receive_matches : RecvMatches connection := by
  constructor
  · intro k i s m atK
    change [(1, 0, Msg.kexinit clientKex), (2, 1, Msg.kexdhInit clientE), (5, 2, Msg.newkeys),
      (6, 3, Msg.serviceRequest serviceUserauth), (8, 4, login), (10, 5, Msg.globalRequest true global),
      (12, 6, Msg.channelOpen 7 65536 32768 .session), (14, 7, Msg.channelRequest 0 true .shell),
      (16, 8, Msg.channelData 0 data), (17, 9, Msg.channelEof 0), (20, 10, Msg.channelClose 0)][k]? =
      some (i, s, m) at atK
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals try { simp at atK }
    all_goals cases atK
    all_goals refine ⟨rfl, _, rfl, ?_⟩
    all_goals decide +kernel
  · exact Or.inl rfl

theorem no_wrong_guess (i : Nat) : wrongGuessAt .server events i = false := by rfl

theorem successful_request : successRequestPos events = some 8 := by rfl

theorem received_group : recvGroupAt .server events 2 = some Ssh.group14 := by rfl

theorem valid_init : dhValueOk Ssh.group14 clientE = true := by decide +kernel

theorem receive_handling : HandlingOk prims connection := by
  intro i s m h received
  change events[i]? = some (.recv s m h) at received
  simp only [event_lookup] at received
  simp [events, indexed, indexedFrom, login] at received
  rcases received with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals simp [MustNotProcess, DhValueBad, connection, no_wrong_guess, isUnrec,
    beforeSuccessAt, successful_request, received_group, valid_init]
  all_goals simp [Ssh.msgNum, Ssh.encodeMsg]

#print axioms receive_matches
#print axioms receive_handling

end SshSpec.Satisfiable.Session
