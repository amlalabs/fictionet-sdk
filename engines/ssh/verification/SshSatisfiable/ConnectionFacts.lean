import SshSatisfiable.WriterFacts
import SshSatisfiable.ReceiveFacts
import SshSatisfiable.AdvertisementFacts
import SshSatisfiable.ChannelFacts
import SshSatisfiable.ServiceFacts

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem peer_identification (rest : Bytes) :
    recvClientIdent identMode (identLine clientIdent ++ rest) = .ok (clientIdent, rest) := by
  rfl

theorem session_connection : ConnOk environment connection (impl.write closed.output)
    (identLine clientIdent ++ receiveWire) := by
  unfold ConnOk
  refine ⟨identLine config.identification, sendWire, receiveWire, writer_bytes, ?_, ?_,
    ?_, ?_, receive_matches, algorithm_capabilities, may_send_trace, auth_key_blobs,
    send_windows.1, send_windows.2, disconnect_rule, receive_handling,
    unimplemented_order, kex_order, ?_, randomness, newkeys_ready, host_offers,
    ?_, ?_, ?_, service_use, ?_, ?_, global_replies, channel_replies, open_replies,
    channel_sends, channel_numbers, channel_advertisement, channel_outcomes,
    program_outcomes, terminal_trace, global_outcomes, forwarding_sends, x11_sends⟩
  · exact ⟨[], Or.inl ⟨config_ident_valid, by simp, by simp [connection]⟩⟩
  · change PeerIdentOk .server identMode (identLine clientIdent ++ receiveWire) clientIdent receiveWire
    simp [PeerIdentOk, peer_identification]
  · exact fun empty => False.elim (receive_wire_nonempty empty)
  · exact ⟨by decide, by decide⟩
  · intro k
    exact ⟨own_guess k, peer_guess k, negotiation_failure k, dh_exchange k⟩
  · change SendDirectionOk prims .s2c (connection.kexOutputs prims) ownLimits sendPayloads sendWire
    rw [kex_outputs]
    exact send_direction
  · change RecvDirectionSound prims .c2s (connection.kexOutputs prims) ownLimits
      receiveWire connection.recvPayloads connection.discardedPackets
    rw [kex_outputs, discarded_none]
    exact receive_sound
  · exact Or.inl (Or.inl ⟨21, (closing_position 21).mpr rfl⟩)
  · intro _
    exact ⟨server_auth _, server_gate, banner_rule, service_trace⟩
  · intro impossible
    cases impossible

#print axioms peer_identification
#print axioms session_connection

end SshSpec.Satisfiable.Session
