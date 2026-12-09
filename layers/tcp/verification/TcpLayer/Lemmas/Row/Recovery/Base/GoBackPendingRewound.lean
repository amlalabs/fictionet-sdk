import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet

/-! # `GoBackPending` and a SYN,ACK owed again without a timeout

`GoBackPending` gives every position from SND.NXT to SND.MAX one of two origins: a
retransmission timeout after which the position was not sent again, or the first SYN,ACK
not yet sent. The passive SYN retry (`TcpEffect.passiveSynRetryRow`, `retry_passive_syn` in
`arrive.rs`) puts SND.NXT back at ISS on a repeated SYN, with the SYN,ACK already sent and no
timeout needed. `GoBackPending.not_of_rewound_sent_synAck`: for such a row, against a log
with no timer expiry, the clause does not hold. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- SND.NXT at ISS with our SYN unacknowledged, a SYN,ACK in the log and no timer expiry:
the ISS is pending and has neither origin `GoBackPending` allows. -/
theorem GoBackPending.not_of_rewound_sent_synAck {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} (four : HasFourTuple row.state)
    (next : row.send.next = row.send.iss) (una : row.send.una = row.send.iss)
    (sent : row.send.iss.val < row.send.max.val)
    (noTimeout : ∀ (k : Nat) (t : Nat), (entries inc.log)[k]? ≠ some (.timerExpired t))
    (prior : (ourSyns inc.proto).any (·.isSynAck) = true) : ¬ GoBackPending row inc := by
  intro pending
  rcases pending four row.send.iss.val (by rw [next]) (by rw [una]) sent with
    ⟨k, t, expired, -⟩ | ⟨-, unsent, -⟩
  · exact noTimeout k t expired
  · rw [prior] at unsent
    cases unsent

end TcpLayerTopRowRecovery

#print axioms TcpLayerTopRowRecovery.GoBackPending.not_of_rewound_sent_synAck
