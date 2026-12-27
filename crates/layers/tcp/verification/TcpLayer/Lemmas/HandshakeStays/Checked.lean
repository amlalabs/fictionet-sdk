import RfcFormTcp.Theorems

/-! # What the checks of the synchronized states let through

`synced_of_actionOk`: from SYN-RECEIVED on, a segment that is processed or puts the connection back in LISTEN went
through the checks of RFC 9293 3.10.7.4 from the second on (`SyncedActionOk`). What stops before them is dropped or
answered with an ACK, or opens another connection in TIME-WAIT. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerHandshakeStays

theorem synced_of_actionOk {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (ok : ActionOk net cfg a p x) (now : phase a p = .synReceived ∨ phase a p = .synchronized)
    (past : x.d.action = .process ∨ x.d.action = .toListen) : SyncedActionOk cfg a p x x.d.action := by
  have stops : x.d.action ≠ .dropSilent ∧ x.d.action ≠ .replyAck ∧ x.d.action ≠ .reopen := by
    rcases past with past | past <;> rw [past] <;> decide
  unfold ActionOk twReopenOk ChallengeOk at ok
  rcases now with now | now <;>
    simp only [now, eq_ite_iff, stops.1, stops.2.1, stops.2.2, and_false, or_false, ite_self] at ok <;> grind

end TcpLayerHandshakeStays
