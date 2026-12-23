import TcpProtoSpec.Satisfiable

/-! # The ACK field one past a closed window

RFC 9293 3.10.7.4: with RCV.WND 0 "special allowance should be made to accept valid ACKs". A peer whose
window probe of one octet was refused has SND.NXT = RCV.NXT + 1 and sends its ACKs there, so the form reads
the ACK field at RCV.NXT and at RCV.NXT + 1 (`zeroWindowAllowed`, amlalabs/fictionet-sdk-build#1181, rule 1).
The rule stays, with its entry in `rfc/tcp/DEVIATIONS.md`. Here: no further on, not with a window open, not
for a segment without ACK, and not for a SYN. Nothing new is to be proved. -/

open TcpProtoSpec TcpProtoSpec.Satisfiable

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- An empty segment with the sequence number 5001 at a TCP with this RCV.NXT and RCV.WND. -/
private def empty (rcvNxt : UInt32) (rcvWnd flags : Nat) : Rx :=
  let x := rx 21 (wire rp lp 5001 1006 flags 65535 [] []) [] rcvNxt
  { x with d := { x.d with rcvWnd } }

theorem ack_at_and_one_past_read :
    zeroWindowAllowed (empty 5001 0 16) = true ∧ zeroWindowAllowed (empty 5000 0 16) = true := by
  decide +kernel

/-- Two past RCV.NXT, or one before; with a window open; without ACK; with SYN. -/
theorem others_not_read :
    zeroWindowAllowed (empty 4999 0 16) = false ∧ zeroWindowAllowed (empty 5002 0 16) = false ∧
    zeroWindowAllowed (empty 5000 1 16) = false ∧ zeroWindowAllowed (empty 5000 0 8) = false ∧
    zeroWindowAllowed (empty 5000 0 18) = false := by
  decide +kernel

end TcpLayerAcceptance
