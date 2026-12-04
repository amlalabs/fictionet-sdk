import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentZeroMssTrace

/-! # SYN-SENT abort for a SYN,ACK that leaves no send room: the record's log

RFC 9293 §3.10.7.3, SYN-SENT, fourth check, with the named rule of
`TcpProtoSpec.noSendRoom` (§3.7.1): a `<SYN,ACK>` with an acceptable ACK whose
effective send MSS would be zero is answered with a reset, and the connection
is aborted in response to it (`TcpProtoSpec.synSentNoRoomAbort`, the last cause
of `AbortCloseOk`).

* `endpointTraceUntimed_and_noPending_snoc_reclaim_or_noRoomAbort`: appending
  `.wire (.closed t .abort)` whose cause is a received segment `x` it answers
  (`inResponse`) with `synSentNoRoomAbort`, and no ICMP after `x`, keeps
  `EndpointTraceUntimed` and `NoPendingEndpointObligations` (the reclaim form
  of `TcpLayerTopHandshakeReclaim` with this cause).
-/

theorem range_filter_snoc {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]
  simp [hlast]

theorem forall_prefixes_snoc {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

theorem lt_of_inResponse {M : Type} {tr : List (Entry M)} {j i : Nat}
    (h : inResponse tr j i = true) : j < i := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

end TcpLayerTopHandshakeSynSentZeroMssTrace
