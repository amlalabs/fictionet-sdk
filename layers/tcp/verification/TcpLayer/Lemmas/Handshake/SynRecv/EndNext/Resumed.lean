import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.SynRecv.Resumed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Effect.Conn.TimersNone

/-! # Two list and phase facts the handshake proofs share

The native stack no longer returns a SYN-RECEIVED row to the TIME-WAIT row it
was reopened from: a TIME-WAIT row hands a new SYN to a listener and closes
(`Tcp.time_wait_handoff`, `conn.Conn.end_time_wait`), and the row keeps no
saved incarnation. The saved-row reading that lived here went with it. What
remains is used by live proofs:

* `if_getLast_iff`: an optional value read from the last element of a list;
* `peerSyn_isSome_of_synchronized`: a synchronized log has the peer's SYN.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextResumed

theorem if_getLast_iff {α β : Type} (b : Bool) (v : β) (L : List α) (f : α → β)
    (h : (if b then some v else none) = L.getLast?.map f) :
    (b = true ↔ L.isEmpty = false) ∧ (∀ r, L.getLast? = some r → v = f r) := by
  cases b <;> cases hL : L.getLast? <;> simp_all [List.getLast?_eq_none_iff]
  · intro hnil; rw [hnil] at hL; simp at hL

/-- A log in `Phase.synchronized` has the peer's SYN. -/
theorem peerSyn_isSome_of_synchronized (a : Agreed) (p : List Event)
    (h : phase a p = .synchronized) : (peerSyn p).isSome = true := by
  unfold phase at h
  cases hps : (peerSyn p).isSome with
  | true => rfl
  | false => simp [hps, established] at h; split at h <;> cases h

end TcpLayerTopHandshakeSynRecvEndNextResumed
