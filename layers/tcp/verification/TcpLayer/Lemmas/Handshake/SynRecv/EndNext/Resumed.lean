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
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Effect.Conn.TimersNone

/-! # A phase fact the handshake proofs share

`peerSyn_isSome_of_synchronized`: a synchronized log has the peer's SYN.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextResumed

/-- A log in `Phase.synchronized` has the peer's SYN. -/
theorem peerSyn_isSome_of_synchronized (a : Agreed) (p : List Event)
    (h : phase a p = .synchronized) : (peerSyn p).isSome = true := by
  unfold phase at h
  cases hps : (peerSyn p).isSome with
  | true => rfl
  | false => simp [hps, established] at h; split at h <;> cases h

end TcpLayerTopHandshakeSynRecvEndNextResumed
