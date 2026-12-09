import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen

/-! # `SND` across an arrival that is not processed

`sndState_snoc_rx_nonProcess`: a received segment whose action is not `.process` leaves the
send state read from the log unchanged. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvToListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvSndState

/-- A non-processed arrival leaves `SND` as it was. -/
theorem sndState_snoc_rx_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [Uniq.withPrefix_snoc, List.foldl_append]
  have hb : (x.d.action == .process) = false := by
    cases h : x.d.action <;> simp_all
  simp [sndStep, hb]

end TcpLayerTopHandshakeSynRecvSndState
