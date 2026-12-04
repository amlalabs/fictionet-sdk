import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Dispatch.AcceptSynZero

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveReopen

/-- The native reset in reply to an eligible SYN acknowledges its complete
sequence-space length. -/
theorem reopen_reset_ack {B E : Type} {row : conn.Conn B E}
    {seg : arrive.Seg} {segment : TcpProtoSpec.Segment}
    (admitted : canReopenTw row seg = true)
    (sequence : segment.header.seq = UInt32.ofNat seg.seq.val)
    (flags : segment.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val)
    (text : seg.text.val = segment.data.length)
    (bounded : seg.text.val < 4294967296) :
    ∃ ack : U32, arrive.reset_for seg = ok (.ResetAck ack) ∧
      UInt32.ofNat ack.val = segment.header.seq + UInt32.ofNat segment.segLen := by
  obtain ⟨_, incomingAck, incomingRst, _, _, _⟩ := canReopenTw_flags_facts admitted flags
  obtain ⟨reply, raw, _, _, resetAck⟩ := TcpLayerDispatch.reset_for_spec seg segment sequence flags text bounded
  obtain ⟨ack, eq, sentAck⟩ := resetAck incomingRst incomingAck
  exact ⟨ack, eq ▸ raw, sentAck⟩

end TcpLayerTopCloseArriveReopen
