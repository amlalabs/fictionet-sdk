import TcpSegment
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

theorem errored_original_header_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ orig, fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok orig := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.original_header
  simp only [lift, bind_ok]
  obtain ⟨orig, horig, -⟩ := within_spec e.packet
    (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize)
    (UScalar.cast .Usize e.upper)
  exact ⟨orig, horig⟩

end TcpLayerTopHandshakeHostSpecs
