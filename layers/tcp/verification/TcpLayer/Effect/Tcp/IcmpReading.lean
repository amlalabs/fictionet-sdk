import RfcFormTcpReading
import DatagramsInterface.Effect.ErroredMessage
import DatagramsInterface.Effect.ErroredQuoted
import DatagramsInterface.Effect.ErroredCoherence
import FictionetLayerTcp.Groups.transport_network
import DatagramsInterface.Lemmas.Read

/-! # The typed ICMP input read by TCP's RFC model -/

open Aeneas Aeneas.Std Result fictionet_interface_datagrams
open TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpEffect

/-- The model and the generated carrier accessors read the same ICMP
message and the exact same quoted transport slice. -/
theorem icmp_reading (e : Errored (Slice U8)) (quote : Slice U8)
    (quoted : ErroredSharedASliceU8.quoted e = ok quote) :
    ErroredSharedASliceU8.message e = ok (tcpErroredOf e).message ∧
      (tcpErroredOf e).quoted = tcpOcts quote.val := by
  have slice := DatagramsEffect.errored_quoted_eq e
  rw [slice, Result.ok.injEq] at quoted
  subst quote
  cases family : e.control_endpoints <;>
    simp only [tcpErroredOf, family, DatagramsEffect.errored_message_eq,
      DatagramsEffect.erroredMessageOf, DatagramsInterface.withinSlice_val,
      U32.cast_Usize_val_eq, true_and] <;> split <;> rfl

/-- For a validated quoted header, TCP obtains the same endpoint octets
from the typed network used by the generated report. -/
theorem quoted_network_matches_header (header : Slice U8) (v4 : Bool)
    (endpoints : DatagramEndpoints)
    (checked : DatagramsEffect.CoherentQuote v4 header endpoints) :
    ∃ network, fictionet_layer_tcp.transport_network endpoints = ok network ∧
      match network with
      | .V4 source destination =>
        v4 = true ∧ 20 ≤ header.length ∧
          (core.num.U32.to_be_bytes source).val = (header.val.drop 12).take 4 ∧
          (core.num.U32.to_be_bytes destination).val = (header.val.drop 16).take 4
      | .V6 source destination =>
        v4 = false ∧ 40 ≤ header.length ∧
          (core.num.U128.to_be_bytes source).val = (header.val.drop 8).take 16 ∧
          (core.num.U128.to_be_bytes destination).val = (header.val.drop 24).take 16 := by
  cases checked with
  | v4 family length source destination =>
    exact ⟨_, rfl, family, length, source, destination⟩
  | v6 family length source destination =>
    exact ⟨_, rfl, family, length, source, destination⟩

end TcpEffect

