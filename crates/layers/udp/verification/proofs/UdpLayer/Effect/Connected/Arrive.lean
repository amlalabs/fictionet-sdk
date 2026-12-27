import FictionetLayerUdp.Groups.connected_ConnectedUdp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASli_c47659dea50ef20c
import Library

/-! # `ConnectedUdp`'s `arrive`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_core.layer fictionet_interface_datagrams
open connected.ConnectedUdp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8PairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleIpSendU32TupleSendRefusalTuple
  (arrive)

set_option autoImplicit false

namespace UdpEffect

/-- An error that is not UDP's is not for the binding. -/
theorem arrive_error_other {binding : connected.ConnectedUdp} {now : U64} {protocol : U8}
    {error : Errored (Slice U8)} (other : protocol ≠ 17#u8) :
    arrive binding now (.Upward (.Error protocol error)) = ok (.Done, binding) := by
  unfold arrive
  dsimp only
  split
  · exact absurd rfl other
  · rfl

/-- UDP's own goes up when `path_error` hands it up. -/
theorem arrive_error_udp {binding after : connected.ConnectedUdp} {now : U64}
    {error : Errored (Slice U8)} {up : Option (Errored (Slice U8))}
    (ran : connected.ConnectedUdp.path_error binding error = ok (up, after)) :
    arrive binding now (.Upward (.Error 17#u8 error)) = ok (match up with
      | none => .Done
      | some up => .Up (.Upward (.Error after.protocol up)), after) := by
  unfold arrive
  simp only [ran, bind_ok, uncurry_apply_pair]
  cases up <;> rfl

/-- A datagram goes up when `receive` hands it up. The binding stays as it is. -/
theorem arrive_datagram_udp {binding : connected.ConnectedUdp} {now : U64}
    {incoming : Datagram (Slice U8)} {up : Option (Datagram (Slice U8) × Slice U8)}
    (ran : connected.ConnectedUdp.receive binding incoming = ok up) :
    arrive binding now (.Upward (.Transport 17#u8 incoming)) = ok (match up with
      | none => .Done
      | some (up, _) => .Up (.Upward (.Transport binding.protocol up)), binding) := by
  unfold arrive
  simp only [ran, bind_ok]
  cases up <;> rfl

end UdpEffect
