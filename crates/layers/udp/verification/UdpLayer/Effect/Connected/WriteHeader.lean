import FictionetLayerUdp.Groups.connected_ConnectedUdp_write_header
import UdpLayer.Effect.Connected.HeaderFor

/-! # `ConnectedUdp::write_header`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams fictionet_proto_udp
open UdpLayerRfc (Forwards)

set_option autoImplicit false

namespace UdpEffect

/-- For a datagram the binding forwards, it is `datagram::write_header` between
the binding's two UDP endpoints, with a computed checksum. -/
theorem write_header_eq {binding : ConnectedUdp} {request : IpSend U32 Unit}
    {header payload : Slice U8} {addresses : datagram.Addresses}
    (forwards : Forwards binding request)
    (room : header.length = 8) (whole : payload.length = request.payload.val)
    (pair : udp_addresses binding.local.address binding.remote.address = ok (some addresses)) :
    ConnectedUdp.write_header binding request header payload =
      datagram.write_header addresses binding.local.port binding.remote.port .Computed
        header payload := by
  obtain ⟨answer, answers, run⟩ := header_for_effect binding request
  cases run with
  | refused not_forwarded => exact absurd forwards not_forwarded
  | admitted =>
    have eight : Slice.len header = HEADER := by
      apply UScalar.eq_of_val_eq
      rw [Slice.len_val, room, UdpLayerSend.header_val]
    have all : Slice.len payload = UScalar.cast .Usize request.payload := by
      apply UScalar.eq_of_val_eq
      rw [Slice.len_val, whole]
      scalar_tac
    unfold ConnectedUdp.write_header
    simp [answers, eight, all, pair, lift]

/-- In every other case it answers false and leaves the header as it was. -/
theorem write_header_kept {binding : ConnectedUdp} {request : IpSend U32 Unit}
    {header payload : Slice U8}
    (other : ¬ (Forwards binding request ∧ header.length = 8 ∧
      payload.length = request.payload.val)) :
    ConnectedUdp.write_header binding request header payload = ok (false, header) := by
  obtain ⟨answer, answers, run⟩ := header_for_effect binding request
  unfold ConnectedUdp.write_header
  cases run with
  | refused => simp [answers]
  | admitted forwards =>
    simp only [answers, lift, bind_ok, ↓reduceIte]
    split
    · rfl
    split
    · rfl
    refine absurd ⟨forwards, ?_, ?_⟩ other
    · have := UdpLayerSend.header_val
      grind [Slice.len_val]
    · scalar_tac

end UdpEffect
