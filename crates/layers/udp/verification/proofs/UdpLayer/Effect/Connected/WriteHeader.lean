import FictionetLayerUdp.Groups.connected_ConnectedUdp_write_header
import UdpLayer.Effect.Connected.HeaderFor

/-! # `ConnectedUdp::write_header`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams fictionet_proto_udp
open UdpLayerRfc (Forwards)

set_option autoImplicit false

namespace UdpEffect

/-- For a datagram the binding forwards, it is `datagram::write_header` from the binding's local UDP endpoint to the
remote one, with a computed checksum. The checksum covers the address that `options` arrive at. -/
theorem write_header_eq {binding : ConnectedUdp} {request : IpSend U32 Leading} {options header payload : Slice U8}
    {last : fictionet_core.addresses.Address} {addresses : datagram.Addresses} (forwards : Forwards binding request)
    (room : header.length = 8) (counted : options.length = request.options.len.val)
    (whole : options.length + payload.length = request.payload.val)
    (arrives : arrives_at binding.remote.address options = ok last)
    (pair : udp_addresses binding.local.address last = ok (some addresses)) :
    ConnectedUdp.write_header binding request options header payload =
      datagram.write_header addresses binding.local.port binding.remote.port .Computed header payload := by
  obtain ⟨answer, answers, run⟩ := header_for_effect binding request
  cases run with
  | refused not_forwarded => exact absurd forwards not_forwarded
  | admitted =>
    have eight : Slice.len header = HEADER := UScalar.eq_of_val_eq (by
      rw [Slice.len_val, room, UdpLayerSend.header_val])
    have few : Slice.len options = UScalar.cast .Usize request.options.len := UScalar.eq_of_val_eq (by
      rw [Slice.len_val, counted, U8.cast_Usize_val_eq])
    have all : core.num.Usize.saturating_add (Slice.len options) (Slice.len payload) =
        UScalar.cast .Usize request.payload := UScalar.eq_of_val_eq (by
      rw [Library.usize_sat_add_val, Slice.len_val, Slice.len_val, whole]
      scalar_tac)
    unfold ConnectedUdp.write_header Leading.octets
    simp [answers, eight, few, few ▸ all, arrives, pair, lift]

/-- In every other case it answers false and leaves the header as it was. -/
theorem write_header_kept {binding : ConnectedUdp} {request : IpSend U32 Leading} {options header payload : Slice U8}
    (other : ¬ (Forwards binding request ∧ header.length = 8 ∧ options.length = request.options.len.val ∧
      options.length + payload.length = request.payload.val)) :
    ConnectedUdp.write_header binding request options header payload = ok (false, header) := by
  obtain ⟨answer, answers, run⟩ := header_for_effect binding request
  unfold ConnectedUdp.write_header Leading.octets
  cases run with
  | refused => simp [answers]
  | admitted forwards =>
    simp only [answers, lift, bind_ok, ↓reduceIte]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    next eight few all =>
    have fits := forwards.fits
    refine absurd ⟨forwards, ?_, ?_, ?_⟩ other
    · have := UdpLayerSend.header_val
      grind [Slice.len_val]
    · scalar_tac
    · have all := congrArg UScalar.val (Decidable.not_not.1 fun other => all (bne_iff_ne.2 other))
      rw [Library.usize_sat_add_val, Slice.len_val, Slice.len_val, U32.cast_Usize_val_eq] at all
      scalar_tac

end UdpEffect
