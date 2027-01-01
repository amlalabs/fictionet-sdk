import FictionetLayerUdp.Groups.write_behind
import UdpLayer.Effect.ArrivesAt
import UdpLayer.Effect.Header
import UdpLayer.Lemmas.Rfc.HeaderWritten

/-! # `write_behind`, the one place proofs read it

It writes a datagram behind its IP options, the checksum over the address that a source route among them ends at. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpEffect

theorem write_behind_spec {source : fictionet_core.addresses.Address} {m : Meta} {A : Udp.IpAddrs}
    (pair : SameIp source m.remote A) (port : U16) {options data out : Slice U8}
    (fits : options.length + (8 + data.length) ≤ 65535) (room : out.length = options.length + (8 + data.length)) :
    ∃ written, write_behind options source m port data out = ok written ∧
      octs written.val = octs options.val ++ Udp.layout ⟨port.val, m.port.val, octs data.val⟩
        (Udp.transmittedChecksum (Udp.computedChecksum (Udp.sourceRouted A (octs options.val))
          (Udp.layout ⟨port.val, m.port.val, octs data.val⟩ 0))) := by
  have eight := UdpLayerSend.header_val
  obtain ⟨last, arrives, routed⟩ := arrives_at_spec (options := options) (by omega) pair
  obtain ⟨addresses, named, is⟩ := udp_addresses_spec _ _ _ routed
  obtain ⟨⟨⟨front, rest⟩, join⟩, split, cut⟩ :=
    Library.ok_of_spec (core.slice.Slice.split_at_mut.spec out (Slice.len options) (by rw [Slice.len_val]; omega))
  simp only [WP.uncurry'_pair] at cut
  obtain ⟨front_length, rest_length, -, -, joined⟩ := cut
  rw [Slice.len_val] at front_length rest_length
  obtain ⟨front1, copied, rfl⟩ := Library.ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 front
    options front_length)
  obtain ⟨⟨⟨header, payload⟩, join1⟩, split1, cut1⟩ :=
    Library.ok_of_spec (core.slice.Slice.split_at_mut.spec rest HEADER (by omega))
  simp only [WP.uncurry'_pair] at cut1
  obtain ⟨header_length, payload_length, -, -, joined1⟩ := cut1
  obtain ⟨payload1, copied1, rfl⟩ := Library.ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
    payload data (by omega))
  obtain ⟨written, writes, size, layout⟩ := header_written is port m.port (header := header) (payload := payload1)
    (by omega) (by omega)
  have inner := joined1 written payload1 (by omega) (by omega)
  have outer := joined front1 (join1 (written, payload1)) (by simp) (by rw [inner.2, rest_length, Slice.len_val])
  refine ⟨join (front1, join1 (written, payload1)), ?_, ?_⟩
  · unfold write_behind
    simp only [split, copied, split1, copied1, arrives, named, writes, bind_ok, uncurry_apply_pair]
  · rw [outer.1, inner.1, List.map_append, layout]

/-- Every run of `write_behind` fills the octets it was given. -/
theorem write_behind_length {options data out written : Slice U8} {source : fictionet_core.addresses.Address} {m : Meta}
    {port : U16} (run : write_behind options source m port data out = ok written) : written.length = out.length := by
  unfold write_behind at run
  obtain ⟨⟨⟨_, _⟩, join⟩, split_, run⟩ := Library.bind_ok_inv run
  have whole (parts : Slice U8 × Slice U8) : (join parts).length = out.length := by
    unfold core.slice.Slice.split_at_mut at split_
    split at split_
    · next inside =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj split_
      simp only
      split
      · next sizes =>
        simp only [Slice.length, Slice.from_val, List.length_append] at sizes ⊢
        rw [sizes.1, sizes.2, ← List.length_append, List.splitAt_eq, List.take_append_drop]
      · rfl
    · simp at split_
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨⟨_, _⟩, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨addresses, _, run⟩ := Library.bind_ok_inv run
  cases addresses with
  | none => rw [← Library.ok_inj run]; exact whole _
  | some _ =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]; exact whole _

end UdpEffect
