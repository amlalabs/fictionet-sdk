import FictionetLayerLink
import LinkLayer.Lemmas.StationSend

/-! # The type fields of IP frames

The values of the link's type field constants, and the two octets of the
IPv4 type field as an Ethernet header carries them (RFC 894: 0800; RFC
2464 section 3: 86DD). -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkDriven

theorem ipv4_val : IPV4.val = 2048 := by
  unfold IPV4
  rfl

theorem ipv6_val : IPV6.val = 34525 := by
  unfold IPV6
  rfl

/-- The type field of an IPv4 frame, 0800, as two octets. -/
theorem ipv4_type_octets : (core.num.U16.to_be_bytes IPV4).val = [8#u8, 0#u8] := by
  rw [LinkStationSend.to_be16, ipv4_val]
  show [Wire.byte (2048 / 256 ^ 1), Wire.byte (2048 / 256 ^ 0)] = [8#u8, 0#u8]
  congr 1

end LinkDriven
