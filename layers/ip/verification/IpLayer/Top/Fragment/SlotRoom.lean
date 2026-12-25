import IpLayer.Lemmas.LimitsValid

/-! The room of a reassembly slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerLimitsValid

/-- Where IPv6 runs, a slot holds the data of an IPv6 packet of 1,500 octets (RFC 8200 section 5). -/
theorem LimitsOk.slot_room6 {limits : memory.Limits} {mtu halfUsize dataPlusHdr : Usize} {layout : memory.Layout}
    (h : LimitsOk limits mtu halfUsize layout dataPlusHdr) (runs : 1280 ≤ mtu.val) : 1460 ≤ layout.data_max.val := by
  have six := h.data6Fits
  unfold IpLayerReassembles.data6Of at six
  split_ifs at six with small
  · omega
  · exact six

end IpLayerLimitsValid
