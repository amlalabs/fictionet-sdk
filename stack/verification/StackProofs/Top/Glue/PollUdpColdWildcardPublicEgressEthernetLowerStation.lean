import LinkLayer.Top.StationKept

/-! # Link's own address across a header write

Native `wrap_resolved` to an IPv6 next hop first runs Neighbor Discovery's
`sending6`, then writes the interface's own address as the frame's source. No
step of `sending6` changes that address, the medium or the device MTU, so the
source is the address Link had before the send. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The medium, the device MTU and the interface's own address are the same. -/
def StationKept (s s' : ArrayLink) : Prop :=
  s'.medium = s.medium ∧ s'.device_mtu = s.device_mtu ∧ s'.address = s.address

namespace StationKept

theorem refl (s : ArrayLink) : StationKept s s := ⟨rfl, rfl, rfl⟩

theorem trans {s1 s2 s3 : ArrayLink} (h1 : StationKept s1 s2) (h2 : StationKept s2 s3) : StationKept s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

end StationKept

/-- Native `wrap_resolved` keeps the medium, the device MTU and the interface's
own address, for an IPv6 next hop included. -/
theorem link_wrap_resolved_keeps_station {link next : ArrayLink} {now : U64}
    {rq : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize} {out out' : Slice U8}
    (run : Link.wrap_resolved Mem link now rq mac out = ok (next, out')) : StationKept link next := by
  have later := StationLater.wrap_resolved run
  exact ⟨later.medium, congrArg (·.1) later.1, later.address⟩

#print axioms link_wrap_resolved_keeps_station

end StackGlue.Poll
