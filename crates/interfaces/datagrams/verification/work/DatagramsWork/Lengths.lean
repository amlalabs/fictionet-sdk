import FictionetInterfaceDatagramsCounted.DatagramSharedASliceU8_datagram
import FictionetInterfaceDatagramsCounted.DatagramSharedASliceU8_datagram_options
import CoreProofs.Lemmas.CountedBound

/-! # The datagram readers hand back parts of the packet

What a bound over a counted run needs of the slices the readers give: each
is no longer than the packet. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DatagramsWork

theorem within_len {p r : Slice U8} {s e : Usize}
    (h : fictionet_interface_datagrams.within p s e = ok r) : r.length ≤ p.length := by
  unfold fictionet_interface_datagrams.within at h
  dsimp only at h
  split at h
  · have := Counted.len_index_range_to h
    omega
  · have := Counted.len_index_range h
    omega

theorem datagram_len {d : fictionet_interface_datagrams.Datagram (Slice U8)} {r : Slice U8}
    (h : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok r) :
    r.length ≤ d.packet.length := by
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  exact within_len h

/-- The counted run of `datagram` hands back a part of the packet. -/
theorem datagram_run_len (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∀ r c, (fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.datagram d).run =
      ok (r, c) → r.length ≤ d.packet.length := by
  intro r c h
  have hd := fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.datagram.down d
  unfold Counted.Down at hd
  exact datagram_len (hd r c h)

theorem options_len {d : fictionet_interface_datagrams.Datagram (Slice U8)} {r : Slice U8}
    (h : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram_options d = ok r) :
    r.length ≤ d.packet.length := by
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram_options at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  exact within_len h

/-- The counted run of `datagram_options` hands back a part of the packet. -/
theorem options_run_len (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∀ r c, (fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.datagram_options d).run =
      ok (r, c) → r.length ≤ d.packet.length := by
  intro r c h
  have hd := fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.datagram_options.down d
  unfold Counted.Down at hd
  exact options_len (hd r c h)

end DatagramsWork
