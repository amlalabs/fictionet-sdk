import FictionetLayerUdp.Groups.Udp_sendable
import UdpLayer.Effect.Resolved
import UdpLayer.Effect.SourceOk
import UdpLayer.Top.Address

/-! # A datagram goes from the source it names

Whatever addresses the interface has, a source that is not `0.0.0.0` or `::` is the one the datagram
is sent from. While that source is UDP's own IPv4 source, a datagram that fits may go, whether the
source was checked or not. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

theorem named_source_kept {source : fictionet_core.addresses.Address} (named : (toAddress source).zero = false)
    (source4 : U32) (source6 : U128) : resolved source source4 source6 = ok source := by
  cases source with
  | V4 u => exact UdpEffect.resolved_specified4 _ _ (by simpa [toAddress_v4_zero] using named)
  | V6 u => exact UdpEffect.resolved_specified6 _ _ (by simpa [toAddress_v6_zero] using named)

theorem own_source_sendable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {s : Udp X M P R AD} {m : Meta}
    {source remote : Std.Array U8 4#usize} (from_ : m.local = .V4 source) (to_ : m.remote = .V4 remote)
    (own : core.num.U32.from_be_bytes source = s.source4) (named : s.source4 ≠ 0#u32)
    (ordinary : group4 s.source4 = ok false)
    (fits : fits_family m.remote m.len s.size4_max s.size6_max = ok true) : Udp.sendable mem s m = ok true := by
  obtain ⟨b, run, good⟩ := UdpEffect.source_ok_v4 source remote s.source4 s.source6
  obtain rfl : b = true := good.mpr ⟨named, ordinary, .inr own⟩
  unfold Udp.sendable
  rw [fits, from_, to_, run]
  rcases m.entry with ⟨_, _ | _, _, _, _⟩ | _ <;> simp

end UdpLayerTop
