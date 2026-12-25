import StackProofs.Top.Glue.PollOwnedUdpNativeAdd
import StackProofs.Top.Glue.PollRoutedLoopbackReaddressReadback

/-! # Routed bare-IP loopback: two UDP sockets added on a polled socket set -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Two successful adds on a settled set with unused UDP storage: the native
scan of each, and the occupied table before, between and after them, with two
physical rows throughout. -/
theorem routed_settled_udp_adds_occupied {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (unused : RoutedUnusedUdp ss)
    (first : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss = ok (.Ok a, s₁))
    (second : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₁ = ok (.Ok b, s₂)) :
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) ss.udp 2#usize ∧
    UdpAddScan (vecUdpSocketsMemory .Off) 2#usize ss.udp 0#usize (.Ok a) s₁.udp ∧
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) s₁.udp 2#usize ∧
    UdpAddScan (vecUdpSocketsMemory .Off) 2#usize s₁.udp 0#usize (.Ok b) s₂.udp ∧
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) s₂.udp 2#usize := by
  obtain ⟨x, rows, _, _, emptyTx, _⟩ := unused.rows
  have table := owned_udp_unused_occupied ss.udp (owned_udp_layer_two_rows ss.udp.udp x x rows)
    unused.count unused.entries (by
      intro r member
      rw [rows] at member
      have same : r = x := by simpa using member
      rw [same, emptyTx])
  exact ⟨table, socketSet_two_udp_adds_occupied (vecUdpStorageLaws .Off).rows (vecUdpEntriesLawful .Off)
    table first second⟩

end StackGlue.Poll
