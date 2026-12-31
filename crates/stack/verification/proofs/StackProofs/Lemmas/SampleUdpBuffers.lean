import FictionetStack.Groups.sockets_layout_UdpBuffers
import UdpLayer.Top.RefitRow

/-! # The buffers of the UDP sockets in the example runs

Two datagrams each way, and the least octets a UDP socket takes. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll

abbrev sampleUdpBuffers : fictionet_stack.sockets.layout.UdpBuffers := { datagrams := 2#usize, bytes := 1452#usize }

theorem sampleUdpBuffers_fit : fictionet_layer_udp.memory.QueueSizes.fit ⟨2#usize, 1452#usize⟩ = ok true := by
  obtain ⟨yes, asked, whether⟩ := UdpLayerTop.sizes_fit_iff ⟨2#usize, 1452#usize⟩
  exact asked.trans (congrArg ok (whether.mpr ⟨by decide, by simp [UdpLayerSim.SizeFits], by scalar_tac, by scalar_tac⟩))

end StackGlue.Poll
