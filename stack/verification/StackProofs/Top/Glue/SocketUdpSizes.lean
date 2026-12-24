import Library
import FictionetStack.Groups.sockets_udp_UdpSockets_set_sizes
import StackProofs.Top.Glue.PollUdpSendLimits
import UdpLayer.Top.SetSizes

/-! # New sizes in the socket layer

`set_sizes` writes UDP's two sizes and the longest payload each leaves. It pulls nothing: no socket
is told an error, and what UDP owes stays owed. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {UM UE U P Rows Addr : Type}
local notation "UdpSet" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- UDP's state after `set_sizes`, for the proofs that follow whole states. -/
theorem udp_set_sizes_run (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (s : fictionet_layer_udp.Udp UM U P Rows Addr) (size4 size6 : Usize) :
    fictionet_layer_udp.Udp.set_sizes mem s size4 size6 = ok { s with size4_max := size4, size6_max := size6 } := by
  obtain ⟨s', run, sized⟩ := UdpLayerTop.udp_set_sizes mem s size4 size6
  rw [run]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := sized
  cases s'
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8
  cases h9; cases h10; cases h11; cases h12; cases h13; cases h14; cases h15; cases h16
  rfl

/-- `next` is `s` with IP's sizes, and with the longest payloads they leave. -/
structure UdpSetSized (s : UdpSet) (size4 size6 : Usize) (next : UdpSet) : Prop where
  eq : next = { s with
    udp := { s.udp with size4_max := size4, size6_max := size6 }
    payload4_max := next.payload4_max, payload6_max := next.payload6_max }
  payload4 : sockets.udp.payload_max size4 fictionet_layer_udp.LENGTH4_MAX = ok next.payload4_max
  payload6 : sockets.udp.payload_max size6 fictionet_layer_udp.LENGTH6_MAX = ok next.payload6_max

theorem UdpSetSized.udp_eq {s next : UdpSet} {size4 size6 : Usize} (sized : UdpSetSized s size4 size6 next) :
    next.udp = { s.udp with size4_max := size4, size6_max := size6 } := by rw [sized.eq]

/-- `set_sizes` answers. The only proof that unfolds it. -/
theorem set_sizes_returns (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : UdpSet) (size4 size6 : Usize) :
    ∃ next, sockets.udp.UdpSockets.set_sizes udp s size4 size6 = ok next ∧ UdpSetSized s size4 size6 next := by
  obtain ⟨max4, four⟩ := Poll.payload_max_returns size4 fictionet_layer_udp.LENGTH4_MAX
  obtain ⟨max6, six⟩ := Poll.payload_max_returns size6 fictionet_layer_udp.LENGTH6_MAX
  refine ⟨{ s with udp := { s.udp with size4_max := size4, size6_max := size6 }, payload4_max := max4, payload6_max := max6 },
    ?_, rfl, four, six⟩
  unfold sockets.udp.UdpSockets.set_sizes
  simp only [udp_set_sizes_run, Std.bind_ok, four, six]

theorem set_sizes_inv {udp : sockets.UdpMemory UM UE U P Rows Addr} {s next : UdpSet} {size4 size6 : Usize}
    (run : sockets.udp.UdpSockets.set_sizes udp s size4 size6 = ok next) : UdpSetSized s size4 size6 next := by
  obtain ⟨_, ran, sized⟩ := set_sizes_returns udp s size4 size6
  cases Library.ok_inj (ran.symm.trans run)
  exact sized

#print axioms set_sizes_returns
#print axioms set_sizes_inv

end StackGlue
