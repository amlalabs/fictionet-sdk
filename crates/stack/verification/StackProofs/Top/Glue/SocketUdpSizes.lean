import Library
import UdpLayer.Top.SetSizes

/-! # New sizes in the socket layer

`set_sizes` writes UDP's two sizes and nothing else. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue

variable {UM U P Rows Addr : Type}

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

#print axioms udp_set_sizes_run

end StackGlue
