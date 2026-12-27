import FictionetLayerUdp

/-! # The memory read with its bootstrap configuration

`with_boot`: a memory whose `BOOTSTRAP` is `ok b` is the memory with
`BOOTSTRAP := ok b`, so a lemma stated for the configuration `b` applies to
it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerMemory

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem with_boot {b : Bootstrap} (h : mem.BOOTSTRAP = ok b) :
    { mem with BOOTSTRAP := ok b } = mem := by
  cases mem; cases h; rfl

end UdpLayerMemory
