import FictionetLayerTcp.Groups.stream_Tcp_names_left
import Library

/-! # Whether a host has a name left for a new connection

It has, until it gave the last one. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow}

theorem names_left_spec (s : Tcp M Bf Rn Rw Ow) :
    ∃ said, stream.Tcp.names_left mem s = ok said ∧ (said = true ↔ s.generation ≠ core.num.U64.MAX) :=
  ⟨_, rfl, bne_iff_ne⟩

theorem names_left_of (left : s.generation ≠ core.num.U64.MAX) : stream.Tcp.names_left mem s = ok true := by
  obtain ⟨_, run, is⟩ := names_left_spec mem s
  rwa [is.mpr left] at run

#print axioms names_left_spec
#print axioms names_left_of

end TcpTop
