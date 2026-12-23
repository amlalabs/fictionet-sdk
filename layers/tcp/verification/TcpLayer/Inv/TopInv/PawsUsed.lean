import TcpLayer.Lemmas.Frame.ToListen

/-! # Events of a named record add no name -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Msg : Type}

/-- Events of a named record add no name. -/
theorem names_back_of_conns {L L' : List (HostEv Msg)} {nm : Nat} {xs : List (Tagged Msg)}
    (grown : L' = L ++ xs.map (HostEv.conn nm)) (old : nm ∈ names L) :
    ∀ n ∈ names L', n ∈ names L := by
  intro n named
  by_cases same : n = nm
  · rw [same]; exact old
  · rw [grown] at named
    exact TcpLayerTopFrameToListen.names_append_conns xs n named same

end TcpLayerTopInv
