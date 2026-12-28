import FictionetLayerUdp

/-! # Whether a datagram can go now -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Whether the datagram `m` can go now: from its own source, or from the unspecified address while
the host acquires one. -/
inductive CanGo (s : Udp X M P R AD) (m : Meta) (can : Bool) : Prop
  | acquiring (source : unspecified_source mem m s.bootstrap = ok true)
      (sendable : Udp.sendable_unspecified mem s m = ok can) : CanGo s m can
  | sourced (source : unspecified_source mem m s.bootstrap = ok false)
      (sendable : Udp.sendable mem s m = ok can) : CanGo s m can

end UdpLayerSim
