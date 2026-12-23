import FictionetLayerUdp.Groups.Udp_set_sizes

/-! # `Udp::set_sizes`

The call stores the two sizes it is given. A queued datagram that no longer fits stays where it is;
its socket's turn drops it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type}

/-- `s'` has the two sizes, and all else is as in `s`. -/
structure UdpSized (s : Udp X M P R AD) (size4 size6 : Usize) (s' : Udp X M P R AD) : Prop where
  size4 : s'.size4_max = size4
  size6 : s'.size6_max = size6
  rows : s'.rows = s.rows
  turn : s'.turn = s.turn
  chosen : s'.chosen = s.chosen
  source4 : s'.source4 = s.source4
  source6 : s'.source6 = s.source6
  addresses : s'.addresses = s.addresses
  sendError : s'.send_error = s.send_error
  sendErrorAt : s'.send_error_at = s.send_error_at
  ephemeralKey : s'.ephemeral_key = s.ephemeral_key
  ephemeralBinds : s'.ephemeral_binds = s.ephemeral_binds
  deferredAt : s'.deferred_at = s.deferred_at
  bootstrap : s'.bootstrap = s.bootstrap
  tooBig : s'.too_big = s.too_big
  config : s'.config = s.config

/-- `set_sizes` returns, with the sizes given and nothing else changed. The only proof that opens it. -/
theorem udp_set_sizes (mem : memory.Memory X M P R AD) (s : Udp X M P R AD) (size4 size6 : Usize) :
    ∃ s', Udp.set_sizes mem s size4 size6 = ok s' ∧ UdpSized s size4 size6 s' :=
  ⟨_, rfl, by constructor <;> rfl⟩

#print axioms udp_set_sizes

end UdpLayerTop
