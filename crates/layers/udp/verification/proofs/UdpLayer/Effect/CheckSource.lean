import Library
import FictionetLayerUdp.Groups.Socket_check_source

/-! # What `Socket::check_source` leaves alone -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {M P A : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)} {lists : memory.AddressList A}
  {s s' : Socket M P} {source4 : U32} {source6 : U128} {addresses : A}

/-- The source check writes the socket's own checks and its send queue. -/
theorem socket_check_source_writes
    (run : Socket.check_source refM mutM refP mutP lists s source4 source6 addresses = ok s') :
    ∃ checked4 checked6 tx, Queue.check_sources refM mutM refP mutP lists s.tx source4 source6 addresses = ok tx ∧
      s' = { s with checked4, checked6, tx } := by
  unfold Socket.check_source at run
  obtain ⟨⟨told, checked4, checked6⟩, picked, run⟩ := Library.bind_ok_inv run
  obtain ⟨tx, checks, run⟩ := Library.bind_ok_inv run
  obtain rfl : told = s.address := by
    split at picked
    · next none_ =>
      obtain ⟨_, _, picked⟩ := Library.bind_ok_inv picked
      obtain ⟨_, _, picked⟩ := Library.bind_ok_inv picked
      exact (Prod.mk.inj (Library.ok_inj picked)).1.symm.trans none_.symm
    · obtain ⟨⟨_, _⟩, _, picked⟩ := Library.bind_ok_inv picked
      exact (Prod.mk.inj (Library.ok_inj picked)).1.symm
  exact ⟨checked4, checked6, tx, checks, (Library.ok_inj run).symm⟩

/-- The source check keeps the port and the address a socket is bound to. -/
theorem socket_check_source_keeps_name
    (run : Socket.check_source refM mutM refP mutP lists s source4 source6 addresses = ok s') :
    s'.port = s.port ∧ s'.address = s.address := by
  obtain ⟨_, _, _, _, rfl⟩ := socket_check_source_writes run
  exact ⟨rfl, rfl⟩

end UdpLayerSim
