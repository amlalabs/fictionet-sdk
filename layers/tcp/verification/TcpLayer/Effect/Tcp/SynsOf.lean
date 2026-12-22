import FictionetLayerTcp.Groups.source_syns
import FictionetLayerTcp.Groups.syns_of

/-! How TCP reads the destination and source classes supplied by IP. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The IP classes that permit TCP to inspect a SYN. TCP independently
checks the network addresses before admitting a SYN. -/
def datagramSyns (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Syns :=
  match d.delivery, d.source_class with
  | .Unicast, .Broadcast | .Unicast, .Anycast => .Ignored
  | .Unicast, _ => .Taken
  | _, _ => .Ignored

/-- Generated TCP admission reads the datagram's typed classes. -/
theorem syns_of_eq (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    syns_of d = ok (datagramSyns d) := by
  cases hd : d.delivery <;> cases hs : d.source_class <;>
    simp [fictionet_layer_tcp.syns_of, source_syns, datagramSyns, hd, hs]

end TcpEffect
