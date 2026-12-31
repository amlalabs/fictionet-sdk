import NetProofs.Acceptance.NewMemory

/-! # Memory the program lends

`Limits::memory_bytes` says how many octets a network needs, and `Builder::build_in` makes one in the
octets the program lends. Here is what the number is, and what a heap on lent octets promises. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetAccept

universe u

/-! ## How many octets a network needs -/

/-- `octets` are enough for `places` values of `T` in blocks of the allocator `A`, wherever they lie. How many that
are is the machine's to say: nothing in Lean knows the size of a type (`BlockModels/OctetsFor.lean`). -/
def EnoughFor (T A : Type) (places octets : Usize) : Prop :=
  fictionet_block.block.Filling.octets_for T A places = ok (some octets)

/-- `total` is what blocks on lent octets need together: of each, how many there are, the type of its values and their
number. -/
def EnoughForAll : List (Usize × Type × Usize) → Nat → Prop
  | [], total => total = 0
  | (count, T, places) :: rest, total =>
    ∃ one more, EnoughFor T fictionet_block.region.Borrowed places one ∧ EnoughForAll rest more ∧ total = count.val * one.val + more

/-- The blocks of the TCP sockets of one group, when `places` is the memory of each. -/
def tcpBlocks (group : Usize × TcpSizes) (places : sockets.layout.TcpPlaces) : List (Usize × Type × Usize) :=
  [(group.1, U8, places.receive),
    (group.1, U8, places.send),
    (group.1, fictionet_layer_tcp.assemble.Run, places.early),
    (group.1, fictionet_layer_tcp.assemble.Run, places.scoreboard),
    (group.1, fictionet_layer_tcp.assemble.Run, places.flights)]

/-- The blocks of the UDP sockets of one group. -/
def udpBlocks (group : Usize × UdpSizes) : List (Usize × Type × Usize) :=
  [(group.1, fictionet_layer_udp.Meta, group.2.datagrams),
    (group.1, fictionet_layer_udp.Meta, group.2.datagrams),
    (group.1, U8, group.2.bytes),
    (group.1, U8, group.2.bytes)]

/-- `octets` is what the blocks of a network on `limits` need together, with nothing added: the memory `NewLinkMemory`,
`NewIpMemory` and `NewMemory` speak of, block by block. -/
def Needs (limits : NetLimits) (octets : Nat) : Prop :=
  ∃ (places : List sockets.layout.TcpPlaces) (tcp udp neighbours notices reassembly messages messageBytes : Usize),
    List.Forall₂ (fun group row => PlacesFor group.2 row) limits.tcp.val places ∧
    tcp.val = (eachOf limits.tcp).length ∧ udp.val = (eachOf limits.udp).length ∧
    neighbours.val = neighboursFor limits ∧ notices.val = noticesFor limits ∧
    reassembly.val = reassemblyFor limits ∧ messages.val = messagesFor limits ∧
    messageBytes.val = messageBytesFor limits ∧
    EnoughForAll ([
      (1#usize, fictionet_layer_link.Neighbour, neighbours),
      (1#usize, fictionet_layer_link.nd.Neighbour6, neighbours),
      (1#usize, fictionet_layer_link.OwedUp, notices),
      (1#usize, Std.Array fictionet_layer_link.nd.Own 4#usize, 1#usize),
      (1#usize, Std.Array fictionet_layer_link.nd.Dest6 8#usize, 1#usize),
      (1#usize, Std.Array fictionet_layer_link.Owed 8#usize, 1#usize),
      (1#usize, U8, reassembly),
      (1#usize, fictionet_layer_ip.icmp.Message, messages),
      (1#usize, U8, messageBytes),
      (1#usize, Std.Array fictionet_layer_ip.reasm.Slot 4#usize, 1#usize),
      (1#usize, Std.Array fictionet_layer_ip.routes.Route4 8#usize, 1#usize),
      (1#usize, Std.Array fictionet_layer_ip.routes.Route6 8#usize, 1#usize),
      (1#usize, Std.Array fictionet_layer_ip.PathMtu4 61#usize, 1#usize),
      (1#usize, Std.Array fictionet_layer_ip.Pmtu6 61#usize, 1#usize),
      (1#usize, HeapTcpRow, tcp),
      (1#usize, fictionet_layer_tcp.Owed, limits.resets),
      (1#usize, sockets.TcpEntry, tcp),
      (1#usize, HeapUdpRow, udp),
      (1#usize, sockets.UdpEntry, udp)] ++
      (limits.tcp.val.zip places).flatMap (fun (group, row) => tcpBlocks group row) ++
      limits.udp.val.flatMap udpBlocks) octets

/-- What `Limits::try_memory_bytes` answers: the octets needed, or what is wrong with the limits. When a size is refused
and there are too many sockets as well, it is either. -/
def Sizes (limits : NetLimits) : core.result.Result Usize sockets.layout.LayoutError → Prop
  | .Ok octets => Taken limits ∧ Fits limits ∧ Needs limits octets.val
  | .Err .InvalidConfig => ¬ Taken limits
  | .Err .Overflow => Fits limits → Taken limits ∧ ∀ octets, Needs limits octets → Usize.max < octets

/-! ## The heap on lent octets -/

/-- `left` tells how many octets `heap` has left. While they are enough for a request, `heap` grants it, and has then
used no more than that. Nothing is promised of a request they are not enough for: it may be granted, by the luck of
how the memory lies. Nor that memory given back is there again.

**Trusted, not proved:** that the heap `Builder::build_in` makes of the program's octets, a `Region`, keeps this
promise, and that of `Heap.lean`. -/
structure Lends {A : Type} {H : Type u} (heap : fictionet_net.iface.heap.Heap H A) (left : H → Nat) : Prop where
  places : ∀ {T : Type} (clone : core.clone.Clone T), (∀ x, clone.clone x = ok x) →
    ∀ (h : H) (n octets : Usize) (value : T), EnoughFor T A n octets → octets.val ≤ left h →
      ∃ block h', heap.places clone h n value = ok (some block, h') ∧ left h ≤ left h' + octets.val
  room : ∀ {T : Type} (h : H) (n octets : Usize), EnoughFor T A n octets → octets.val ≤ left h →
    ∃ room h', heap.room (T := T) h n = ok (some room, h') ∧ left h ≤ left h' + octets.val

end NetAccept
