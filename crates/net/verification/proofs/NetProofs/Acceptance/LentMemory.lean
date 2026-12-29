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

/-- `octets` is what the blocks of a network on `cfg` need together, with nothing added: the memory `NewMemory` speaks
of, block by block. The link's three tables (IPv4 neighbours, IPv6 neighbours and the messages it owes) are not
counted: they are arrays inside the `Net` itself, like the memory for IP packets, and stand where the program keeps
that. No heap is asked for them. -/
def Needs (cfg : sockets.layout.SocketConfig) (octets : Nat) : Prop :=
  ∃ flights : Usize, flights.val = 2 * (cfg.tcp.send_bytes.val / 17 + 2) ∧
    let row := cfg.tcp.connections
    let socket := cfg.udp.sockets
    EnoughForAll [
      (1#usize, HeapTcpRow, cfg.tcp.connections),
      (row, U8, cfg.tcp.receive_bytes),
      (row, U8, cfg.tcp.send_bytes),
      (row, fictionet_layer_tcp.assemble.Run, cfg.tcp.early_runs),
      (row, fictionet_layer_tcp.assemble.Run, cfg.tcp.runs),
      (row, fictionet_layer_tcp.assemble.Run, flights),
      (1#usize, fictionet_layer_tcp.Owed, cfg.tcp.resets),
      (1#usize, sockets.TcpEntry, cfg.tcp.connections),
      (1#usize, HeapUdpRow, cfg.udp.sockets),
      (socket, fictionet_layer_udp.Meta, cfg.udp.entries),
      (socket, fictionet_layer_udp.Meta, cfg.udp.entries),
      (socket, U8, cfg.udp.payload_bytes),
      (socket, U8, cfg.udp.payload_bytes),
      (1#usize, sockets.UdpEntry, cfg.udp.sockets)] octets

/-- What `Limits::try_memory_bytes` answers: the octets needed, or what is wrong with the limits. -/
def Sizes (cfg : sockets.layout.SocketConfig) : core.result.Result Usize sockets.layout.LayoutError → Prop
  | .Ok octets => Taken cfg ∧ Fits cfg ∧ Needs cfg octets.val
  | .Err .InvalidConfig => ¬ Taken cfg
  | .Err .Overflow => Taken cfg ∧ (Fits cfg → ∀ octets, Needs cfg octets → Usize.max < octets)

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
