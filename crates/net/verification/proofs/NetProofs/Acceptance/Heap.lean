import FictionetNet
import Library
import RfcFormIpCalls.Memory
import RfcFormLinkCalls.Memory

/-! # The heap a network is made on

`Builder::build` takes all its memory through three calls of `iface::heap::Heap`: `places`, a
block full of one value; `room`, an empty one to fill; and `give_back`. `Keeps` is what a heap
promises of them. A table that grows asks through `grow`, `places` and `give_back`, and `Grows` is
what a heap promises of those. **It may refuse any request**, also one equal to a request it granted before:
nothing says when it does.

A heap here has a log of what it granted, what it refused and what came back. No code reads the
log. It is there to say what a run of `build` did with the heap.

**Trusted, not proved:** that `HeapOf`, the heap `build` makes of the program's `Allocator`, keeps
`Keeps`, and is the heap of `HeapOfAllocator.lean`, when the allocator keeps the contract of Rust's
`Allocator`. `docs/proofs.md` says what stands behind that. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Link.Calls (LinkMemory)
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace NetAccept

universe u

/-! ## The log -/

inductive Event where
  /-- A block with places for `places` values of `T`. -/
  | granted (T : Type) (places : Usize)
  | refused
  /-- `held` came back, with every block it owns. -/
  | back {T : Type} (held : T)

/-- The blocks granted, each by the type and the number of its values. -/
def blocks : List Event → Multiset (Type × Usize)
  | [] => 0
  | .granted T places :: rest => (T, places) ::ₘ blocks rest
  | _ :: rest => blocks rest

/-- Every request was granted, and nothing came back. -/
def AllGranted (events : List Event) : Prop := ∀ event ∈ events, ∃ T places, event = .granted T places

/-! ## The promise -/

/-- `heap` answers every call, and `log` tells what it did. -/
structure Keeps {A : Type} {H : Type u} (heap : fictionet_net.iface.heap.Heap H A) (log : H → List Event) : Prop where
  /-- `n` places of `value`, when `clone` copies it, or a refusal. -/
  places : ∀ {T : Type} (clone : core.clone.Clone T), (∀ x, clone.clone x = ok x) → ∀ (h : H) (n : Usize) (value : T),
    (∃ block h', heap.places clone h n value = ok (some block, h') ∧
        block.slice.val = List.replicate n.val value ∧ log h' = log h ++ [.granted T n]) ∨
      ∃ h', heap.places clone h n value = ok (none, h') ∧ log h' = log h ++ [.refused]
  /-- Room for `n` values and none in it, or a refusal. -/
  room : ∀ {T : Type} (h : H) (n : Usize),
    (∃ h', heap.room h n = ok (some ⟨alloc.vec.Vec.new T, n⟩, h') ∧ log h' = log h ++ [.granted T n]) ∨
      ∃ h', heap.room (T := T) h n = ok (none, h') ∧ log h' = log h ++ [.refused]
  give_back : ∀ {T : Type} (h : H) (held : T), ∃ h', heap.give_back h held = ok h' ∧ log h' = log h ++ [.back held]

/-! ## The promise of a heap that a table grows from -/

/-- `heap` answers every request for a table that is to grow, and may refuse it. It has no log: a network keeps its
state, which is then of a type too small to tell all the types that were asked for. -/
structure AnswersRequests {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) : Prop where
  /-- `n` places of `value`, when `clone` copies it, or a refusal. -/
  places : ∀ {T : Type} (clone : core.clone.Clone T), (∀ x, clone.clone x = ok x) → ∀ (g : G) (n : Usize) (value : T),
    ∃ answer g', heap.places clone g n value = ok (answer, g') ∧
      ∀ block, answer = some block → block.slice.val = List.replicate n.val value
  /-- The values stay, and when it answers `true` the table has as many places as asked. Refused, it is as it was. -/
  grow : ∀ {T : Type} (g : G) (table : fictionet_block.table.Table T A) (places : Usize), ∃ grown g' table',
    heap.grow g table places = ok (grown, g', table') ∧ table'.written = table.written ∧
      (grown = true → places.val ≤ table'.size.val) ∧ (grown = false → table' = table)
  give_back : ∀ {T : Type} (g : G) (held : T), ∃ g', heap.give_back g held = ok g'

/-- `heap` is one that a network grows from. `HeapOf` is, whatever its allocator refuses
(`on_allocator_grows`). -/
structure Grows {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) : Prop extends AnswersRequests heap where
  /-- Whether it has memory to give once the network is made is one answer. -/
  later : ∃ whether, heap.LATER = ok whether
  /-- No places need no memory: a heap that has any to give later grants them and stays as it is. -/
  nothing : heap.LATER = ok true → ∀ {T : Type} (clone : core.clone.Clone T), (∀ x, clone.clone x = ok x) →
    ∀ (g : G) (value : T), ∃ block, heap.places clone g 0#usize value = ok (some block, g)

/-- `HeapOf` of `iface/heap.rs`, on the allocator that answers its requests as `asks` does. It hands each request on, but
one for no places, which it answers itself: `Room::new` takes no block for a layout without octets. -/
def onAllocator {G A : Type} (asks : fictionet_net.iface.heap.Heap G A) : fictionet_net.iface.heap.Heap G A :=
  { asks with
    LATER := ok true
    places := fun {T} clone g n value =>
      if n = 0#usize then ok (some (alloc.vec.Vec.new T), g) else asks.places clone g n value }

/-- `refusals` counts what `heap` refused of the requests that a table which grows makes. -/
structure CountsRefusals {A G : Type} (heap : fictionet_net.iface.heap.Heap G A) (refusals : G → Nat) : Prop where
  places : ∀ {T : Type} {clone : core.clone.Clone T} {g g' : G} {n : Usize} {value : T} {answer},
    heap.places clone g n value = ok (answer, g') → refusals g' = refusals g + if answer.isNone then 1 else 0
  grow : ∀ {T : Type} {g g' : G} {table table' : fictionet_block.table.Table T A} {places : Usize} {grown},
    heap.grow g table places = ok (grown, g', table') → refusals g' = refusals g + if grown then 0 else 1
  give_back : ∀ {T : Type} {g g' : G} {held : T}, heap.give_back g held = ok g' → refusals g' = refusals g

/-- `record` has every request that `heap` refused a table which grows, in order: how long the table was, and what was asked. One for
a new table asks where there is nothing. -/
structure RecordsRefusals {A G : Type} (heap : fictionet_net.iface.heap.Heap G A)
    (record : G → List Machines.Storage.Refusal) : Prop where
  places : ∀ {T : Type} {clone : core.clone.Clone T} {g g' : G} {n : Usize} {value : T} {answer},
    heap.places clone g n value = ok (answer, g') → record g' = record g ++ if answer.isNone then [⟨0, n.val⟩] else []
  grow : ∀ {T : Type} {g g' : G} {table table' : fictionet_block.table.Table T A} {places : Usize} {grown},
    heap.grow g table places = ok (grown, g', table') →
      record g' = record g ++ if grown then [] else [⟨table.written.len.val, places.val⟩]
  give_back : ∀ {T : Type} {g g' : G} {held : T}, heap.give_back g held = ok g' → record g' = record g

/-- `NoHeap`, as a heap of blocks of any allocator. -/
abbrev noHeap (A : Type) : fictionet_net.iface.heap.Heap fictionet_net.iface.heap.NoHeap A :=
  fictionet_net.iface.heap.NoHeap.Insts.Fictionet_netIfaceHeapHeap A

/-- It has nothing to give later. -/
theorem noHeap_later (A : Type) : (noHeap A).LATER = ok false := by
  rw [noHeap, fictionet_net.iface.heap.NoHeap.Insts.Fictionet_netIfaceHeapHeap,
    fictionet_net.iface.heap.NoHeap.Insts.Fictionet_netIfaceHeapHeap.LATER]

/-- It refuses every request. -/
theorem noHeap_grows (A : Type) : Grows (noHeap A) where
  later := ⟨false, noHeap_later A⟩
  nothing gives := nomatch Library.ok_inj ((noHeap_later A).symm.trans gives)
  places _ _ g _ _ := ⟨none, g, rfl, nofun⟩
  grow g table _ := ⟨false, g, table, rfl, rfl, nofun, fun _ => rfl⟩
  give_back g _ := ⟨g, rfl⟩

/-! ## What a value owns -/

/-- A TCP row and a UDP row on the heap. -/
abbrev HeapTcpRow := fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
abbrev HeapUdpRow := fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)

/-- A closed connection on heap memory. -/
def closedRow := fictionet_layer_tcp.conn.Conn.closed_with_flight
  (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8)
  (alloc.vec.Vec.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run)
  (alloc.vec.Vec.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run)

/-- An empty queue on heap memory. -/
def newQueue := fictionet_layer_udp.Queue.new
  (alloc.vec.Vec.Insts.CoreConvertAsRefSlice fictionet_layer_udp.Meta)
  (alloc.vec.Vec.Insts.CoreConvertAsMutSlice fictionet_layer_udp.Meta)
  (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8)

/-- A UDP socket on two queues that is not bound: no port, no address, no peer, and no datagram waits. -/
def unboundRow (rx tx : fictionet_layer_udp.Queue (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)) :
    HeapUdpRow where
  port := 0#u16
  waiting := 0#usize
  address := none
  checked4 := .Unchecked
  checked6 := .Unchecked
  remote := none
  bootstrap := .Off
  rx := rx
  tx := tx

/-- The memory of a socket set on the heap. The tables of its sockets grow, each from a heap `G`. -/
abbrev HeapMemory (A G : Type) := fictionet_net.iface.build.SetMemory Unit Unit (fictionet_block.table.Table sockets.TcpEntry A)
  (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (fictionet_net.iface.heap.OnHeap HeapTcpRow A G)
  (alloc.vec.Vec fictionet_layer_tcp.Owed) (fictionet_block.table.Table sockets.UdpEntry A)
  (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8) (fictionet_net.iface.heap.OnHeap HeapUdpRow A G)
  (fictionet_layer_udp.memory.Addresses (Std.Array U32 4#usize) (Std.Array U128 4#usize))

/-- Every place of the table has a value, so its block is that of the values. -/
def IsFull {T A : Type} (table : fictionet_block.table.Table T A) : Prop := table.size = table.written.len

/-- The memory of a link on the heap. -/
abbrev HeapLink := LinkMemory.owned.Arenas

/-- The memory of IP on the heap. The octets of its messages are a table that grows from a heap `G`. -/
abbrev HeapIp (A G : Type) := fictionet_layer_ip.memory.Arenas Unit (Std.Array fictionet_layer_ip.Cidr4 4#usize)
  (Std.Array fictionet_layer_ip.Cidr6 4#usize) (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
  (Std.Array fictionet_layer_ip.routes.Route6 8#usize) (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
  IpMemory.owned.Reassembly IpMemory.owned.Messages (fictionet_net.iface.heap.OnHeap U8 A G)
  (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- The types whose values own no block. -/
inductive Plain : Type → Prop
  | octet : Plain U8
  | run : Plain fictionet_layer_tcp.assemble.Run
  | owed : Plain fictionet_layer_tcp.Owed
  | tcpEntry : Plain sockets.TcpEntry
  | datagram : Plain fictionet_layer_udp.Meta
  | udpEntry : Plain sockets.UdpEntry
  | neighbour : Plain fictionet_layer_link.Neighbour
  | neighbour6 : Plain fictionet_layer_link.nd.Neighbour6
  | notice : Plain fictionet_layer_link.OwedUp
  | message : Plain fictionet_layer_ip.icmp.Message
  /-- The tables that each have memory of their own, as one value (`fictionet_block::Boxed`). -/
  | ownAddresses : Plain (Std.Array fictionet_layer_link.nd.Own 4#usize)
  | destinations6 : Plain (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
  | owedFrames : Plain (Std.Array fictionet_layer_link.Owed 8#usize)
  | slots : Plain (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
  | routes4 : Plain (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
  | routes6 : Plain (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
  | pathMtu4 : Plain (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
  | pathMtu6 : Plain (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- The blocks that go back when a value is dropped, each with its number of places. They follow from the value. A
vector here stands for a block that is full, so its block has as many places as it has values, and an empty one stands
for no block that was granted with a place. A room knows its number of places. -/
inductive Owns : {T : Type} → T → Multiset (Type × Usize) → Prop
  /-- A block of plain values owns itself. -/
  | block {T : Type} (plain : Plain T) (block : alloc.vec.Vec T) : Owns block {(T, block.len)}
  /-- A table owns its block and what each row in it owns. -/
  | table {T : Type} {table : alloc.vec.Vec T} {each : List (Multiset (Type × Usize))} :
      each.length = table.val.length → (∀ row ∈ table.val.zip each, Owns row.1 row.2) →
      Owns table ((T, table.len) ::ₘ each.sum)
  /-- So does a room, which may not be full. -/
  | room {T A : Type} {room : fictionet_block.room.Room T A} {each : List (Multiset (Type × Usize))} :
      each.length = room.written.val.length → (∀ row ∈ room.written.val.zip each, Owns row.1 row.2) →
      Owns room ((T, room.size) ::ₘ each.sum)
  | pair {X Y : Type} {x : X} {y : Y} {a b : Multiset (Type × Usize)} : Owns x a → Owns y b → Owns (x, y) (a + b)
  /-- A value that has a block of its own is translated to the value alone. It is held with what was granted before it,
  three blocks at least: Lean cannot tell its type from that of a vector, so what owns fewer is not taken for one. -/
  | boxed {X T : Type} (plain : Plain T) (value : T) {x : X} {a : Multiset (Type × Usize)} :
      Owns x a → 2 < a.card → Owns (x, value) (a + {(T, 1#usize)})
  /-- The rows own what they are made on. -/
  | tcpRow {rx tx early sacked flights} {row : HeapTcpRow} {a b c d e : Multiset (Type × Usize)} :
      Owns rx a → Owns tx b → Owns early c → Owns sacked d → Owns flights e →
      closedRow rx tx early sacked flights = ok row → Owns row (a + b + c + d + e)
  | queue {entries octets queue} {a b : Multiset (Type × Usize)} :
      Owns entries a → Owns octets b → newQueue entries octets = ok queue → Owns queue (a + b)
  | udpRow {rx tx} {a b : Multiset (Type × Usize)} : Owns rx a → Owns tx b → Owns (unboundRow rx tx) (a + b)
  | memory {A G : Type} {memory : HeapMemory A G} {a b c d e : Multiset (Type × Usize)} :
      Owns memory.tcp_rows.table.written a → Owns memory.tcp_owed b → Owns memory.tcp_entries.written c →
      Owns memory.udp_rows.table.written d → Owns memory.udp_entries.written e →
      IsFull memory.tcp_rows.table → IsFull memory.tcp_entries → IsFull memory.udp_rows.table →
      IsFull memory.udp_entries → Owns memory (a + b + c + d + e)
  /-- The addresses and routers of a link are in it, and no blocks. Each other table has a block. -/
  | link {link : HeapLink} {a b c : Multiset (Type × Usize)} :
      Owns link.neighbours a → Owns link.neighbours6 b → Owns link.owed_up c →
      Owns link (a + b + c + {(Std.Array fictionet_layer_link.nd.Own 4#usize, 1#usize)} +
        {(Std.Array fictionet_layer_link.nd.Dest6 8#usize, 1#usize)} + {(Std.Array fictionet_layer_link.Owed 8#usize, 1#usize)})
  /-- And so it is with IP: its addresses are in it. -/
  | ip {A G : Type} {ip : HeapIp A G} {a b c : Multiset (Type × Usize)} :
      Owns ip.reassembly a → Owns ip.messages b → Owns ip.message_bytes.table.written c → IsFull ip.message_bytes.table →
      Owns ip (a + b + c + {(Std.Array fictionet_layer_ip.reasm.Slot 4#usize, 1#usize)} +
        {(Std.Array fictionet_layer_ip.routes.Route4 8#usize, 1#usize)} +
        {(Std.Array fictionet_layer_ip.routes.Route6 8#usize, 1#usize)} +
        {(Std.Array fictionet_layer_ip.PathMtu4 61#usize, 1#usize)} + {(Std.Array fictionet_layer_ip.Pmtu6 61#usize, 1#usize)})

/-! ## What came back -/

/-- `came` is what the values that came back owned. -/
inductive Returned : List Event → Multiset (Type × Usize) → Prop
  | nil : Returned [] 0
  | granted {T : Type} {places : Usize} {rest came} : Returned rest came → Returned (.granted T places :: rest) came
  | refused {rest came} : Returned rest came → Returned (.refused :: rest) came
  | back {T : Type} {held : T} {rest came a} : Owns held a → Returned rest came → Returned (.back held :: rest) (a + came)

/-- As many blocks came back as were granted, of each type and length. Blocks of one type and length are not told
apart: that no block comes back twice is Rust's, as a value is given back by handing it over. -/
def AllReturned (events : List Event) : Prop := Returned events (blocks events)

end NetAccept
