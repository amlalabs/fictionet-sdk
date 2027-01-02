import Udp.Spec.Host.Arrival
import Udp.Spec.Host.Send

/-! # The memory of UDP's sockets

Each socket has two queues of one size, for what it receives and for what it sends, and two sockets may differ.
`Sockets` lists them by their slots. It says by which size `rfc/udp` judges

* a lost datagram: that of the socket it was for (`Sockets.receiveBuffer`);
* a refused send: a send names no socket, and any of them may take it, so no queue has room for it
  (`Run.sendQueues`). A send from 0.0.0.0 to 255.255.255.255 goes to the socket with the bootstrap
  permission alone (RFC 1122 3.2.1.3 (a)), and that one's queue counts;
* a BIND refused for want of a place: the places are the sockets with memory (`Sockets.places`). -/

set_option autoImplicit false

namespace Udp.Host

/-- A socket: the size of each of its two queues, which hold nothing when it has no memory, and the receive port it is
bound to. -/
structure SocketMemory extends QueueSize where
  port : Option ReceivePort := none

/-- A socket has no memory, or its receive buffer holds a datagram of at least what each host must be able to receive. -/
def HoldsLeast (size : QueueSize) : Prop :=
  size.datagrams = 0 ∧ size.octets = 0 ∨ size.datagrams ≠ 0 ∧ minReceiveBuffer false ≤ size.octets

/-- The sockets of a host. A socket's slot is its place in the list. -/
abbrev Sockets := List SocketMemory

namespace Sockets

/-- The sockets that hold memory, bound or not. -/
def places (sockets : Sockets) : Nat := sockets.countP (·.octets != 0)

/-- `slot` is a socket bound to nothing. -/
def Unbound (sockets : Sockets) (slot : Nat) : Prop := ∃ s, sockets[slot]? = some s ∧ s.port = none

/-- `slot` is a socket with memory and bound to nothing: a BIND may take it. -/
def Free (sockets : Sockets) (slot : Nat) : Prop := ∃ s, sockets[slot]? = some s ∧ s.port = none ∧ s.octets ≠ 0

/-- A queue of `slot` holds `octets` octets. -/
def Holds (sockets : Sockets) (slot octets : Nat) : Prop :=
  ∃ s, sockets[slot]? = some s ∧ s.octets ≠ 0 ∧ octets ≤ s.octets

/-- The socket of `slot` is bound to `port`. -/
def bind (sockets : Sockets) (slot : Nat) (port : ReceivePort) : Sockets :=
  sockets.modify slot ({ · with port := some port })

/-- `port` is closed. Its socket keeps its memory. -/
def close (sockets : Sockets) (port : ReceivePort) : Sockets :=
  sockets.map fun s => if s.port = some port then { s with port := none } else s

/-- The socket of `slot` has queues of the size `size` from now on, or when that is nothing no memory. -/
def refit (sockets : Sockets) (slot : Nat) (size : QueueSize) : Sockets :=
  sockets.modify slot ({ · with toQueueSize := size })

/-- The socket of `slot` is asked to have queues of the size `size`, and has them now or stays as it is. It stays only
when it is bound, the queues would hold less than the least receive buffer, or a send still waits in its own queue
(`waiting`). -/
inductive Refits (sockets : Sockets) (waiting : Prop) (slot : Nat) (size : QueueSize) : Bool → Sockets → Prop
  | done (unbound : sockets.Unbound slot) (least : HoldsLeast size) :
      Refits sockets waiting slot size true (sockets.refit slot size)
  | refused (why : ¬ sockets.Unbound slot ∨ ¬ HoldsLeast size ∨ waiting) :
      Refits sockets waiting slot size false sockets

/-- One socket more, with no memory. -/
def grow (sockets : Sockets) : Sockets := sockets ++ [{ datagrams := 0, octets := 0 }]

/-- The receive buffer of the socket bound to `port`; none when no socket is. -/
def receiveBuffer (sockets : Sockets) (port : ReceivePort) : Option Nat :=
  (sockets.find? (·.port = some port)).map (·.octets)

/-- All sockets have queues of `octets` octets. -/
def OfSize (sockets : Sockets) (octets : Nat) : Prop := ∀ s ∈ sockets, s.octets = octets

variable {sockets : Sockets} {octets : Nat}

theorem OfSize.bind (all : sockets.OfSize octets) (slot : Nat) (port : ReceivePort) :
    (sockets.bind slot port).OfSize octets := by
  intro s mem
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  rw [Sockets.bind, List.getElem?_modify] at at_
  obtain ⟨old, there, rfl⟩ := Option.map_eq_some_iff.mp at_
  split <;> exact all old (List.mem_of_getElem? there)

theorem OfSize.close (all : sockets.OfSize octets) (port : ReceivePort) : (sockets.close port).OfSize octets := by
  intro s mem
  obtain ⟨old, there, rfl⟩ := List.mem_map.mp mem
  split <;> exact all old there

/-- With one size for all sockets, a lost datagram is judged by it. -/
theorem OfSize.receiveBuffer (all : sockets.OfSize octets) {port : ReceivePort}
    (bound : ∃ s ∈ sockets, s.port = some port) : sockets.receiveBuffer port = some octets := by
  obtain ⟨found, is⟩ : ∃ found, sockets.find? (·.port = some port) = some found :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr (by simpa using bound))
  rw [Sockets.receiveBuffer, is, Option.map_some, all found (List.mem_of_find?_eq_some is)]

/-- And every socket is a place. -/
theorem OfSize.places (all : sockets.OfSize octets) (memory : octets ≠ 0) : sockets.places = sockets.length :=
  List.countP_eq_length.mpr fun s mem => by simpa [all s mem] using memory

end Sockets

end Udp.Host
