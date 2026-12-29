import LinkLayer.Top.Constants
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Glue.PollLinkPlacesKept
import StackProofs.Top.Glue.PollPublicTcpSizes
import StackProofs.Top.Glue.PollPublicUdpPlacesKept
import StackProofs.Top.Glue.PollPublicUdpSizes

/-! # The network has the sizes it was made with

The sockets tell the sizes of their buffers, and Link's tables have the places of the memory they were given.

`SizesHeld` holds when the network is made, and every public call keeps it.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings}

structure SizesHeld (s : Settings) (state : p.State) : Prop where
  tcpReceive : state.sockets.tcp.receive_bytes = s.tcp.receive_bytes
  tcpSend : state.sockets.tcp.send_bytes = s.tcp.send_bytes
  udpEntries : state.sockets.udp.queue_entries = s.udp.entries
  udpOctets : state.sockets.udp.queue_bytes = s.udp.payload_bytes
  /-- A UDP queue has room for an entry. -/
  udpRoom : s.udp.entries ≠ 0#usize
  /-- Every UDP send queue has a place for each of its entries, and its octets. -/
  udpPlaces : UdpTxPlaces p.udp s.udp.entries.val state.sockets.udp
  udpCap : s.udpStart.cap = s.udp.payload_bytes.val
  neighbours : state.ifaceState.stack.link.neighbours.val.length = s.neighbours
  neighbours6 : state.ifaceState.stack.link.nd.cache.val.length = s.neighbours6
  /-- There is a place for a neighbour. -/
  neighbour : 0 < s.neighbours
  /-- There are more places for IPv6 neighbours than for default routers. -/
  neighbour6 : 2 < s.neighbours6

theorem SizesHeld.start {start : PublicNetStart p before} (made : MadeAsRun o start s) : SizesHeld s before := by
  have new := UdpLayerTop.udp_new_made _ _ _ _ _ start.udpNew
  obtain ⟨receive, send⟩ := start.tcp_sizes
  obtain ⟨entries, octets⟩ := start.udp_sizes
  obtain ⟨neighbours, neighbours6⟩ := Prod.mk.inj start.link_places
  have ⟨neighbour, neighbour6, _⟩ := (interface_new_some start.ifaceNew).1
  rw [LinkConstants.routers6_val] at neighbour6
  rw [← made.asked.udp] at entries octets
  have sizes := made.asked.tcp
  exact ⟨receive.trans (congrArg (·.receive_bytes) sizes).symm, send.trans (congrArg (·.send_bytes) sizes).symm, entries, octets,
    made.asked.udp ▸ new.entries, made.asked.udp ▸ start.udp_places, made.asked.udp ▸ made.asked.udpBuffer,
    neighbours.trans made.asked.neighbours.symm, (Prod.mk.inj neighbours6).1.trans made.asked.neighbours6.symm,
    made.asked.neighbours ▸ neighbour, made.asked.neighbours6 ▸ neighbour6⟩

theorem SizesHeld.step {m : PublicModel p} (held : SizesHeld s before) (reached : PublicReached p before m)
    (call : PublicCall p before after) : SizesHeld s after :=
  have ⟨receive, send⟩ := call.tcp_sizes_kept
  have ⟨entries, octets⟩ := reached.udp_sizes_kept call
  have ⟨neighbours, neighbours6, _⟩ := LinkLayerState.tablePlaces_eq.mp call.link_places
  ⟨receive.trans held.tcpReceive, send.trans held.tcpSend, entries.trans held.udpEntries, octets.trans held.udpOctets,
    held.udpRoom, reached.udp_places call held.udpPlaces (congrArg _ held.udpEntries), held.udpCap,
    neighbours.trans held.neighbours, neighbours6.trans held.neighbours6, held.neighbour, held.neighbour6⟩

#print axioms SizesHeld.start
#print axioms SizesHeld.step

end StackAccept
