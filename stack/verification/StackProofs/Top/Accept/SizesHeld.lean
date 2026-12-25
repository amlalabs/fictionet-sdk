import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.TcpPlacesAtStart
import StackProofs.Top.Glue.PollNetTraceTcpRowWidth
import StackProofs.Top.Glue.PollPublicTcpSizes
import StackProofs.Top.Glue.PollPublicUdpSizes

/-! # The sockets tell the buffer sizes the network was made with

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
  /-- The TCP table has as many entries as the settings say, and a handle can name each. -/
  tcpEntries : TcpEntriesSized p.tcp s.tcpPlaces state.sockets.tcp
  tcpNamed : s.tcpPlaces ≤ U32.max

theorem SizesHeld.start {start : PublicNetStart p before} (made : MadeAsRun o start s) : SizesHeld s before := by
  obtain ⟨_, _, _, _, _, new, -⟩ :=
    initial_socket_set_udp_history p.storage.udpLayer.rows p.storage.udpEntries start.udpNew start.socketsNew
  obtain ⟨receive, send⟩ := start.tcp_sizes
  obtain ⟨entries, octets⟩ := start.udp_sizes
  rw [← made.asked.tcp] at receive send
  rw [← made.asked.udp] at entries octets
  obtain ⟨-, ⟨_, read, size⟩, named⟩ := tcpPlaces_at_start made.asked
  exact ⟨receive, send, entries, octets, made.asked.udp ▸ new.entries,
    fun _ again => by cases Library.ok_inj (read.symm.trans again); exact size, named⟩

theorem SizesHeld.step {m : PublicModel p} (held : SizesHeld s before) (reached : PublicReached p before m)
    (call : PublicCall p before after) : SizesHeld s after :=
  have ⟨receive, send⟩ := call.tcp_sizes_kept
  have ⟨entries, octets⟩ := reached.udp_sizes_kept call
  ⟨receive.trans held.tcpReceive, send.trans held.tcpSend, entries.trans held.udpEntries, octets.trans held.udpOctets,
    held.udpRoom, call.tcpEntriesSized held.tcpEntries, held.tcpNamed⟩

#print axioms SizesHeld.start
#print axioms SizesHeld.step

end StackAccept
