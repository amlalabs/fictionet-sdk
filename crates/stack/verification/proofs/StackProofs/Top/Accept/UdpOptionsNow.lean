import StackProofs.Acceptance.TellsCall
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollNetTraceUdpSendMade

/-! # The options in front of a datagram are the ones its socket has

The host counts a datagram's IP options with its data, and puts in front of the data what the socket was last set to. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records} {m : PublicModel p}
  {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry}

/-- The entry a handle selects is the one it names. -/
theorem udpNamed_of_selected (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry) : UdpNamed before.sockets handle entry :=
  let ⟨_, entries, here⟩ := selected.read
  ⟨minted, ⟨_, entries, by rw [← selected.row]; exact here⟩, selected.tag⟩

theorem udpFront_now (reached : PublicReached p before m) (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry) :
    udpFront entry.ip_options entry.ip_options.count = g.optionsNow handle := by
  obtain ⟨_, read, here⟩ := selected.read
  rw [Program.optionsNow, (program.udp handle entry (udpNamed_of_selected minted selected)).options]
  exact udpFront_eq (reached.udp.rooms.words _ slot entry read here)

/-- The length the host checks: a datagram too long to be counted is counted as less, and refused all the same. -/
theorem udpWhole_le (reached : PublicReached p before m) (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry) (len : Usize) :
    (udpWhole entry len).val ≤ (g.optionsNow handle).length + len.val := by
  obtain ⟨_, read, here⟩ := selected.read
  rw [← udpFront_now reached program minted selected,
    udpFront_length (reached.udp.rooms.words _ slot entry read here), ← U8.cast_Usize_val_eq]
  unfold udpWhole
  rw [Library.usize_sat_add_val]
  omega

/-- One that is not refused for its length is counted whole. -/
theorem udpWhole_now (reached : PublicReached p before m) (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry) {row : fictionet_layer_udp.Socket p.U p.P}
    {to_ : sockets.udp.UdpTo} {len : Usize} {ends : addresses.Address × fictionet_layer_udp.SourceCheck}
    (found : udpSendEnds p.udp before.sockets.udp before.ifaceState.stack entry.df_mode row to_ (udpWhole entry len) = ok (.Ok ends)) :
    (udpWhole entry len).val = (g.optionsNow handle).length + len.val := by
  obtain ⟨_, read, here⟩ := selected.read
  rw [← udpFront_now reached program minted selected, udpFront_length (reached.udp.rooms.words _ slot entry read here),
    udpWhole_val found, Nat.add_comm]

#print axioms udpFront_now
#print axioms udpWhole_le
#print axioms udpWhole_now

end StackAccept
