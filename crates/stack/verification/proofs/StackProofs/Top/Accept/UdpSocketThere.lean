import StackProofs.Top.Accept.ReadsOptions
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.UdpEntryWrittenOf

/-! # The socket of a UDP handle

A handle that is not refused has one, the program holds it, and it is in the row where it is bound.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop (cfgWithLive slotCount_of_run udp_new_slotCount_eq_count)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {s : Settings} {handle : sockets.UdpHandle}

/-- `Udp::new` takes only rows that hold a socket, and none is ever emptied. -/
theorem udp_socket_there (reached : PublicReached p before m) (holds : HoldsSettings s m) {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot)) :
    ∃ entry row, UdpSocketAt p.udp before.sockets.udp handle slot entry row := by
  obtain ⟨place, entries, entry, read, here, tag⟩ := udp_selected selected
  obtain ⟨_, read', length, -⟩ := reached.udp.carrier.table.backing
  cases Library.ok_inj (read.symm.trans read')
  obtain ⟨q, _, state, _⟩ := reached.udp.aligned
  have full : (cfgWithLive m.base.udpCfg q.live).slotCount = m.udpRows.val := by
    rw [slotCount_of_run state.run, holds.udpPlaces, holds.udpRows]
  obtain ⟨row, rowAt⟩ := (udp_new_slotCount_eq_count _ _ state.body.count).mp
    (state.body.slots.trans full) slot (length ▸ (List.getElem?_eq_some_iff.mp here).1)
  exact ⟨entry, row, selected, place, ⟨entries, read, here⟩, tag, rowAt⟩

/-- A handle that is not refused has a row. -/
theorem udp_row_there (reached : PublicReached p before m) (holds : HoldsSettings s m) {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot)) :
    p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      before.sockets.udp.udp.rows slot ≠ ok none := by
  obtain ⟨_, _, at_⟩ := udp_socket_there reached holds selected
  rw [at_.rowAt]
  exact fun no => nomatch Library.ok_inj no

variable {o : Offsets} {g : Program} {r : Records} {at_row : Usize} {entry : sockets.UdpEntry}
  {row : fictionet_layer_udp.Socket p.U p.P}

theorem _root_.StackGlue.Poll.UdpSocketAt.named (at_ : UdpSocketAt p.udp before.sockets.udp handle at_row entry row)
    (minted : handle.tag ≠ 0#u64) : UdpNamed before.sockets handle entry := by
  obtain ⟨entries, read, here⟩ := at_.entryAt
  exact ⟨minted, ⟨entries, read, by rw [← at_.place]; exact here⟩, at_.tag⟩

/-- The program holds the socket. -/
theorem ProgramOf.udp_held (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64)
    (at_ : UdpSocketAt p.udp before.sockets.udp handle at_row entry row) : handle ∈ g.udps :=
  (program.udps handle).mpr ⟨entry, at_.named minted⟩

/-- The program does not hold a handle that is refused. -/
theorem ProgramOf.udp_unheld (program : ProgramOf o s before g r)
    (refused : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Err ())) : handle ∉ g.udps := by
  intro held
  obtain ⟨_, -, ⟨_, read, here⟩, tag⟩ := (program.udps handle).mp held
  exact udp_named_not_refused read here tag refused

/-- The slot of a bound socket is the row that the handle selects. -/
theorem ProgramOf.udp_slot (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64) {slot : Usize}
    {port : U16} (at_ : UdpSocketAt p.udp before.sockets.udp handle at_row entry row)
    (bound : g.port handle = some (slot, port)) :
    at_row = slot :=
  UScalar.eq_of_val_eq (at_.place.trans ((program.udp handle entry (at_.named minted)).slot slot port bound).symm)

#print axioms udp_socket_there
#print axioms ProgramOf.udp_held
#print axioms ProgramOf.udp_unheld
#print axioms ProgramOf.udp_slot

end StackAccept
