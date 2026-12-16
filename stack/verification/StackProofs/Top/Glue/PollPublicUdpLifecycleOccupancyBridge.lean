import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

theorem UdpSocketOccupiedTable.toUdpNoNamedEmpty
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp us capacity) : UdpNoNamedEmpty udp us := by
  intro count rows zero i sock inside row
  have same : capacity = count := Library.ok_inj (table.rowCount.symm.trans rows)
  subst count
  exact table.physically_empty_of_zero_count zero i sock inside row

/-- The previous no-Leaving model embeds without changing its physical or
facade index. The occupied invariant also applies when those counts differ. -/
theorem UdpSocketTableInv.to_occupied
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks}
    (table : UdpSocketTableInv udp us) : ∃ capacity, UdpSocketOccupiedTable udp us capacity := by
  obtain ⟨capacity, rows, entries, entryRead, length, count, all⟩ := table.count
  have noLeaving : ∀ e ∈ entries.val, e.state ≠ .Leaving := by
    intro e member
    obtain ⟨i, original⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp original).1
    have capacityBound := capacity.hBounds
    have physical : i < capacity.val := by
      rw [← length, Slice.length]
      exact inside
    let index : Usize := Usize.ofNatCore i (by omega)
    have at_ : entries[index]? = some e := original
    exact (all index e physical at_).1
  refine ⟨capacity, rows, entries, entryRead, length, count.trans
    (udpOccupiedCount_eq_named_of_no_leaving entries.val noLeaving).symm, ?_⟩
  intro i entry inside at_
  obtain ⟨noClose, named, free⟩ := all i entry inside at_
  cases state : entry.state with
  | Named => exact named state
  | Free => exact free state
  | Leaving => exact (noClose state).elim

#print axioms UdpSocketOccupiedTable.toUdpNoNamedEmpty
#print axioms UdpSocketTableInv.to_occupied

end StackGlue.Poll
