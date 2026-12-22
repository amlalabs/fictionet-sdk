import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import FictionetStack.Groups.sockets_udp_UdpSockets_tx_len
import FictionetStack.Groups.sockets_udp_Pending_NONE
import FictionetStack.Groups.sockets_tag_of
import FictionetStack.Groups.sockets_udp_UdpSockets_waiting

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- A closing row occupies its entry until the native allocation scan reclaims it. -/
def udpEntryOccupied (entry : sockets.UdpEntry) : Bool :=
  match entry.state with
  | .Free => false
  | .Named | .Leaving => true

def udpOccupiedCount (entries : List sockets.UdpEntry) : Nat :=
  entries.countP udpEntryOccupied

theorem udpOccupiedCount_le_length (entries : List sockets.UdpEntry) :
    udpOccupiedCount entries ≤ entries.length :=
  List.countP_le_length

theorem udpOccupiedCount_eq_zero (entries : List sockets.UdpEntry) :
    udpOccupiedCount entries = 0 ↔ ∀ e ∈ entries, e.state = .Free := by
  rw [udpOccupiedCount, List.countP_eq_zero]
  constructor
  · intro empty e member
    have h := empty e member
    cases state : e.state <;> simp_all [udpEntryOccupied]
  · intro allFree e member
    simp [udpEntryOccupied, allFree e member]

theorem udpOccupiedCount_eq_named_of_no_leaving (entries : List sockets.UdpEntry)
    (noLeaving : ∀ e ∈ entries, e.state ≠ .Leaving) :
    udpOccupiedCount entries = udpNamedCount entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      have tail := ih (fun e member => noLeaving e (List.mem_cons_of_mem _ member))
      have head := noLeaving entry List.mem_cons_self
      unfold udpOccupiedCount at tail
      cases state : entry.state <;> simp_all [udpOccupiedCount, udpEntryOccupied, udpNamedCount, Nat.add_comm]

theorem udpOccupiedCount_set (entries : List sockets.UdpEntry) (i : Nat) (entry : sockets.UdpEntry)
    (inside : i < entries.length) :
    udpOccupiedCount (entries.set i entry) =
      udpOccupiedCount entries - (if udpEntryOccupied entries[i] then 1 else 0) +
        (if udpEntryOccupied entry then 1 else 0) :=
  List.countP_set inside

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Separate the physical row bound from the native facade's occupied count.
A Leaving entry has lost its handle and application reports, while the
underlying send queue can still be live or can already have drained. -/
structure UdpSocketOccupiedTable (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us : UdpSocks) (capacity : Usize) : Prop where
  rowCount : (udpRowsOf udp).count us.udp.rows = ok capacity
  backing : ∃ entries,
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok entries ∧
    entries.length = capacity.val ∧ us.count.val = udpOccupiedCount entries.val ∧
    ∀ (i : Usize) (entry : sockets.UdpEntry), i.val < capacity.val → entries[i]? = some entry →
      match entry.state with
      | .Named => entry.generation ≠ 0#u32 ∧
          sockets.tag_of us.set entry.generation = ok entry.tag ∧ entry.tag ≠ 0#u64
      | .Free => entry.tag = 0#u64 ∧
          ∀ sock, (udpRowsOf udp).row us.udp.rows i = ok (some sock) → sock.tx.len = 0#usize
      | .Leaving => entry.tag = 0#u64 ∧ entry.error = none ∧ entry.pending = sockets.udp.Pending.NONE

theorem UdpSocketOccupiedTable.count_le_capacity
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp us capacity) : us.count.val ≤ capacity.val := by
  obtain ⟨entries, _, length, count, _⟩ := table.backing
  have bound := udpOccupiedCount_le_length entries.val
  rw [count, ← length]
  exact bound

theorem UdpSocketOccupiedTable.physically_empty_of_zero_count
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp us capacity) (zero : us.count = 0#usize)
    (i : Usize) (sock : Socket U P) (inside : i < capacity)
    (row : (udpRowsOf udp).row us.udp.rows i = ok (some sock)) : sock.tx.len = 0#usize := by
  obtain ⟨entries, _, length, occupied, facts⟩ := table.backing
  have iLen : i.val < entries.val.length := by rw [← Slice.length, length]; exact inside
  let entry : sockets.UdpEntry := entries.val[i.val]
  have at_ : entries[i]? = some entry := by simp [entry, List.getElem?_eq_getElem iLen]
  have empty : udpOccupiedCount entries.val = 0 := by rw [← occupied, zero]; rfl
  have free := (udpOccupiedCount_eq_zero entries.val).mp empty entry (List.getElem_mem iLen)
  have selected := facts i entry inside at_
  rw [free] at selected
  exact selected.2 sock row

theorem UdpSocketOccupiedTable.zero_waiting
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp us capacity) (zero : us.count = 0#usize) :
    sockets.udp.UdpSockets.waiting udp us = ok false ∧
      ∀ (i : Usize) sock, i < capacity →
        (udpRowsOf udp).row us.udp.rows i = ok (some sock) → sock.tx.len = 0#usize := by
  exact ⟨by simp [sockets.udp.UdpSockets.waiting, zero], fun i sock inside row => table.physically_empty_of_zero_count zero i sock inside row⟩

#print axioms udpOccupiedCount_set
#print axioms UdpSocketOccupiedTable.count_le_capacity
#print axioms UdpSocketOccupiedTable.physically_empty_of_zero_count
#print axioms UdpSocketOccupiedTable.zero_waiting

end StackGlue.Poll
