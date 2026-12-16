import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Actual first native scan visit: a Free slot zero and successful checked
increment allocate immediately in that same slot. This also works in a
physically larger table with only this first entry currently occupied. -/
theorem udpSockets_add_first_free
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : UdpSocks} {capacity : Usize}
    {entries : Slice sockets.UdpEntry} {back : Slice sockets.UdpEntry → UE} {entry : sockets.UdpEntry}
    {generation : U32} {tag : U64} {count : Usize}
    (rowCount : (udpRowsOf udp).count before.udp.rows = ok capacity) (positive : 0#usize < capacity)
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (write : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut before.entries = ok (entries, back))
    (first : entries[0#usize]? = some entry) (free : entry.state = .Free)
    (below : entry.generation < core.num.U32.MAX) (bump : entry.generation + 1#u32 = ok generation)
    (tagged : sockets.tag_of before.set generation = ok tag) (oneMore : before.count + 1#usize = ok count) :
    sockets.udp.UdpSockets.add udp before = ok (.Ok ⟨tag, 0#u32⟩,
      { before with entries := back (entries.set_opt 0#usize (some (udpMintedEntry generation tag))), count }) := by
  have reclaim : sockets.udp.UdpSockets.free_if_settled udp before 0#usize = ok before := by
    unfold sockets.udp.UdpSockets.free_if_settled
    simp only [udpSockets_leaving_of_entry read first, free, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  have rowZero : sockets.row_u32 0#usize = ok (some 0#u32) := by
    unfold sockets.row_u32
    simp only [lift, Std.bind_ok]
    have notGreater : ¬ (0#usize : Usize) > (UScalar.cast .Usize core.num.U32.MAX : Usize) := by scalar_tac
    rw [ite_eq_right notGreater]
    have cast : (UScalar.cast .U32 0#usize : U32) = 0#u32 := by
      apply UScalar.eq_of_val_eq
      simp [UScalar.cast_val_eq]
    rw [cast]
  unfold sockets.udp.UdpSockets.add sockets.udp.UdpSockets.rows
  rw [rowCount, Std.bind_ok]
  unfold sockets.udp.UdpSockets.add_loop
  simp only [positive, ↓reduceIte, reclaim, write, Std.bind_ok, core.slice.Slice.get_mut,
    uncurry_apply_pair, first, free, below, bump, tagged, oneMore, rowZero, udpMintedEntry]

theorem socketSet_add_udp_first_free
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : Sockets}
    {capacity : Usize} {entries : Slice sockets.UdpEntry} {back : Slice sockets.UdpEntry → UE}
    {entry : sockets.UdpEntry} {generation : U32} {tag : U64} {count : Usize}
    (rowCount : (udpRowsOf udp).count before.udp.udp.rows = ok capacity) (positive : 0#usize < capacity)
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.udp.entries = ok entries)
    (write : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut before.udp.entries = ok (entries, back))
    (first : entries[0#usize]? = some entry) (free : entry.state = .Free)
    (below : entry.generation < core.num.U32.MAX) (bump : entry.generation + 1#u32 = ok generation)
    (tagged : sockets.tag_of before.udp.set generation = ok tag) (oneMore : before.udp.count + 1#usize = ok count) :
    sockets.SocketSet.add_udp tcp udp before = ok (.Ok ⟨tag, 0#u32⟩, { before with
      udp := { before.udp with entries := back (entries.set_opt 0#usize (some (udpMintedEntry generation tag))), count } }) := by
  unfold sockets.SocketSet.add_udp
  rw [udpSockets_add_first_free rowCount positive read write first free below bump tagged oneMore, Std.bind_ok]
  rfl

#print axioms udpSockets_add_first_free
#print axioms socketSet_add_udp_first_free

end StackGlue.Poll
