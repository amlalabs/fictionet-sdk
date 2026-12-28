import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan
import FictionetStack.Groups.sockets_Capacities
import StackProofs.Effect.Stack.SocketSetNew
import FictionetStack.Groups.sockets_SocketSet_add_udp

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The exact constructor width witness covers every index the public add
scan can visit, including partially occupied tables. -/
theorem row_u32_below_representable {at_ capacity : Usize} {top : U32}
    (capacityOk : sockets.row_u32 capacity = ok (some top)) (inside : at_ ≤ capacity) :
    sockets.row_u32 at_ = ok (some (UScalar.cast .U32 at_)) := by
  unfold sockets.row_u32 at capacityOk ⊢
  simp only [lift, Std.bind_ok] at capacityOk ⊢
  have capOk : capacity ≤ (UScalar.cast .Usize core.num.U32.MAX : Usize) := by
    by_contra bad
    have tooLarge := lt_of_not_ge bad
    rw [ite_eq_left tooLarge] at capacityOk
    cases Library.ok_inj capacityOk
  rw [ite_eq_right (not_lt_of_ge (inside.trans capOk))]

/-- SocketSet's actual public add delegates to the same reclaim/allocate scan
and changes only the returned UDP facade. -/
theorem socketSet_add_udp_native_exact
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity : Usize} {before after : Sockets} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before.udp capacity)
    (run : sockets.SocketSet.add_udp tcp udp before = ok (answer, after)) :
    UdpAddScan udp capacity before.udp 0#usize answer after.udp ∧
      UdpSocketOccupiedTable udp after.udp capacity ∧ after = { before with udp := after.udp } := by
  unfold sockets.SocketSet.add_udp at run
  obtain ⟨⟨res, returned⟩, add, rest⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  obtain ⟨scan, reached⟩ := udpSockets_add_native_exact rows entriesLaw table add
  exact ⟨scan, reached, rfl⟩

#print axioms row_u32_below_representable
#print axioms socketSet_add_udp_native_exact

end StackGlue.Poll
