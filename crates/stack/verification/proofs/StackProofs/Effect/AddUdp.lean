import FictionetStack.Groups.sockets_SocketSet_add_udp
import StackProofs.Effect.Sockets.UdpAdd
import StackProofs.Effect.Sockets.UdpName

/-! # The row `add_udp` gives, and the TCP table it leaves

On any table. What the call does to the other rows, on a table that holds the
invariant, is `StackGlue.Poll.socketSet_add_udp_native_exact`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackGlue StackGlue.Poll

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The row of `h` holds a new socket's entry, its tag the handle's. -/
structure UdpRowNew (udp : sockets.UdpMemory UM UE U P Rows Addr) (after : UE) (h : sockets.UdpHandle)
    (final : Slice sockets.UdpEntry) (generation : U32) : Prop where
  tag : h.tag ≠ 0#u64
  left : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after = ok final
  now : final[UScalar.cast .Usize h.row]? =
    some { sockets.UdpEntry.EMPTY with tag := h.tag, generation, state := .Named }

/-- An `add_udp` that answers a handle left a new socket in the handle's row. -/
theorem add_udp_new (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {h : sockets.UdpHandle}
    {buffers : sockets.layout.UdpBuffers} (ran : sockets.SocketSet.add_udp tcp udp ss buffers = ok (.Ok h, after)) :
    ∃ final generation, UdpRowNew udp after.udp.entries h final generation := by
  unfold sockets.SocketSet.add_udp at ran
  obtain ⟨⟨_, _⟩, add, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  cases udpSockets_add_ran add with
  | named _ _ _ _ given =>
    obtain ⟨entries, _, named⟩ := udpSockets_name_ran entriesLaw given
    cases named with
    | @named _ _ generation _ _ row tag _ was _ left =>
      refine ⟨_, generation, tag, left, ?_⟩
      rw [← row]
      exact slice_set_opt_some_getElem?_self entries _ _ (List.getElem?_eq_some_iff.mp was).1

/-- The call leaves the TCP table. -/
theorem add_udp_tcp {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {buffers answer}
    (ran : sockets.SocketSet.add_udp tcp udp ss buffers = ok (answer, after)) : after.tcp = ss.tcp := by
  unfold sockets.SocketSet.add_udp at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rw [← (Library.ok_pair_inj ran).2]

end StackEffect
