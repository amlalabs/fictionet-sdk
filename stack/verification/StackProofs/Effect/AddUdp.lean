import FictionetStack.Groups.sockets_udp_UdpSockets_leaving
import CoreProofs.Lemmas.Loop.For
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse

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

private theorem walk (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (id : U32) (rows : Usize) :
    ∀ set u t count held octets limit4 limit6 index res,
      sockets.udp.UdpSockets.add_loop udp set u t count held octets limit4 limit6 id rows index = ok res →
      ∀ h, res.1 = .Ok h → ∃ final generation, UdpRowNew udp res.2.2.2.1 h final generation := by
  intro set u t count held octets limit4 limit6 index
  generalize distance : rows.val - index.val = n
  induction n using Nat.strong_induction_on generalizing set u t count held octets limit4 limit6 index with
  | _ n ih =>
  subst n
  intro res run h named
  rw [sockets.udp.UdpSockets.add_loop.eq_def] at run
  by_cases inRange : index < rows
  · rw [ite_eq_left inRange] at run
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index rows inRange
    have less : rows.val - next.val < rows.val - index.val := by
      change index.val < rows.val at inRange
      omega
    obtain ⟨mid, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨entries, back, _, borrowed, view⟩ := entriesLaw mid.entries
    rw [borrowed, Std.bind_ok] at run
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok, added] at run
    split at run
    · exact ih _ less _ _ _ _ _ _ _ _ next rfl res run h named
    · rename_i e found
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · split at run
        · obtain ⟨generation, grown, run⟩ := Library.bind_ok_inv run
          obtain ⟨tag, tagged, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨row, width, run⟩ := Library.bind_ok_inv run
          cases row with
          | none => exact ih _ less _ _ _ _ _ _ _ _ next rfl res run h named
          | some row =>
            cases Library.ok_inj run
            cases named
            have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries index).symm.trans found)).1
            refine ⟨_, generation, ?_, view _ (by simp [Slice.length]), ?_⟩
            · refine tag_of_ne_zero tagged fun zero => ?_
              have sum := Library.add_val grown
              rw [zero] at sum
              exact absurd sum (Nat.succ_ne_zero _).symm
            · rw [← row_u32_cast_back width]
              exact slice_set_opt_some_getElem?_self entries index _ bound
        · exact ih _ less _ _ _ _ _ _ _ _ next rfl res run h named
      · exact ih _ less _ _ _ _ _ _ _ _ next rfl res run h named
  · rw [ite_eq_right inRange] at run
    cases Library.ok_inj run
    cases named

/-- `SocketSet::add_udp` delegates to `UdpSockets::add` and updates only the UDP table. -/
theorem add_udp_inner
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (ran : sockets.SocketSet.add_udp tcp udp ss = ok (answer, after)) :
    sockets.udp.UdpSockets.add udp ss.udp = ok (answer, after.udp) ∧
      after = { ss with udp := after.udp } := by
  unfold sockets.SocketSet.add_udp at ran
  obtain ⟨⟨_, _⟩, inner, done_⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj done_)
  exact ⟨inner, rfl⟩

/-- An `add_udp` that answers a handle left a new socket in the handle's row. -/
theorem add_udp_new (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {h : sockets.UdpHandle}
    (ran : sockets.SocketSet.add_udp tcp udp ss = ok (.Ok h, after)) :
    ∃ final generation, UdpRowNew udp after.udp.entries h final generation := by
  unfold sockets.SocketSet.add_udp at ran
  obtain ⟨⟨_, _⟩, add, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  unfold sockets.udp.UdpSockets.add at add
  obtain ⟨_, _, add⟩ := Library.bind_ok_inv add
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, loop, add⟩ := Library.bind_ok_inv add
  cases Library.ok_inj add
  exact walk entriesLaw _ _ _ _ _ _ _ _ _ _ _ _ loop h rfl

/-- The call leaves the TCP table. -/
theorem add_udp_tcp {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {answer}
    (ran : sockets.SocketSet.add_udp tcp udp ss = ok (answer, after)) : after.tcp = ss.tcp := by
  unfold sockets.SocketSet.add_udp at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rw [← (Library.ok_pair_inj ran).2]

end StackEffect
