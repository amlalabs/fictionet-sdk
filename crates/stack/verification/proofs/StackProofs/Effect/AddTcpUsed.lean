import FictionetStack.Groups.sockets_SocketSet_add_tcp
import CoreProofs.Lemmas.Loop.For
import StackProofs.Lemmas.SliceWritten
import StorageLaws

/-! # `add_tcp` writes no entry in use -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackGlue.Poll

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
  {i : Usize} {e : sockets.TcpEntry} (used : e.state ≠ .Free)
include law used

private theorem loop_keeps (set : U32) (rows : Usize) : ∀ (t : TE) (count index : Usize) res,
    sockets.tcp.TcpSockets.add_loop tcp t count set rows index = ok res →
    ∀ entries, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref t = ok entries → entries[i]? = some e →
      ∃ final, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref res.2.1 = ok final ∧ final[i]? = some e := by
  intro t count index
  generalize distance : rows.val - index.val = n
  induction n using Nat.strong_induction_on generalizing t count index with
  | _ n ih =>
  subst n
  intro res run entries read here
  rw [sockets.tcp.TcpSockets.add_loop.eq_def] at run
  by_cases inRange : index < rows
  · rw [ite_eq_left inRange] at run
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index rows inRange
    have less : rows.val - next.val < rows.val - index.val := by
      change index.val < rows.val at inRange
      omega
    obtain ⟨_, back, again, borrowed, view⟩ := law t
    cases Library.ok_inj (again.symm.trans read)
    rw [borrowed, Std.bind_ok] at run
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
    cases at_ : entries[index]? with
    | none =>
      rw [at_] at run
      dsimp only at run
      rw [added, Std.bind_ok] at run
      exact ih _ less _ _ next rfl _ run _ (view _ (by simp [Slice.length])) (by rwa [slice_set_opt_none_getElem?])
    | some x =>
      have lent : (entries.set_opt index (some x))[i]? = some e := by
        by_cases same : i = index
        · subst same
          rw [slice_set_opt_some_getElem?_self _ _ _ (List.getElem?_eq_some_iff.mp
            ((slice_getElem?_eq_val entries i).symm.trans at_)).1]
          exact at_.symm.trans here
        · rwa [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm same)]
      rw [at_] at run
      dsimp only at run
      obtain ⟨free, isFree, run⟩ := Library.bind_ok_inv run
      cases free with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, added, Std.bind_ok] at run
        exact ih _ less _ _ next rfl _ run _ (view _ (by simp [Slice.length])) lent
      | true =>
        have apart : index ≠ i := by
          rintro rfl
          cases at_.symm.trans here
          cases state : e.state <;> simp [state] at isFree used
        simp only [↓reduceIte] at run
        split at run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
          have written {y} := (slice_set_opt_some_getElem?_ne entries index i y apart).trans here
          cases row with
          | none =>
            dsimp only at run
            rw [added, Std.bind_ok] at run
            exact ih _ less _ _ next rfl _ run _ (view _ (by simp [Slice.length])) written
          | some _ =>
            cases Library.ok_inj run
            exact ⟨_, view _ (by simp [Slice.length]), written⟩
        · rw [added, Std.bind_ok] at run
          exact ih _ less _ _ next rfl _ run _ (view _ (by simp [Slice.length])) lent
  · rw [ite_eq_right inRange] at run
    cases Library.ok_inj run
    exact ⟨entries, read, here⟩

/-- An entry that was not free is the same after `add_tcp`, whatever it answers. -/
theorem add_tcp_keeps_used {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {answer}
    (ran : sockets.SocketSet.add_tcp tcp udp ss = ok (answer, after)) {entries : Slice sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok entries) (here : entries[i]? = some e) :
    ∃ final, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.tcp.entries = ok final ∧ final[i]? = some e := by
  unfold sockets.SocketSet.add_tcp at ran
  obtain ⟨⟨_, _⟩, add, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  unfold sockets.tcp.TcpSockets.add at add
  obtain ⟨_, _, add⟩ := Library.bind_ok_inv add
  obtain ⟨⟨_, _, _⟩, loop, add⟩ := Library.bind_ok_inv add
  cases Library.ok_inj add
  exact loop_keeps law used _ _ _ _ _ _ loop _ read here

#print axioms add_tcp_keeps_used

end StackEffect
