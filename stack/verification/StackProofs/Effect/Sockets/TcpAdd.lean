import FictionetStack.Groups.sockets_Full
import FictionetStack.Groups.sockets_SocketSet_add_tcp
import FictionetStack.Groups.sockets_TcpHandle
import FictionetStack.Groups.sockets_tcp_TcpSockets_add_loop
import FictionetStack.Groups.sockets_TcpEntry_EMPTY
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # The entries `add_tcp` writes, whatever it answers

`StackProofs.Effect.AddTcp` says which row a new handle names. An `add_tcp` that answers `Full` can have
written an entry too: a free one past the last row a handle can name. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

/-- The entries `add` writes on its walk: an entry given back as it was, or a free one that takes a
name. -/
inductive NamesGiven (tcp : sockets.TcpMemory TM TE B G C O) : TE → TE → Prop
  | over (t : TE) : NamesGiven tcp t t
  | passed {t last : TE} {es back} {i : Usize}
      (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut t = ok (es, back))
      (rest : NamesGiven tcp (back (es.set_opt i es[i]?)) last) : NamesGiven tcp t last
  | named {t last : TE} {es back} {i : Usize} {old new : sockets.TcpEntry}
      (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut t = ok (es, back))
      (here : es[i]? = some old) (free : old.state = .Free) (names : new.state = .Named)
      (unopened : new.opened = none)
      (rest : NamesGiven tcp (back (es.set_opt i (some new))) last) : NamesGiven tcp t last

private theorem add_loop_names {set : U32} {rows : Usize} : ∀ (t : TE) (count i : Usize) res,
    sockets.tcp.TcpSockets.add_loop tcp t count set rows i = ok res → NamesGiven tcp t res.2.1 := by
  apply sockets.tcp.TcpSockets.add_loop.fixpoint_induct tcp set rows
    (motive := fun loop => ∀ t count i res, loop t count i = ok res → NamesGiven tcp t res.2.1)
  · exact Loop.answers_admissible3 _
  · intro loop ih t count i res run
    dsimp only at run
    split at run
    · obtain ⟨⟨es, back⟩, lent, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
      cases here : es[i]? with
      | none =>
        rw [here] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact .passed (i := i) lent (by rw [here]; exact ih _ _ _ _ run)
      | some e =>
        rw [here] at run
        have passed {next : Usize} (run : loop (back (es.set_opt i (some e))) count next = ok res) :
            NamesGiven tcp t res.2.1 := .passed (i := i) lent (by rw [here]; exact ih _ _ _ _ run)
        cases state : e.state with
        | Named | Leaving =>
          simp only [state, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact passed run
        | Free =>
          simp only [state, Std.bind_ok, ↓reduceIte] at run
          split at run
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
            cases row with
            | none =>
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              exact .named lent here state rfl (by rw [sockets.TcpEntry.EMPTY]) (ih _ _ _ _ run)
            | some _ =>
              cases Library.ok_inj run; exact .named lent here state rfl (by rw [sockets.TcpEntry.EMPTY]) (.over _)
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            exact passed run
    · cases Library.ok_inj run; exact .over _

/-- `add_tcp` writes entries and the count of the TCP table, and nothing else. -/
theorem socketSet_add_tcp_names {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer : core.result.Result sockets.TcpHandle sockets.Full}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (answer, after)) :
    ∃ entries count, after = { ss with tcp := { ss.tcp with entries, count } } ∧
      NamesGiven tcp ss.tcp.entries entries := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run
  obtain ⟨⟨_, _⟩, add, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨_, _, add⟩ := Library.bind_ok_inv add
  obtain ⟨⟨_, _, _⟩, loop, add⟩ := Library.bind_ok_inv add
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj add
  exact ⟨_, _, rfl, add_loop_names _ _ _ _ loop⟩

end StackEffect
