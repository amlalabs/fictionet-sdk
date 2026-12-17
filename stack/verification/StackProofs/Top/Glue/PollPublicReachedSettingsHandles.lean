import StackProofs.Top.Glue.PollPublicReachedSettingsNamed

/-! # The handle `add_tcp` gives has a tag other than 0

A `TcpHandle` has no public constructor. `add_tcp` gives one, and `tcp_at` gives
the one of a row in use (`PollPublicReachedSettingsTags`). This says nothing of
whether the handle still selects a socket later. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The handle `add_tcp` gives has a tag other than 0. -/
theorem add_tcp_handle_tagged {ss after : Socks} {handle : sockets.TcpHandle}
    (ran : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok handle, after)) : handle.tag ≠ 0#u64 := by
  have loop : ∀ (t : TE) (count index : Usize) set rows res,
      sockets.tcp.TcpSockets.add_loop tcp t count set rows index = ok res →
      ∀ handle, res.1 = .Ok handle → handle.tag ≠ 0#u64 := by
    intro t count index set rows
    revert t count index
    apply sockets.tcp.TcpSockets.add_loop.fixpoint_induct tcp set rows
      (motive := fun loop => ∀ t count index res, loop t count index = ok res →
        ∀ handle, res.1 = .Ok handle → handle.tag ≠ 0#u64)
    · exact Loop.answers_admissible3 _
    · intro loop ih t count index res run handle named
      dsimp only at run
      split at run
      · obtain ⟨⟨entries, back⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
        split at run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact ih _ _ _ _ run handle named
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · split at run
            · obtain ⟨generation, grown, run⟩ := Library.bind_ok_inv run
              obtain ⟨tag, tagged, run⟩ := Library.bind_ok_inv run
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
              cases row with
              | none =>
                obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
                exact ih _ _ _ _ run handle named
              | some row =>
                cases Library.ok_inj run
                cases named
                refine tag_of_ne_zero tagged fun zero => ?_
                have sum := Library.add_val grown
                rw [zero] at sum
                exact absurd sum (Nat.succ_ne_zero _).symm
            · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              exact ih _ _ _ _ run handle named
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            exact ih _ _ _ _ run handle named
      · cases Library.ok_inj run; cases named
  unfold sockets.SocketSet.add_tcp at ran
  obtain ⟨⟨_, _⟩, add, ran⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj ran).1
  unfold sockets.tcp.TcpSockets.add at add
  obtain ⟨_, _, add⟩ := Library.bind_ok_inv add
  obtain ⟨⟨_, _, _⟩, found, add⟩ := Library.bind_ok_inv add
  cases (Library.ok_pair_inj add).1
  exact loop _ _ _ _ _ _ found handle rfl

#print axioms add_tcp_handle_tagged

end StackGlue.Poll
