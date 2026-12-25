import StackProofs.Top.Glue.PollPublicReachedSettingsTable
import FictionetStack

/-! # A fact about the stored TCP settings, through naming and giving up a socket

`add_tcp` gives one free entry a new socket's settings. `remove_tcp` and
`release_tcp` leave the settings where they were. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

namespace TcpSettingsFrame

private theorem add_loop (frame : TcpSettingsFrame tcp I) (set : U32) (rows : Usize) (base : TcpSocks) :
    ∀ (t : TE) (count index : Usize) res,
      sockets.tcp.TcpSockets.add_loop tcp t count set rows index = ok res →
      I { base with entries := t } → I { base with entries := res.2.1 } := by
  apply sockets.tcp.TcpSockets.add_loop.fixpoint_induct tcp set rows
    (motive := fun loop => ∀ t count index res, loop t count index = ok res →
      I { base with entries := t } → I { base with entries := res.2.1 })
  · exact Loop.answers_admissible3 _
  · intro loop ih t count index res run start
    dsimp only at run
    split at run
    · obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
      cases here : entries[index]? with
      | none =>
        rw [here] at run
        dsimp only at run
        pop run
        exact ih _ _ _ _ run (frame.entry.none_written start lent ⟨rfl, rfl, rfl⟩)
      | some e =>
        rw [here] at run
        dsimp only at run
        have given : I { base with entries := back (entries.set_opt index (some e)) } :=
          frame.entry.kept_written start lent here ⟨rfl, rfl, rfl⟩ rfl
        pop run
        split at run
        · split at run
          · obtain ⟨generation, grown, run⟩ := Library.bind_ok_inv run
            obtain ⟨tag, tagged, run⟩ := Library.bind_ok_inv run
            pop run
            have nonzero : tag ≠ 0#u64 := tag_of_ne_zero tagged fun zero => by
              have sum := Library.add_val grown
              rw [zero] at sum
              exact absurd sum (Nat.succ_ne_zero _).symm
            obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
            cases row with
            | none =>
              dsimp only at run
              pop run
              exact ih _ _ _ _ run (frame.written (a := { base with entries := t }) start lent fun _ eq => .inl
                (by cases eq; exact ⟨by rw [sockets.TcpEntry.EMPTY], nonzero⟩))
            | some _ =>
              cases Library.ok_inj run
              exact frame.written (a := { base with entries := t }) start lent fun _ eq => .inl
                (by cases eq; exact ⟨by rw [sockets.TcpEntry.EMPTY], nonzero⟩)
          · pop run
            exact ih _ _ _ _ run given
        · pop run
          exact ih _ _ _ _ run given
    · cases Library.ok_inj run; exact start

theorem add_tcp (frame : TcpSettingsFrame tcp I) {ss after : Socks} {answer}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (answer, after)) (start : I ss.tcp) : I after.tcp := by
  unfold sockets.SocketSet.add_tcp at run
  obtain ⟨⟨_, _⟩, add, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  unfold sockets.tcp.TcpSockets.add at add
  pop add
  obtain ⟨⟨_, _, _⟩, loop, add⟩ := Library.bind_ok_inv add
  cases (Library.ok_pair_inj add).2
  exact frame.same (frame.add_loop _ _ ss.tcp _ _ _ _ loop start) ⟨rfl, rfl, rfl⟩

end TcpSettingsFrame

namespace TcpEntryFrame

private theorem leave (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot : Usize}
    (run : sockets.tcp.TcpSockets.leave tcp a slot = ok b) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.leave at run
  obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
  cases here : entries[slot]? with
  | none =>
    rw [here] at run
    simp only [lift, Std.bind_ok, sockets.tcp.TcpSockets.mark_input] at run
    cases Library.ok_inj run; exact frame.none_written start lent ⟨rfl, rfl, rfl⟩
  | some e =>
    rw [here] at run
    simp only [lift, Std.bind_ok, sockets.tcp.TcpSockets.mark_input] at run
    cases Library.ok_inj run; exact frame.kept_written start lent here ⟨rfl, rfl, rfl⟩ rfl

private theorem free_if_settled (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot : Usize}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp a slot = ok b) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.free_if_settled at run
  obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
  have first := frame.polled.pull_reports pull start
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
    cases here : entries[slot]? with
    | none => rw [here] at run; cases Library.ok_inj run; exact frame.none_written first lent ⟨rfl, rfl, rfl⟩
    | some e => rw [here] at run; cases Library.ok_inj run; exact frame.kept_written first lent here ⟨rfl, rfl, rfl⟩ rfl
  · cases Library.ok_inj run; exact frame.same first ⟨rfl, rfl, rfl⟩

private theorem remove (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot : Usize}
    (run : sockets.tcp.TcpSockets.remove tcp a slot = ok b) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.remove at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  pop run
  obtain ⟨_, left, run⟩ := Library.bind_ok_inv run
  exact frame.free_if_settled run (frame.leave left (frame.same start ⟨rfl, rfl, rfl⟩))

theorem remove_tcp (frame : TcpEntryFrame tcp I) {ss after : Socks} {handle answer}
    (run : sockets.SocketSet.remove_tcp tcp udp ss handle = ok (answer, after)) (start : I ss.tcp) : I after.tcp := by
  unfold sockets.SocketSet.remove_tcp at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    obtain ⟨_, rfl⟩ := run; exact start
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨_, removed, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact frame.remove removed start

theorem release_tcp (frame : TcpEntryFrame tcp I) {ss after : Socks} {handle answer}
    (run : sockets.SocketSet.release_tcp tcp udp ss handle = ok (answer, after)) (start : I ss.tcp) : I after.tcp := by
  unfold sockets.SocketSet.release_tcp at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    obtain ⟨_, rfl⟩ := run; exact start
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨_, released, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    unfold sockets.tcp.TcpSockets.release at released
    obtain ⟨o, _, released⟩ := Library.bind_ok_inv released
    obtain ⟨⟨mid, done⟩, called, released⟩ := Library.bind_ok_inv released
    simp only [uncurry_apply_pair] at released
    have first : I mid := by
      cases o with
      | none => cases (Library.ok_pair_inj called).1; exact start
      | some _ =>
        obtain ⟨⟨_, _⟩, _, called⟩ := Library.bind_ok_inv called
        simp only [uncurry_apply_pair] at called
        pop called
        cases (Library.ok_pair_inj called).1; exact frame.same start ⟨rfl, rfl, rfl⟩
    split at released
    · exact frame.leave released (frame.same first ⟨rfl, rfl, rfl⟩)
    · exact frame.remove released first

end TcpEntryFrame

#print axioms TcpSettingsFrame.add_tcp
#print axioms TcpEntryFrame.remove_tcp
#print axioms TcpEntryFrame.release_tcp

end StackGlue.Poll
