import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollPublicReachedSettingsTable
import FictionetStack

/-! # A fact about the stored TCP settings, through naming and giving up a socket

`add_tcp` gives one free entry a new socket's settings. `remove_tcp` and
`release_tcp` leave the settings where they were. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open StackEffect.StorageSliceVec (TcpMemoryLaws)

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

private theorem names (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {at_ : Usize} {answer}
    (run : sockets.tcp.TcpSockets.name tcp a at_ = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.name at run
  obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
  obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
  cases here : entries[at_]? with
  | none =>
    rw [here] at run
    cases (Library.ok_pair_inj run).2
    exact frame.entry.none_written start lent rfl
  | some e =>
    rw [here] at run
    cases row with
    | none =>
      cases (Library.ok_pair_inj run).2
      exact frame.entry.kept_written start lent here rfl rfl
    | some _ =>
      obtain ⟨generation, grown, run⟩ := Library.bind_ok_inv run
      obtain ⟨tag, tagged, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      have nonzero : tag ≠ 0#u64 := tag_of_ne_zero tagged fun zero => by
        have sum := Library.add_val grown
        rw [zero] at sum
        exact absurd sum (Nat.succ_ne_zero _).symm
      exact frame.same (frame.written start lent fun _ eq => .inl
        (by cases eq; exact ⟨by rw [sockets.TcpEntry.EMPTY], nonzero, by rw [sockets.TcpEntry.EMPTY]⟩)) rfl

theorem add_tcp (frame : TcpSettingsFrame tcp I)
    (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (memory : TcpMemoryLaws tcp)
    {ss after : Socks} {answer} {buffers} (run : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) (start : I ss.tcp) :
    I after.tcp := by
  obtain ⟨_, found, mid, looked, last⟩ := StackEffect.tcpSockets_add_ran (StackEffect.add_tcp_iff.mp run).1
  have larger {more larger} (gives : tcp.AT_OPEN = ok true) (grew : sockets.tcp.TcpSockets.grow tcp ss.tcp = ok (more, larger)) : I larger :=
    frame.grown start (StackEffect.tcpSockets_grown laws.rows memory gives grew)
  have held : I mid := by
    cases looked with
    | kept => exact start
    | free => exact frame.same start rfl
    | full gives _ _ grew => exact larger gives grew
    | made gives _ _ grew => exact frame.same (larger gives grew) rfl
  cases found with
  | none => rw [last.2]; exact held
  | some _ => exact frame.names last held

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
    cases Library.ok_inj run; exact frame.none_written start lent rfl
  | some e =>
    rw [here] at run
    simp only [lift, Std.bind_ok, sockets.tcp.TcpSockets.mark_input] at run
    cases Library.ok_inj run; exact frame.kept_written start lent here rfl rfl

private theorem free_if_settled (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot : Usize}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp a slot = ok b) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.free_if_settled at run
  obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
  have first := frame.polled.pull_reports pull start
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, rfl⟩ := StackEffect.tcpSockets_settle_iff.mp settle
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
    cases here : entries[slot]? with
    | none => rw [here] at run; cases Library.ok_inj run; exact frame.none_written first lent rfl
    | some e => rw [here] at run; cases Library.ok_inj run; exact frame.kept_written first lent here rfl rfl
  · cases Library.ok_inj run; exact frame.same first rfl

private theorem remove (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot : Usize}
    (run : sockets.tcp.TcpSockets.remove tcp a slot = ok b) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.remove at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  pop run
  obtain ⟨_, left, run⟩ := Library.bind_ok_inv run
  exact frame.free_if_settled run (frame.leave left (frame.same start rfl))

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
        cases (Library.ok_pair_inj called).1; exact frame.same start rfl
    split at released
    · exact frame.leave released (frame.same first rfl)
    · exact frame.remove released first

end TcpEntryFrame

#print axioms TcpSettingsFrame.add_tcp
#print axioms TcpEntryFrame.remove_tcp
#print axioms TcpEntryFrame.release_tcp

end StackGlue.Poll
