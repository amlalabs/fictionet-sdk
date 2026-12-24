import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Glue.PollTcpTableRanConsume

/-! # The step law for `consume`, where it takes nothing

`KeepsProgram` for `consume` answering `Err`, and for a count of zero: the code makes no host call and leaves
the table as it was, and so does the ledger.

NOT PROVED here: `Ok ()` for a count that is not zero. TCP's record then has one RECEIVE more, and `over` and
`shown` of `ProgramOf` must be carried over it.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- A refused `consume`, and one of no octets, leaves the table and makes no host call. -/
private theorem consume_takes_nothing {table next : p.TcpTable} {handle : sockets.TcpHandle} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.RecvError}
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp table handle count = ok (answer, next))
    (nothing : answer ≠ .Ok () ∨ count = 0#usize) :
    next = table ∧ tcpConsumeCalls p.tcp table handle count = ok [] := by
  unfold sockets.tcp_data.TcpSockets.consume at ran
  obtain ⟨found, row, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨rfl, by simp only [tcpConsumeCalls, row, Std.bind_ok]⟩
  | Ok _ =>
    obtain ⟨_, looked, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨named, branch, ran⟩ := Library.bind_ok_inv ran
    cases named with
    | Break _ =>
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨rfl, by simp only [tcpConsumeCalls, row, looked, branch, Std.bind_ok]⟩
    | Continue _ =>
      dsimp only at ran
      split at ran
      next zero =>
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
        exact ⟨rfl, by simp only [tcpConsumeCalls, row, looked, branch, Std.bind_ok, eq_true zero, ↓reduceIte]⟩
      next some_ =>
        obtain ⟨⟨first, second⟩, readable, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        split at ran
        next over =>
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
          exact ⟨rfl, by simp only [tcpConsumeCalls, row, looked, branch, Std.bind_ok, eq_false some_, ↓reduceIte,
            readable, eq_true over]⟩
        next =>
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          exact (nothing.elim (· (Library.ok_pair_inj ran).1.symm) some_).elim

theorem keepsProgram_tcpConsume_nothing (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.RecvError) (next : p.TcpTable)
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next))
    (nothing : answer ≠ .Ok () ∨ count = 0#usize) :
    KeepsProgram o s (PublicCall.tcpConsume (p := p) (before := before) handle minted count answer next ran) := by
  obtain ⟨rfl, none_⟩ := consume_takes_nothing ran nothing
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call none_
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  have same : told = g := by
    cases answer with
    | Err _ => exact told_.2.1
    | Ok _ =>
      obtain rfl := nothing.resolve_left (· rfl)
      obtain ⟨_, _, _, _, _, _, is⟩ := told_
      rw [is]
      have : put g.shown handle ((g.shown handle).drop (0#usize : Usize).val) = g.shown := by
        funext h; unfold put; split <;> simp_all
      rw [this]
  replace same := same.symm
  subst same
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
    (by simp [Step.noPoll, said, shownBy]) onDevice.1 (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])
  exact program

#print axioms keepsProgram_tcpConsume_nothing

end StackAccept
