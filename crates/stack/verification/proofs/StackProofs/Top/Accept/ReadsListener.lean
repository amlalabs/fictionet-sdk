import StackProofs.Top.Accept.ReadsTcpStatus
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Glue.PollPublicListenerStatus
import StackProofs.Top.Glue.PollReturnsTcpReads

/-! # The options and the status of a listener

Two arms of `ReadsTrue`: `listenerOptions`, and `listenerStatus`, which goes along the listener's sockets as
`listener_status` does (`ListenerStatusRun`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll ListenerStatusOf

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat} {s : Settings} {g : Program} {r : Records}
  {o : Offsets} {listener : sockets.listener.Listening} {h : sockets.TcpHandle} {row : Usize}

theorem readsTrue_listenerOptions (program : ProgramOf o s before g r) (minted : ListenerMinted listener)
    {answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle}
    (ran : sockets.listener.TcpSockets.listener_options p.tcp before.sockets.tcp listener = ok answer) (r' : Records)
    (step : Step) : ReadsTrue o s r' g step (.listenerOptions listener answer) := by
  obtain ⟨rfl, found⟩ | ⟨rfl, h, first, at_⟩ := listener_options_run ran
  · refine ⟨rfl, fun h first => ?_⟩
    obtain ⟨_, at_⟩ := found h first
    obtain ⟨_, _, -, -, held, -⟩ := program.tcp_row (minted.first h first) at_
    exact held
  · exact ⟨h, first, fun held => program.tcp_not_refused held at_⟩

/-- The socket behind one at its listener is the one its entry names. -/
theorem ProgramOf.next_of (program : ProgramOf o s before g r) (minted : h.tag ≠ 0#u64)
    (at_ : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp h = ok (.Ok row)) :
    sockets.tcp_calls.TcpSockets.next_of p.tcp before.sockets.tcp h = ok (g.follows h) := by
  obtain ⟨_, e, read, here, named⟩ := tcpNamed_of_row minted at_
  exact (tcp_next_of at_ read here).trans (congrArg ok (program.tcp h e named).follows)

/-- The state `state_at` gives the row of a socket is the state of its connection. -/
theorem StandsWith.state_now (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    {state : sockets.tcp.State} (at_ : StackGlue.Poll.StandsAt p.tcp before.sockets.tcp h row state) :
    h ∈ g.tcps ∧ TcpStateNow codeOffsets s r g h state := by
  obtain ⟨_, _, -, -, held, -⟩ := stands.program.tcp_row minted at_.row
  obtain ⟨answer, ran⟩ := stands.reached.tcpStatus_returns h minted
  cases answer with
  | Err _ => cases Library.ok_inj ((tcpSockets_status_err_spec ran).symm.trans at_.row)
  | Ok status =>
    obtain rfl := Library.ok_inj (at_.state.symm.trans (tcp_status_state at_.row ran))
    exact ⟨held, (tcpStatusOf stands minted (stands.memory_known h held) ran).state⟩

/-- From a socket of the list on: `passed` are those before it, and none of them can take a client. -/
private theorem listenerStatus_along (stands : StandsWith codeOffsets s n before m g r) {first : sockets.TcpHandle}
    (is : listener.first = some first) (firstMinted : first.tag ≠ 0#u64) {here : Option sockets.TcpHandle}
    {left : Usize} {answer} (step : Step) (run : ListenerStatusRun p.tcp before.sockets.tcp first here left answer) :
    ∀ passed : List sockets.TcpHandle, g.socketsOf listener = passed ++ g.socketsFrom here left.val →
      (∀ k ∈ passed, NoClientFor codeOffsets s r g k) → (∀ h, here = some h → h.tag ≠ 0#u64) →
      ListenerStatusOf codeOffsets s r g listener answer := by
  have shown : ∀ {h status}, h.tag ≠ 0#u64 →
      sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok status) →
      h ∈ g.tcps ∧ TcpStatusOf codeOffsets s r g h status :=
    fun minted ran => readsTrue_tcpStatus stands minted ran step
  have ended : ∀ {here} {left : Usize}, left = 0#usize ∨ here = none → g.socketsFrom here left.val = [] := by
    rintro here left (rfl | rfl)
    · rfl
    · cases left.val <;> rfl
  induction run with
  | first over ran =>
    intro passed all none_ _
    obtain ⟨held, status⟩ := shown firstMinted ran
    exact ⟨first, held, status, .inr ⟨is, by rw [all, ended over, List.append_nil]; exact none_⟩⟩
  | firstStale over ran =>
    intro passed all none_ _
    exact ⟨first, fun held => stands.program.tcp_not_refused held (tcpSockets_status_err_spec ran),
      .inr ⟨is, by rw [all, ended over, List.append_nil]; exact none_⟩⟩
  | @stale h _ some_ row =>
    intro passed all none_ _
    obtain ⟨less, one⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'
    exact ⟨h, fun held => stands.program.tcp_not_refused held row, .inl ⟨passed, _, by rw [all, one]; rfl, none_⟩⟩
  | @takes h _ status some_ takes ran =>
    intro passed all none_ minted
    obtain ⟨less, one⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'
    obtain ⟨held, is⟩ := shown (minted h rfl) ran
    exact ⟨h, held, is, .inl ⟨passed, _, by rw [all, one]; rfl, takes, none_⟩⟩
  | @passes h _ less row state next _ one at_ other follows _ ih =>
    intro passed all none_ minted
    obtain ⟨held, now⟩ := stands.state_now (minted h rfl) at_
    obtain rfl := Library.ok_inj (follows.symm.trans (stands.program.next_of (minted h rfl) at_.row))
    refine ih (passed ++ [h]) ?_ ?_ fun k is => stands.table.tagged.next_of (is ▸ follows)
    · rw [all, one, Program.socketsFrom, Option.elim_some, ite_eq_left held, List.append_cons]
    · intro k at_
      rcases List.mem_append.mp at_ with at_ | at_
      · exact none_ k at_
      · exact List.mem_singleton.mp at_ ▸ ⟨held, state, now, other⟩

theorem readsTrue_listenerStatus (stands : StandsWith codeOffsets s n before m g r) (minted : ListenerMinted listener)
    {answer : core.result.Result (Option sockets.tcp.TcpStatus) sockets.InvalidHandle}
    (ran : sockets.listener.TcpSockets.listener_status p.tcp before.sockets.tcp listener = ok answer) (step : Step) :
    ReadsTrue codeOffsets s r g step (.listenerStatus listener answer) := by
  unfold sockets.listener.TcpSockets.listener_status at ran
  cases first : listener.first with
  | none =>
    rw [first] at ran
    cases Library.ok_inj ran
    exact first
  | some h =>
    simp only [first] at ran
    exact listenerStatus_along stands first (minted.first h first) step (listener_status_run ran) []
      (by rw [Program.socketsOf, first]; rfl) nofun fun k is => minted.first k (first.trans is)

end StackAccept
