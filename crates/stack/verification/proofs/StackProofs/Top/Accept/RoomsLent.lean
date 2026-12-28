import StackProofs.Acceptance.Tells
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.ProgramOfFrame
import StackProofs.Top.Accept.Put
import StackProofs.Top.Accept.TcpAdded
import StackProofs.Top.Accept.TcpRoomKept
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollPublicTcpSplitSendExpiry

/-! # A room in the ledger is lent in the code

`RoomsLent`: where the ledger has octets in the room of a socket, the program holds the socket, and the code has lent it
that room still (`TcpRoomStands`), with the same octets in it: its connection takes data and has the space free. So
`send_room` is refused only where the ledger has no octets.

`RoomsLent.step`: every call keeps it, given the ledger after the call.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {g told : Program} {r more : Records}
  {h : sockets.TcpHandle}

def RoomsLent (state : p.State) (g : Program) : Prop :=
  ∀ h, g.room h ≠ [] → h ∈ g.tcps ∧
    ∃ loan : TcpRoomLoan, loan.handle = h ∧ loan.written.val = g.room h ∧
      TcpRoomStands p.tcp p.storage.tcpLayer loan state.sockets.tcp

private theorem Relisted.room {calls : List UserCall} {row : sockets.TcpHandle} {listener : sockets.listener.Listening}
    (relisted : Relisted calls g told r row listener) (some_ : told.room h ≠ []) :
    told.room h = g.room h ∧ (h ∈ g.tcps → h ∈ told.tcps) := by
  obtain ⟨_, nm, -, -, rfl, -⟩ := relisted
  have := read_of_put (x := h) (show (g.opened row nm (some listener.local)).room = put g.room row [] from rfl)
  grind [Program.opened]

private theorem NextRow.room {calls : List UserCall} {listener kept : sockets.listener.Listening}
    (next : NextRow calls g told s r listener kept) (some_ : told.room h ≠ []) :
    told.room h = g.room h ∧ (h ∈ g.tcps → h ∈ told.tcps) := by
  rcases next with ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, relisted⟩
  · exact ⟨rfl, id⟩
  · exact (relisted.room some_).imp_right fun held mem => held (List.mem_cons_of_mem _ mem)

/-- Octets in a room after a call are those that were there before, and the socket is still held, or `send_room`
lent the room. -/
private theorem Tells.room {step : Step} (tells : Tells o s r more g told step) (some_ : told.room h ≠ []) :
    (told.room h = g.room h ∧ (h ∈ g.tcps → h ∈ told.tcps)) ∨ ∃ written, step.call = .tcpRoom h (.Ok written) := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize step.call = call at tcp udp interface ⊢
  cases call <;> (try exact .inl (interface rfl ▸ ⟨rfl, id⟩))
  case tcpAccept listener answer _ =>
    rcases answer with (_ | _) | _
    · obtain ⟨-, -, next⟩ := tcp
      generalize listener.row = held at next
      cases held with
      | none => exact .inl (next.room some_)
      | some _ =>
        rcases next.2 with ⟨-, rfl, -⟩ | relisted
        · exact .inl ⟨rfl, id⟩
        · exact .inl (relisted.room some_)
    · exact .inl (tcp.2.2.2.1.room some_)
    · exact .inl (tcp.2.1 ▸ ⟨rfl, id⟩)
  all_goals
    rename_i answer
    have := @read_of_put _ _ g.room told.room (x := h)
    cases answer <;> dsimp only [TellsTcp, TellsUdp] at tcp udp <;>
      grind [Program.opened, Program.withoutTcp, Program.ending, Program.withoutUdp]

/-- A room that is over has no octets in a ledger that is true of the state. -/
private theorem ProgramOf.not_over (program : ProgramOf o s after g r) {loan : TcpRoomLoan}
    (held : loan.handle ∈ g.tcps) (some_ : g.room loan.handle ≠ [])
    (over : TcpRoomOver p.tcp loan after.sockets.tcp) : False := by
  obtain ⟨_, minted, -, -⟩ := (program.tcps _).mp held
  refine some_ (List.eq_nil_of_length_eq_zero ?_)
  cases over with
  | refused row => exact (program.tcp_not_refused held row).elim
  | noRoom selected none_ =>
    rw [(program.tcp _ _ (tcpNamed_of_selected minted selected)).room, none_]
    exact ite_self 0
  | pollEnded selected kept next =>
    rw [(program.tcp _ _ (tcpNamed_of_selected minted selected)).room, kept, next,
      ite_eq_right (u64_next_ne loan.epoch).symm]

/-- The room a `send_room` gave stands after it. -/
private theorem room_given {m : PublicModel p} (reached : PublicReached p before m) (call : PublicCall p before after)
    {written : List U8} (is : shownBy call = .tcpRoom h (.Ok written)) :
    ∃ loan : TcpRoomLoan, loan.handle = h ∧ loan.written.val = written ∧
      TcpRoomStands p.tcp p.storage.tcpLayer loan after.sockets.tcp := by
  cases call with
  | tcpSendRoom _ _ answer _ written ran length =>
    rw [StackEffect.tcp_view_send_room] at ran
    cases answer with
    | Err _ => cases is
    | Ok first =>
      cases is
      have gave := TcpSendRoomCall.of_run p.storage.tcpEntries (written := written) ran
      obtain ⟨loan, named, octets, -, stands, -⟩ := gave.gives p.storage.tcpLayer
        (fun _ _ place => (open_resolution_rows_ringWf reached.tcp.1 place).1) (length first rfl)
      exact ⟨loan, named, congrArg (·.val) octets, stands⟩
  | _ => cases is

/-- **Every call keeps it**, where the ledger after the call is true of the state after it. -/
theorem RoomsLent.step {step : Step} {r' : Records} {tcpNow : Nat} (lent : RoomsLent before g) {m : PublicModel p}
    (reached : PublicReached p before m) (program : ProgramOf o s before g r) {call : PublicCall p before after}
    (shown : StepOf call step) (tells : Tells o s r' more g told step)
    (kept : ProgramOf o s after (told.after o s step r' more tcpNow) r') :
    RoomsLent after (told.after o s step r' more tcpNow) := by
  intro h some_
  have rooms : (told.after o s step r' more tcpNow).room = (fun _ => []) ∨
      (told.after o s step r' more tcpNow).room = told.room := ite_eq_or_eq _ _ _
  have same : (told.after o s step r' more tcpNow).room h = told.room h :=
    congrFun (rooms.resolve_left fun none_ => some_ (congrFun none_ h)) h
  have told_ : told.room h ≠ [] := same ▸ some_
  rw [same]
  by_cases gave : ∃ written, step.call = .tcpRoom h (.Ok written)
  · obtain ⟨written, is⟩ := gave
    have said := tells.1
    rw [is] at said
    obtain ⟨-, -, -, ⟨nm, has, -⟩, rfl⟩ := said
    simp only [put_here]
    refine ⟨?_, room_given reached call (shown.said.symm.trans is)⟩
    by_contra unheld
    exact nomatch (program.unheld h unheld).symm.trans has
  · obtain ⟨had, still⟩ := (tells.room told_).resolve_right gave
    obtain ⟨held, loan, rfl, octets, stands⟩ := lent h (had ▸ told_)
    exact ⟨still held, loan, rfl, octets.trans had.symm,
      (TcpRoomStands.kept_or_over stands call (fun written is => gave ⟨written, shown.said.trans is⟩)
      fun named next add => ((TcpTableOf.added program add).2.1 _ held).symm).resolve_right
        (kept.not_over (still held) some_)⟩

#print axioms RoomsLent.step

end StackAccept
