import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.ProgramOfFrame
import StackProofs.Top.Accept.TcpAdded
import StackProofs.Top.Accept.TcpRoomKept
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollPublicTcpSplitSendExpiry

/-! # A room in the ledger is lent in the code

`RoomsLent`: where the ledger has octets in the room of a socket, the program holds the socket, and the code has lent it
that room still (`TcpRoomStands`): its connection takes data and has the space free. So `send_room` is refused only
where the ledger has no octets.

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
    ∃ loan : TcpRoomLoan, loan.handle = h ∧ TcpRoomStands p.tcp p.storage.tcpLayer loan state.sockets.tcp

/-- An OPEN leaves no octets in the room of its socket, and the other rooms as they were. -/
private theorem room_of_opened {row : sockets.TcpHandle} {nm : fictionet_interface_streams.tcp.TcpName}
    {listens : Option sockets.ListenEndpoint} (some_ : (g.opened row nm listens).room h ≠ []) : g.room h ≠ [] := by
  simp only [Program.opened, put] at some_
  grind

private theorem Relisted.room {calls : List UserCall} {row : sockets.TcpHandle} {listener : sockets.listener.Listening}
    (relisted : Relisted calls g told r row listener) (some_ : told.room h ≠ []) :
    g.room h ≠ [] ∧ (h ∈ g.tcps → h ∈ told.tcps) := by
  obtain ⟨_, _, -, -, rfl, -⟩ := relisted
  exact ⟨room_of_opened some_, id⟩

private theorem NextRow.room {calls : List UserCall} {listener kept : sockets.listener.Listening}
    (next : NextRow calls g told s r listener kept) (some_ : told.room h ≠ []) :
    g.room h ≠ [] ∧ (h ∈ g.tcps → h ∈ told.tcps) := by
  rcases next with ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, relisted⟩
  · exact ⟨some_, id⟩
  · exact (relisted.room some_).imp_right fun held mem => held (List.mem_cons_of_mem _ mem)

/-- Octets in a room after a call were there before, and the socket is still held, or `send_room` lent the room. -/
private theorem Tells.room {step : Step} (tells : Tells o s r more g told step) (some_ : told.room h ≠ []) :
    (g.room h ≠ [] ∧ (h ∈ g.tcps → h ∈ told.tcps)) ∨ ∃ written, step.call = .tcpRoom h (.Ok written) := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize step.call = call at tcp udp interface ⊢
  cases call <;> (try exact .inl (interface rfl ▸ ⟨some_, id⟩))
  case tcpListen _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, -, -, rfl, -⟩ := tcp
      exact .inl ⟨room_of_opened some_, id⟩
    · exact .inl (tcp.2.2 ▸ ⟨some_, id⟩)
  case tcpConnect _ _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, _, _, -, -, -, rfl, -⟩ := tcp
      exact .inl ⟨room_of_opened (listens := none) some_, id⟩
    · exact .inl (tcp.2.1 ▸ ⟨some_, id⟩)
  case tcpAccept listener answer _ =>
    rcases answer with (_ | _) | _
    · obtain ⟨-, -, next⟩ := tcp
      generalize listener.row = held at next
      cases held with
      | none => exact .inl (next.room some_)
      | some _ =>
        rcases next.2 with ⟨-, rfl, -⟩ | relisted
        · exact .inl ⟨some_, id⟩
        · exact .inl (relisted.room some_)
    · exact .inl (tcp.2.2.2.1.room some_)
    · exact .inl (tcp.2.1 ▸ ⟨some_, id⟩)
  all_goals simp only [TellsTcp, TellsUdp] at tcp udp
  all_goals grind [Program.withoutTcp, Program.withoutUdp, Program.ending, put]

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
    ∃ loan : TcpRoomLoan, loan.handle = h ∧ TcpRoomStands p.tcp p.storage.tcpLayer loan after.sockets.tcp := by
  cases call with
  | tcpSendRoom _ _ answer _ written ran length =>
    cases answer with
    | Err _ => cases is
    | Ok first =>
      cases is
      have gave := TcpSendRoomCall.of_run p.storage.tcpEntries (written := written) ran
      obtain ⟨loan, named, -, -, stands, -⟩ := gave.gives p.storage.tcpLayer
        (fun _ _ place => (open_resolution_rows_ringWf reached.tcp place).1) (length first rfl)
      exact ⟨loan, named, stands⟩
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
  have told_ : told.room h ≠ [] := by
    rcases rooms with none_ | same
    · exact (some_ (congrFun none_ h)).elim
    · exact same ▸ some_
  by_cases gave : ∃ written, step.call = .tcpRoom h (.Ok written)
  · obtain ⟨written, is⟩ := gave
    have said := tells.1
    rw [is] at said
    obtain ⟨-, -, -, ⟨nm, has, -⟩, rfl⟩ := said
    refine ⟨?_, room_given reached call (shown.said.symm.trans is)⟩
    by_contra unheld
    exact nomatch (program.unheld h unheld).symm.trans has
  · obtain ⟨had, still⟩ := (tells.room told_).resolve_right gave
    obtain ⟨held, loan, rfl, stands⟩ := lent h had
    exact ⟨still held, loan, rfl, (stands.kept_or_over call (fun written is => gave ⟨written, shown.said.trans is⟩)
      fun named next add => ((TcpTableOf.added program add).2.1 _ held).symm).resolve_right
        (kept.not_over (still held) some_)⟩

#print axioms RoomsLent.step

end StackAccept
