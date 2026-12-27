import StackProofs.Acceptance.Tells

/-! # Which call may end the connection of a dial and leave the dial in the ledger

Only a refused `connect`, `listen` or `accept` (`Tells.left_by_refused`): every other call that ends a connection takes
its dial from the ledger. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpHostCall TcpName)

set_option autoImplicit false

namespace StackAccept

/-- The call is a `connect`, `listen` or `accept` that was refused. -/
def OpenRefused : ProgramCall → Prop
  | .tcpListen _ _ (.Err _) | .tcpConnect _ _ _ (.Err _) | .tcpAccept _ (.Err _) _ => True
  | _ => False

/-- The user call ends the connection `nm`. -/
def EndsName (nm : TcpName) (c : UserCall) : Prop := c = .closed nm ∨ c = .aborted nm ∨ c = .released nm

variable {g told : Program} {r : Records} {calls : List UserCall} {c : UserCall} {nm : TcpName}

/-- Beside its OPEN, an open that was answered with a name ends only the connection the handle had. -/
private theorem OpensOnce.ends {old : Option TcpName} {call : TcpHostCall} {new : TcpName}
    (once : OpensOnce calls old call new) (asked : c ∈ calls) (ends : EndsName nm c) : old = some nm := by
  obtain ⟨_, _, rfl, around⟩ := once
  have around := around c
  unfold EndsName at ends
  grind [AroundOpen]

private theorem Relisted.ends {row : sockets.TcpHandle} {listener : sockets.listener.Listening}
    (relisted : Relisted calls g told r row listener) (asked : c ∈ calls) (ends : EndsName nm c) :
    ∀ d ∈ told.dials, d.nm ≠ nm := by
  obtain ⟨_, _, once, -, rfl, -⟩ := relisted
  have := once.ends asked ends
  grind [Program.opened]

private theorem Refusals.ends (refused : Refusals calls) (asked : c ∈ calls) (ends : EndsName nm c) : False := by
  obtain ⟨_, _, rfl⟩ := refused c asked
  rcases ends with is | is | is <;> cases is

private theorem Ends.ends {o : Offsets} {s : Settings} {old : Option TcpName} (made : Ends o s r calls old .aborted)
    (asked : c ∈ calls) (ends : EndsName nm c) : old = some nm := by
  cases old with
  | none => exact (Refusals.ends made asked ends).elim
  | some n =>
    rcases made with rfl | ⟨refused, -⟩
    · obtain rfl := List.mem_singleton.mp asked
      rcases ends with is | is | is <;> cases is
      rfl
    · exact (refused.ends asked ends).elim

private theorem NextRow.ends {s : Settings} {listener kept : sockets.listener.Listening}
    (next : NextRow calls g told s r listener kept) (asked : c ∈ calls) (ends : EndsName nm c) :
    ∀ d ∈ told.dials, d.nm ≠ nm := by
  rcases next with ⟨-, refused, -⟩ | ⟨_, -, -, -, relisted⟩
  · exact (refused.ends asked ends).elim
  · exact relisted.ends asked ends

theorem Tells.left_by_refused {o : Offsets} {s : Settings} {more : Records} {step : Step}
    (tells : Tells o s r more g told step)
    (fresh : ∀ call nm h, .opened call nm ∈ userCalls more.tcpEvents → g.nm h ≠ some nm) {d : Dial}
    (dialled : d ∈ told.dials) (asked : c ∈ userCalls more.tcpEvents) (ends : EndsName d.nm c) :
    d ∈ g.dials ∧ OpenRefused step.call := by
  obtain ⟨tt, -, -⟩ := tells
  generalize step.call = call at tt ⊢
  generalize userCalls more.tcpEvents = calls at *
  cases call <;> try exact (List.ne_nil_of_mem asked tt).elim
  case tcpAccept listener answer kept =>
    rcases answer with (_ | _) | _ <;> grind [TellsTcp, → NextRow.ends, → Relisted.ends, OpenRefused]
  case tcpClose h answer => cases answer <;> grind [TellsTcp, EndsName, → Refusals.ends, Program.ending]
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp] at tt
      grind [Program.opened, Program.withoutTcp, Program.ending, OpensOnce, → OpensOnce.ends, → Refusals.ends,
        → Ends.ends, EndsName, SendsOf, ReceivesOf, OpenRefused]

#print axioms Tells.left_by_refused

end StackAccept
