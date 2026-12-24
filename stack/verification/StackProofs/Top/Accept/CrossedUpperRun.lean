import StackProofs.Top.Accept.CrossedUpper
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # `Crossed.upper` of the whole-stack statement at every state of every trace

The clause (Acceptance/Rules.lean): what IP handed up is what TCP and UDP took, TCP the datagrams of
protocol 6 and UDP those of 17. Here it is said of the running stack: for a network the public
constructor made and every trace of public calls from it, every state of the trace is reached at a
model, and for every model it is reached at, the records of that model (`RecordsOf`, whatever number
of the constructor's Link events is left out) have the clause.

Nothing is chosen: the clause is asked of every model and every records of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The clause, of the records `r`. -/
def UpperCrossed (r : Records) : Prop :=
  ∃ H, LinkedRecords (unlesson isLesson isLessonAnswer r.ipEvents) H ∧
    Merge byProtocol 6#u8 17#u8 H r.tcpEvents (passedIn r.udpLog)

/-- `UpperCrossed` is the text of the clause: the field of `Crossed` has this type. -/
theorem Crossed.upperCrossed {o : Offsets} {s : Settings} {r : Records} (crossed : Crossed o s r) :
    UpperCrossed r := crossed.upper

/-- Every device type at `(iface, sockets)` is reached at a model, and the records of every model it
is reached at have the clause. -/
def UpperAt (iface : p.Iface) (sockets : p.Sockets) : Prop :=
  ∀ {D : Type} (driver : device.Device D) (dev : D),
    (∃ m, PublicReached (p.on driver) ⟨iface, dev, sockets⟩ m) ∧
      ∀ (m : PublicModel (p.on driver)) (n : Nat) (r : Records),
        PublicReached (p.on driver) ⟨iface, dev, sockets⟩ m → RecordsOf n m r → UpperCrossed r

/-- `UpperAt` before every call of the program trace and after its last. -/
def UpperFrom : {iface last : p.Iface} → {sockets final : p.Sockets} →
    ProgramTrace p iface sockets last final → Prop
  | iface, _, sockets, _, .nil _ _ => UpperAt iface sockets
  | iface, _, sockets, _, .cons _ _ rest => UpperAt iface sockets ∧ UpperFrom rest

theorem upper_from {iface last : p.Iface} {sockets final : p.Sockets}
    (calls : ProgramTrace p iface sockets last final) {dev : p.D} {m : PublicModel p}
    (reached : PublicReached p ⟨iface, dev, sockets⟩ m) (table : PublicTcpTableKept p sockets.tcp) :
    UpperFrom calls :=
  ProgramTrace.along (p := p) (Inv := fun _ _ _ (_ : Unit) => True) (Goal := fun calls _ _ => UpperFrom calls)
    (fun reached _ _ => fun driver dev' =>
      ⟨⟨modelOn _ driver, reached_on reached driver dev'⟩, fun _ _ _ at_ records => crossed_upper at_ records⟩)
    (fun {iface _ _ sockets _ _ _ _ _ _ call _ _ _} reached table _ ih => by
      obtain ⟨next, seen, -, there⟩ := public_call_steps call reached
      exact ⟨fun driver dev' =>
        ⟨⟨modelOn (modelBack _) driver, reached_between reached driver dev'⟩,
          fun _ _ _ at_ records => crossed_upper at_ records⟩,
        ih (a' := ()) there (reached.tcpTableKept table call) trivial⟩)
    calls (a := ()) reached table trivial

/-- **`Crossed.upper` for the running stack.** A network the public constructor made, any program
trace of public calls from it: at every state of the trace, what IP handed up is what TCP and UDP
took. -/
theorem crossed_upper_run {initial : p.State} (start : PublicNetStart p initial) {last : p.Iface}
    {final : p.Sockets} (calls : ProgramTrace p initial.ifaceState initial.sockets last final) :
    UpperFrom calls := by
  obtain ⟨m, -, reached⟩ := public_net_constructed_reached start
  exact upper_from calls reached (start.tcpTableKept reached)

#print axioms crossed_upper_run

end StackAccept
