import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Glue.PollNetTraceUdpTookAll
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # `RecordsHold.udpLeft` (row 20 of the whole-stack statement) at every state of every trace

The clause is `∀ b, .offered b ∉ ordinaryIn r.udpLog`: "UDP takes every packet". Here it is said of the
running stack: for a network the public constructor made and every trace of public calls from it, every
state of the trace is reached at a model, and for every model it is reached at, the records of that
model (`RecordsOf`, whatever number of the constructor's Link events is left out) have the clause.

Nothing is chosen: the ordinary items of the records are the model's own (`UdpItemsOf.ordinary_eq`),
and the model's have no such item at any reached state (`PublicReached.udpTookAll`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The clause for the records of a model the state is reached at. -/
theorem udpLeft_reached {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) : ∀ b, .offered b ∉ ordinaryIn r.udpLog := by
  intro b
  rw [records.udpLog.ordinary_eq]
  exact not_left_of_allTaken reached.udpTookAll b

/-- Every device type at `(iface, sockets)` is reached at a model, and the records of every model it
is reached at have the clause. -/
def UdpLeftAt (iface : p.Iface) (sockets : p.Sockets) : Prop :=
  ∀ {D : Type} (driver : device.Device D) (dev : D),
    (∃ m, PublicReached (p.on driver) ⟨iface, dev, sockets⟩ m) ∧
      ∀ (m : PublicModel (p.on driver)) (n : Nat) (r : Records),
        PublicReached (p.on driver) ⟨iface, dev, sockets⟩ m → RecordsOf n m r →
          ∀ b, .offered b ∉ ordinaryIn r.udpLog

/-- `UdpLeftAt` before every call of the program trace and after its last. -/
def UdpLeftFrom : {iface last : p.Iface} → {sockets final : p.Sockets} →
    ProgramTrace p iface sockets last final → Prop
  | iface, _, sockets, _, .nil _ _ => UdpLeftAt iface sockets
  | iface, _, sockets, _, .cons _ _ rest => UdpLeftAt iface sockets ∧ UdpLeftFrom rest

theorem udpLeft_from {iface last : p.Iface} {sockets final : p.Sockets}
    (calls : ProgramTrace p iface sockets last final) {dev : p.D} {m : PublicModel p}
    (reached : PublicReached p ⟨iface, dev, sockets⟩ m) (table : PublicTcpTableKept p sockets.tcp) :
    UdpLeftFrom calls :=
  ProgramTrace.along (p := p) (Inv := fun _ _ _ (_ : Unit) => True) (Goal := fun calls _ _ => UdpLeftFrom calls)
    (fun reached _ _ => fun driver dev' =>
      ⟨⟨modelOn _ driver, reached_on reached driver dev'⟩, fun _ _ _ at_ records => udpLeft_reached at_ records⟩)
    (fun {iface _ _ sockets _ _ _ _ _ _ call _ _ _} reached table _ ih => by
      obtain ⟨next, seen, -, there⟩ := public_call_steps call reached
      exact ⟨fun driver dev' =>
        ⟨⟨modelOn (modelBack _) driver, reached_between reached driver dev'⟩,
          fun _ _ _ at_ records => udpLeft_reached at_ records⟩,
        ih (a' := ()) there (reached.tcpTableKept table call) trivial⟩)
    calls (a := ()) reached table trivial

/-- **Row 20 for the running stack.** A network the public constructor made, any program trace of
public calls from it: at every state of the trace, UDP's record has no packet left alone. -/
theorem udpLeft_run {initial : p.State} (start : PublicNetStart p initial) {last : p.Iface}
    {final : p.Sockets} (calls : ProgramTrace p initial.ifaceState initial.sockets last final) :
    UdpLeftFrom calls := by
  obtain ⟨m, -, reached⟩ := public_net_constructed_reached start
  exact udpLeft_from calls reached (start.tcpTableKept reached)

#print axioms udpLeft_reached
#print axioms udpLeft_run

end StackAcceptJoin
