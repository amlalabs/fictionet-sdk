import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Glue.PollAsksBoundCall
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # `CallShows.asked` (row 29 of the whole-stack statement) at every call of every trace

A frame the device refused is no longer than the link carries. Here it is said of the running stack,
on bare IP and on Ethernet: for a network the public constructor made, at every call of every trace
of public calls, for every step of the native run of that call (`RunStepOf`). The device is any. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- `CallShows.asked` at every call of the program trace. -/
def AskedAlong (s : Settings) :
    {iface last : p.Iface} → {sockets final : p.Sockets} → ProgramTrace p iface sockets last final → Prop
  | _, _, _, _, .nil _ _ => True
  | _, _, _, _, .cons _ call rest =>
    (∀ step, RunStepOf call step → ∀ len ∈ step.refused, len ≤ max (linkHeader s.medium + s.mtu.val) 60) ∧
      AskedAlong s rest

/-- One call, from a reached state. -/
theorem asked {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {call : PublicCall p before after} {step : Step} (shown : RunStepOf call step) :
    ∀ len ∈ step.refused, len ≤ max (linkHeader m.base.medium + m.base.mtu.val) 60 := by
  obtain ⟨_, _, order, native, _, _, refused⟩ := shown.run
  intro len here
  rw [refused] at here
  obtain ⟨call, made, is_⟩ := List.mem_filterMap.mp here
  cases call with
  | noRoom now len =>
    cases is_
    have most := (order.asked reached).noRoom native made
    refine most.trans ?_
    unfold PublicBase.frameMost
    cases m.base.medium with
    | Ip => simp only [linkHeader]; omega
    | Ethernet => simp only [linkHeader, _root_.Link.Calls.linkMaxFrameFor]; omega
  | _ => cases is_

theorem asked_from (s : Settings) {iface last : p.Iface} {sockets final : p.Sockets}
    (calls : ProgramTrace p iface sockets last final) {dev : p.D} {m : PublicModel p}
    (reached : PublicReached p ⟨iface, dev, sockets⟩ m) (table : PublicTcpTableKept p sockets.tcp)
    (medium : s.medium = m.base.medium) (mtu : s.mtu = m.base.mtu) : AskedAlong s calls :=
  ProgramTrace.along (p := p) (Inv := fun _ _ m (_ : Unit) => s.medium = m.base.medium ∧ s.mtu = m.base.mtu)
    (Goal := fun calls _ _ => AskedAlong s calls)
    (fun _ _ _ => trivial)
    (fun {iface _ _ sockets _ _ _ _ _ _ call _ _ _} reached table ⟨medium, mtu⟩ ih => by
      obtain ⟨next, _, valid, there⟩ := public_call_steps call reached
      exact ⟨fun _ shown => by rw [medium, mtu]; exact asked reached shown,
        ih (a' := ()) there (reached.tcpTableKept table call)
          ⟨medium.trans (congrArg PublicBase.medium valid.follows.base).symm,
            mtu.trans (congrArg PublicBase.mtu valid.follows.base).symm⟩⟩)
    calls (a := ()) reached table ⟨medium, mtu⟩

/-- **Row 29 for the running stack.** A network the public constructor made, any program trace of
public calls from it: no call asks for a frame longer than the link carries, at the start's settings. -/
theorem asked_run {initial : p.State} (start : PublicNetStart p initial) {m : PublicModel p}
    (reached : PublicReached p initial m) (tcpPlaces udpPlaces : Nat)
    (queues : Nat → fictionet_layer_udp.memory.QueueSizes) {last : p.Iface}
    {final : p.Sockets} (calls : ProgramTrace p initial.ifaceState initial.sockets last final) :
    AskedAlong (startSettings start m tcpPlaces udpPlaces queues) calls :=
  asked_from _ calls reached (start.tcpTableKept reached) rfl rfl

#print axioms asked_run

end StackAcceptJoin
