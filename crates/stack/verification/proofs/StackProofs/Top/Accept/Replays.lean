import StackProofs.Acceptance.WholeStack

/-! # The calls of a trace, one after the other, make a replay

`ProgramSteps` reads a trace from its first call, and `Replay` grows at its last. A law for one call, from
a state that stands at what the program knows and at the records so far, gives the steps of the
whole trace and their replay. `Stands` is that standing; the law says it holds again after the call.

Nothing here says that a call has such a law: that is every other clause of the statement. -/

open fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The law of one call: its step, what came on record in it, what the program was told and TCP's
time after it, with every clause `Replay.next` asks of them, and the state stands again. A call that leaves
TCP its clock (`setsTcpClock`) puts only calls and their answers on the record of TCP's upper side. -/
def CallReplays (o : Offsets) (s : Settings) {p : PublicProfile} (shows : ∀ p, Shows p)
    (Stands : p.Iface → p.Sockets → Program → Records → Prop) : Prop :=
  ∀ {iface iface' : p.Iface} {sockets sockets' : p.Sockets} {D : Type} {driver : device.Device D}
    {device left : D} (call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩)
    {g : Program} {r : Records}, Stands iface sockets g r →
    ∃ step more told tcpNow, shows (p.on driver) _ _ call step ∧ RecordsHold o s (r.and more) ∧
      CallShows o s g r more step tcpNow ∧ Tells o s (r.and more) more g told step ∧
      (sends step.call = true → PollDoes o s (told.after o s step (r.and more) more tcpNow) r more step) ∧
      (setsTcpClock step.call = false → ∀ x ∈ more.tcpEvents, (∃ call, x = .above (.call call)) ∨ ∃ answer, x = .up (.answer answer)) ∧
      Stands iface' sockets' (told.after o s step (r.and more) more tcpNow) (r.and more)

/-- A program trace from a state that stands has its steps. What holds of the steps so far, and holds with one more step that the
law gives (`Replay`, by `Replay.next`), holds of all of them. -/
theorem CallReplays.through {o : Offsets} {s : Settings} {p : PublicProfile} {shows : ∀ p, Shows p}
    {Stands : p.Iface → p.Sockets → Program → Records → Prop} (law : CallReplays o s shows Stands)
    {Done : List Step → Program → Records → Prop}
    (next : ∀ {done : List Step} {g : Program} {r : Records} (step : Step) (more : Records) (told : Program) (tcpNow : Nat),
      Done done g r → RecordsHold o s (r.and more) → CallShows o s g r more step tcpNow → Tells o s (r.and more) more g told step →
      (sends step.call = true → PollDoes o s (told.after o s step (r.and more) more tcpNow) r more step) →
      (setsTcpClock step.call = false → ∀ x ∈ more.tcpEvents, (∃ call, x = .above (.call call)) ∨ ∃ answer, x = .up (.answer answer)) →
      Done (done ++ [step]) (told.after o s step (r.and more) more tcpNow) (r.and more))
    {iface lastIface : p.Iface} {sockets finalSockets : p.Sockets}
    (calls : ProgramTrace p iface sockets lastIface finalSockets) {done : List Step} {g : Program} {r : Records}
    (before : Done done g r) (stands : Stands iface sockets g r) :
    ∃ steps last records, ProgramSteps shows calls steps ∧ Done (done ++ steps) last records ∧
      Stands lastIface finalSockets last records := by
  induction calls generalizing done g r with
  | nil iface sockets => exact ⟨[], g, r, .nil iface sockets, by rw [List.append_nil]; exact before, stands⟩
  | cons driver call rest ih =>
    obtain ⟨step, more, told, tcpNow, shown, hold, callShows, tells, does, bare, there⟩ := law call stands
    obtain ⟨steps, last, records, listed, replay, stood⟩ := ih (next step more told tcpNow before hold callShows tells does bare) there
    exact ⟨step :: steps, last, records, .cons shown listed, by rw [List.append_cons]; exact replay, stood⟩

/-- The steps of a program trace from the start are allowed, when the made state stands at nothing on record. -/
theorem Allowed.of_calls {o : Offsets} {s : Settings} {p : PublicProfile} {shows : ∀ p, Shows p}
    {Stands : p.Iface → p.Sockets → Program → Records → Prop} (law : CallReplays o s shows Stands)
    {initial : p.State} {last : p.Iface} {final : p.Sockets}
    (calls : ProgramTrace p initial.ifaceState initial.sockets last final)
    (stands : Stands initial.ifaceState initial.sockets { limit := s.receiveLimit, now := s.started } {}) :
    ∃ steps, ProgramSteps shows calls steps ∧ Allowed o s steps := by
  obtain ⟨steps, last, records, listed, replay, _⟩ :=
    law.through (Done := Replay o s) (fun step more told tcpNow before hold shown tells does _ => Replay.next before step more told tcpNow hold shown tells does)
      calls .nil stands
  exact ⟨steps, listed, last, records, by simpa using replay⟩

#print axioms CallReplays.through
#print axioms Allowed.of_calls

end StackAccept
