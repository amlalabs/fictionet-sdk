import StackProofs.Top.Accept.GivenOfHeld
import StackProofs.Top.Accept.TcpClock

/-! # What the program knows of the interface, after a poll

The parts of `ProgramOf` about the interface hold after a poll: `limit`, `anyIp`, `now`, `addrs`,
`given` and `tcpNow`. So does `drafted`, since no record is taken back.

For `settled` see `SettledKept` and `SettledPoll`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
  {m : PublicModel p} {g told : Program} {r more : Records} {step : Step} {tcpNow : Nat}

theorem interface_polled (reached : PublicReached p before m) (held : SettingsHeld before g)
    (up : setsTcpClock (shownBy call) = true) (shown : StepOf call step)
    (tells : Tells o s (r.and more) more g told step) (clock : TcpClock g step tcpNow) :
    let g' := told.after o s step (r.and more) more tcpNow
    g'.limit = after.ifaceState.stack.link.receive_limit ∧
      g'.anyIp = after.ifaceState.stack.ip.host.config.any_ip ∧
      (∃ now, iface.InterfaceOf.impl.now p.link.mem p.ip.mem after.ifaceState = ok now ∧ g'.now = now.micros.val) ∧
      (∃ addressing, iface.InterfaceOf.addressing p.link.mem p.ip.mem after.ifaceState = ok addressing ∧ g'.addrs = heldBy addressing) ∧
      GivenOf after.ifaceState g' ∧ g'.tcpNow = after.sockets.tcp.now.val := by
  have held : SettingsHeld after (told.after o s step (r.and more) more tcpNow) := .step reached held shown tells
  obtain ⟨now, ran, at_, _⟩ := shown.device
  exact ⟨held.limit, held.anyIp, ⟨now, ran, at_⟩, ⟨_, shown.addressing, rfl⟩, held.givenOf,
    clock.trans (StackAcceptJoin.tcpClock_after reached call shown up g).symm⟩

/-- `ProgramOf.drafted` after any call that leaves the drafts. -/
theorem ProgramOf.drafted_and (program : ProgramOf o s before g r) (more : Records) (h : sockets.UdpHandle) :
    g.drafted h ≤ (r.and more).ended.length := by
  have := program.drafted h
  simp only [Records.and, List.length_append]
  omega

#print axioms interface_polled
#print axioms ProgramOf.drafted_and

end StackAccept
