import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.Live
import NetProofs.Top.OpenCalls

/-! # `bind_udp` answers on a network a program reached

Two clauses of `OpensMeet`, for the call that runs: it returns, and it refuses a port given as 0. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n : NetOf p} {at_ : T}
  {buffers : UdpBuffers} {options : UdpOptions} {named : LocalEnd}

theorem bind_udp_returns (addresses : AddressesSet p) (reached : Reached n)
    (fromNew : MadeByNew options.ip_options) (converted : into.into at_ = ok named) :
    ∃ answer, nativeOpens.bindUdp p into n at_ buffers options = ok answer := by
  obtain ⟨dev, live⟩ := reached.live
  rw [native_runs_meet.bindUdp, converted, Std.bind_ok]
  refine on_new_udp_returns fromNew live fun made given h minted live => ?_
  obtain ⟨answer, next, run⟩ := live.returns (.bindUdp h minted given) rfl addresses
  have left : Live (stateOf (withSockets made next) dev) := live.step (.bindUdp h minted _ answer next run)
  have run : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp made.iface.core made.sockets h given =
    ok (answer, next) := run
  rw [run, Std.bind_ok]
  exact ⟨_, _, rfl, left⟩

/-- A port given as 0 is refused before the stack is asked for it. -/
theorem bind_udp_no_port (converted : into.into at_ = ok named) (zero : named.port = .Number 0#u16) :
    ∃ e, nativeOpens.bindUdp p into n at_ buffers options = ok (.Err e, n) ∧ (e = .InvalidOption ∨ e = .Unaddressable) := by
  rw [native_runs_meet.bindUdp, converted, Std.bind_ok, onNewUdp, forStack_none.mpr zero]
  split
  · exact ⟨_, rfl, .inl rfl⟩
  · exact ⟨_, rfl, .inr rfl⟩

end NetAccept
