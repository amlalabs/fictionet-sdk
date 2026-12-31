import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.Live
import NetProofs.Top.Calls.Connect
import NetProofs.Top.Calls.Listen
import NetProofs.Top.OpenCalls
import StackProofs.Effect.SocketViewCalls

/-! # `listen` and `connect` return, and a port given as 0 is refused

Clauses of `OpensMeet`, each with the clause's own text, for the calls that run on a network a program reached. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

theorem listen_returns {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n : NetOf p} {at_ : T}
    {backlog : Usize} {buffers : TcpBuffers} {options : TcpOptions} {named : ListenEnd} (reached : Reached n)
    (converted : into.into at_ = ok named) : ∃ answer, nativeOpens.listen p into n at_ backlog buffers options = ok answer := by
  obtain ⟨_, live⟩ := reached.live
  obtain ⟨_, _, run⟩ := live.returns (.openListener named backlog buffers options) rfl trivial
  have run : sockets.listener.SocketSet.listen p.tcp p.udp n.sockets named backlog buffers options = _ := run
  exact ⟨_, by rw [listen_eq, converted, Std.bind_ok, run, Std.bind_ok]; rfl⟩

/-- `connect` returns while the stream of ports has the octets of one draw, if it must draw. -/
private theorem connect_answers {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {remote : RemoteEnd} {named : LocalEnd}
    {buffers : TcpBuffers} {options : TcpOptions}
    (reached : Reached n) (converted : toRemote.into to_ = ok remote)
    (convertedLocal : toLocal.into from_ = ok named) (ports : named.port = .Any → PortsLeft n.iface.core.cx) :
    ∃ answer, nativeOpens.connect p toRemote toLocal n to_ from_ buffers options = ok answer := by
  obtain ⟨dev, live⟩ := reached.live
  rw [native_runs_meet.connect, converted, Std.bind_ok, convertedLocal, Std.bind_ok]
  refine on_new_tcp_returns live fun made h minted same live => ?_
  cases asks : forStack named with
  | none => exact ⟨_, _, rfl, live⟩
  | some given =>
  obtain ⟨answer, tcp, core, run⟩ := live.returns
    (.connect h minted remote given) rfl
    (fun zero => by change PortsLeft made.iface.core.cx; rw [same]; exact ports ((forStack_port asks).2.1.mp zero))
  have left : Live (stateOf { withTcp made tcp with iface := { core } } dev) :=
    live.step (.connect h minted _ _ answer tcp core run)
  have run : sockets.tcp_calls.TcpSockets.connect p.tcp p.link.mem p.ip.mem made.sockets.tcp h made.iface.core remote
    given = ok (answer, tcp, core) := StackEffect.tcp_view_connect _ ▸ run
  dsimp only
  rw [run, Std.bind_ok]
  exact ⟨_, _, rfl, left⟩

theorem connect_returns {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {remote : RemoteEnd} {named : LocalEnd}
    {buffers : TcpBuffers} {options : TcpOptions}
    (reached : Reached n) (converted : toRemote.into to_ = ok remote)
    (convertedLocal : toLocal.into from_ = ok named) (ported : named.port ≠ .Any) :
    ∃ answer, nativeOpens.connect p toRemote toLocal n to_ from_ buffers options = ok answer :=
  connect_answers reached converted convertedLocal fun any => absurd any ported

/-- `connect` returns when the program leaves the port to the stack. -/
theorem connect_draws_returns {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {remote : RemoteEnd} {named : LocalEnd}
    {buffers : TcpBuffers} {options : TcpOptions}
    (reached : ReachedInConnects n (2 ^ 68)) (converted : toRemote.into to_ = ok remote)
    (convertedLocal : toLocal.into from_ = ok named) :
    ∃ answer, nativeOpens.connect p toRemote toLocal n to_ from_ buffers options = ok answer := by
  obtain ⟨dev, initial, ⟨start⟩, calls, few⟩ := reached
  exact connect_answers ⟨dev, initial, ⟨start⟩, ⟨calls⟩⟩ converted convertedLocal
    fun _ => public_net_ports_left start calls few

/-- A port given as 0 is refused before the stack is asked. -/
theorem connect_no_port {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {remote : RemoteEnd} {named : LocalEnd}
    {buffers : TcpBuffers} {options : TcpOptions} (reached : Reached n) (converted : toRemote.into to_ = ok remote)
    (convertedLocal : toLocal.into from_ = ok named) (zero : named.port = .Number 0#u16) :
    ∃ e left, nativeOpens.connect p toRemote toLocal n to_ from_ buffers options = ok (.Err e, left) ∧
      (e = .Full ∨ e = .InvalidOption ∨ e = .Unaddressable) := by
  obtain ⟨⟨answer, left⟩, ran⟩ := connect_returns (buffers := buffers) (options := options) reached converted convertedLocal
    (by rw [zero]; nofun)
  obtain ⟨dev, _⟩ := reached
  obtain ⟨_, _, -, again, made⟩ := connect (dev := dev) ran
  cases Library.ok_inj (again.symm.trans convertedLocal)
  split at made
  · cases made.1; exact ⟨_, _, ran, .inr (.inl rfl)⟩
  obtain ⟨calls, made⟩ := made
  have nothing := forStack_none.mpr zero
  rw [ran]
  generalize stateOf left dev = last at calls made
  cases made with
  | full => exact ⟨_, _, rfl, .inl rfl⟩
  | refusedOptions => exact ⟨_, _, rfl, .inr (.inl rfl)⟩
  | noPort => exact ⟨_, _, rfl, .inr (.inr rfl)⟩
  | refused _ _ _ _ _ _ _ asks | taken _ _ _ _ _ _ _ asks => cases nothing.symm.trans asks

end NetAccept
