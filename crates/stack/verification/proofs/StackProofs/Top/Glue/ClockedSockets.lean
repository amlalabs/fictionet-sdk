import StackProofs.Acceptance.OnMemory
import Library
import TcpLayer.Top.Calls.SetMicros
import FictionetStack.Groups.iface_InterfaceOf_advance_clocks
import FictionetStack.Groups.Stack_impl_last_now
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros

/-! # The socket set a clock move returns

`advance_clocks` moves the interface's clock with `advance_time` and then sets the TCP table's clock
to the stack's and gives TCP the microseconds. Nothing else in the socket set changes. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE B G C O UE U P Rows Addr : Type}

/-- The interface's clock as TCP is given it: in microseconds, and zero before the time zero. -/
abbrev _root_.fictionet_stack.iface.InterfaceOf.clockMicros (self : ifaceOn! lm im) : U64 :=
  if self.now.micros < 0#i64 then 0#u64 else IScalar.hcast .U64 self.now.micros

/-- The socket set with its TCP table's clock at `now` and TCP's microseconds at `micros`, the rest as
it was. -/
abbrev clockedSockets (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (now micros : U64) :
    sockets.SocketSet TM UM TE B G C O UE U P Rows Addr :=
  { ss with tcp := { ss.tcp with now := now, host := { ss.tcp.host with micros } } }

/-- The UDP table is the one it was. -/
theorem clockedSockets_udp (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (now micros : U64) :
    (clockedSockets ss now micros).udp = ss.udp := rfl

/-- The configuration generation is the one it was. -/
theorem clockedSockets_config_gen (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (now micros : U64) :
    (clockedSockets ss now micros).config_gen = ss.config_gen := rfl

/-- The time `advance_time` returns is the interface's clock after it. -/
theorem advance_time_gives_now {self timed : ifaceOn! lm im} {timestamp eff : time.Instant}
    (run : iface.InterfaceOf.advance_time lm.mem im.mem self timestamp = ok (eff, timed)) : timed.now = eff := by
  unfold iface.InterfaceOf.advance_time at run
  simp only [StackTime.total_micros_eq, StackTime.from_micros_eq, Std.bind_ok] at run
  split at run
  · rename_i same
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact congrArg time.Instant.mk same.symm
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    rfl

/-- At the time the interface has, its clock stays. -/
theorem advance_time_still {s : ifaceOn! lm im} {now : time.Instant} (clock : s.now = now) :
    iface.InterfaceOf.advance_time lm.mem im.mem s now = ok (now, s) := by
  unfold iface.InterfaceOf.advance_time
  simp [clock, StackTime.total_micros_eq]

/-- `advance_clocks` is `advance_time` and then the socket set at the stack's clock. -/
theorem advance_clocks_eq (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (self : ifaceOn! lm im)
    (timestamp : time.Instant) (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    iface.InterfaceOf.advance_clocks lm.mem im.mem tcp udp self timestamp ss = (do
      let (eff, self1) ← iface.InterfaceOf.advance_time lm.mem im.mem self timestamp
      ok (eff, self1, clockedSockets ss self1.stack.last_now self1.clockMicros)) := by
  unfold iface.InterfaceOf.advance_clocks Stack.impl.last_now
  refine Library.bind_congr_of_ok fun ⟨eff, timed⟩ advanced => ?_
  simp only [Std.bind_ok, Std.uncurry_apply_pair, StackTime.total_micros_eq, TcpTop.set_micros,
    ← apply_ite (Result.ok (α := U64)), iface.InterfaceOf.clockMicros, advance_time_gives_now advanced]

/-- What `advance_clocks` returns when `advance_time` returned `(eff, self1)`. -/
theorem advance_clocks_ok {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {self self1 : ifaceOn! lm im}
    {timestamp eff : time.Instant} (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (advanced : iface.InterfaceOf.advance_time lm.mem im.mem self timestamp = ok (eff, self1)) :
    iface.InterfaceOf.advance_clocks lm.mem im.mem tcp udp self timestamp ss =
      ok (eff, self1, clockedSockets ss self1.stack.last_now self1.clockMicros) := by
  rw [advance_clocks_eq, advanced]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

/-- An `advance_clocks` that returned came from an `advance_time` that returned. -/
theorem advance_clocks_inv {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {self self1 : ifaceOn! lm im}
    {timestamp eff : time.Instant} {ss ss1 : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (ran : iface.InterfaceOf.advance_clocks lm.mem im.mem tcp udp self timestamp ss = ok (eff, self1, ss1)) :
    iface.InterfaceOf.advance_time lm.mem im.mem self timestamp = ok (eff, self1) ∧
      ss1 = clockedSockets ss self1.stack.last_now self1.clockMicros := by
  rw [advance_clocks_eq] at ran
  obtain ⟨⟨eff', self1'⟩, advanced, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases Library.ok_inj ran
  exact ⟨advanced, rfl⟩

#print axioms advance_clocks_eq
#print axioms advance_clocks_ok
#print axioms advance_clocks_inv

end StackGlue.Poll
