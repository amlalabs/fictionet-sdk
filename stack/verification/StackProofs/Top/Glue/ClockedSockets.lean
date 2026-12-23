import Library
import FictionetStack.Groups.iface_InterfaceOf_advance_clocks
import FictionetStack.Groups.Stack_impl_last_now

/-! # The socket set a clock move returns

`advance_clocks` moves the interface's clock with `advance_time` and then sets the
TCP table's clock to the stack's. Nothing else in the socket set changes. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE B G C O UE U P Rows Addr : Type}

/-- The socket set with its TCP table's clock at `now`, the rest as it was. -/
abbrev clockedSockets (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (now : U64) :
    sockets.SocketSet TM UM TE B G C O UE U P Rows Addr :=
  { ss with tcp := { ss.tcp with now := now } }

/-- The UDP table is the one it was. -/
theorem clockedSockets_udp (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (now : U64) :
    (clockedSockets ss now).udp = ss.udp := rfl

/-- The configuration generation is the one it was. -/
theorem clockedSockets_config_gen (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (now : U64) :
    (clockedSockets ss now).config_gen = ss.config_gen := rfl

/-- `advance_clocks` is `advance_time` and then the socket set at the stack's clock. -/
theorem advance_clocks_eq (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (self : iface.InterfaceOf R MB)
    (timestamp : time.Instant) (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    iface.InterfaceOf.advance_clocks tcp udp self timestamp ss = (do
      let (eff, self1) ← iface.InterfaceOf.advance_time self timestamp
      ok (eff, self1, clockedSockets ss self1.stack.last_now)) := by
  unfold iface.InterfaceOf.advance_clocks Stack.impl.last_now
  simp only [Std.bind_ok]

/-- What `advance_clocks` returns when `advance_time` returned `(eff, self1)`. -/
theorem advance_clocks_ok {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {self self1 : iface.InterfaceOf R MB}
    {timestamp eff : time.Instant} (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (advanced : iface.InterfaceOf.advance_time self timestamp = ok (eff, self1)) :
    iface.InterfaceOf.advance_clocks tcp udp self timestamp ss =
      ok (eff, self1, clockedSockets ss self1.stack.last_now) := by
  rw [advance_clocks_eq, advanced]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

/-- An `advance_clocks` that returned came from an `advance_time` that returned. -/
theorem advance_clocks_inv {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {self self1 : iface.InterfaceOf R MB}
    {timestamp eff : time.Instant} {ss ss1 : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (ran : iface.InterfaceOf.advance_clocks tcp udp self timestamp ss = ok (eff, self1, ss1)) :
    iface.InterfaceOf.advance_time self timestamp = ok (eff, self1) ∧
      ss1 = clockedSockets ss self1.stack.last_now := by
  rw [advance_clocks_eq] at ran
  obtain ⟨⟨eff', self1'⟩, advanced, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases Library.ok_inj ran
  exact ⟨advanced, rfl⟩

#print axioms advance_clocks_eq
#print axioms advance_clocks_ok
#print axioms advance_clocks_inv

end StackGlue.Poll
