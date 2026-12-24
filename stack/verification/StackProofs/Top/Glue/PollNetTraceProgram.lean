import StackProofs.Top.Glue.PollNetTraceCall

/-! # The calls of a program, each on a device of its own

`Net::poll` and its two parts are generic in the device at each call, and `Net` holds none. So between two calls
there is only the interface and the sockets, and the device of a call, with its type and its driver, is the call's own.
Nothing is asked of how it differs from the one before. A call that takes no device has one that it leaves alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The same network on another device. -/
abbrev PublicProfile.on (p : PublicProfile) {D : Type} (driver : device.Device D) : PublicProfile :=
  { p with D := D, driver := driver }

/-- A finite sequence of public calls. Each starts at the interface and the sockets the one before it returned, with
whatever device the program hands over: `device` before the call and `left` after it. -/
inductive ProgramTrace (p : PublicProfile) : p.Iface → p.Sockets → p.Iface → p.Sockets → Type 1 where
  | nil (iface : p.Iface) (sockets : p.Sockets) : ProgramTrace p iface sockets iface sockets
  | cons {iface iface' last : p.Iface} {sockets sockets' final : p.Sockets} {D : Type} (driver : device.Device D)
      {device left : D} (call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩)
      (rest : ProgramTrace p iface' sockets' last final) : ProgramTrace p iface sockets last final

end StackGlue.Poll
