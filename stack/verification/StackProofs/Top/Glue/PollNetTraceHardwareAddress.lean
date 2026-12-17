import StackProofs.Top.Glue.PollNetTraceProfile
import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedModel
import FictionetStack

/-! # `net`'s hardware address setter, as one native call

`set_hardware_addr` in `net/src/iface.rs` reads the stack's medium and the address it
was given. On Ethernet, with an address that is neither zero nor a group, it makes the
stack's call, and that call's answer is its own. On IP, given the IP address, it writes
its own field alone. Anything else it refuses before it calls the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `net`'s `HardwareAddress`. -/
inductive NetHardwareAddress where
  | ip
  | ethernet (address : Std.Array U8 6#usize)

/-- `net`'s `HardwareAddrRefused`. -/
inductive NetHardwareAddrRefused where
  | refused

abbrev NetHardwareAnswer := core.result.Result Unit NetHardwareAddrRefused

/-- The address is of the medium, and on Ethernet it is neither zero nor a group. -/
def NetHardwareAddress.Fits (medium : fictionet_layer_link.Medium) : NetHardwareAddress → Prop
  | .ethernet address => medium = .Ethernet ∧ StationAddressAllowed address
  | .ip => medium = .Ip

variable {p : PublicProfile}

/-- One return of `set_hardware_addr`: what it was given, its answer, and the state and the
interface's own `hardware` field after it. -/
inductive NetStationCall (p : PublicProfile) (before : p.State) (hardware : NetHardwareAddress) :
    NetHardwareAddress → NetHardwareAnswer → p.State → NetHardwareAddress → Prop where
  /-- The stack's setter ran and took the address. -/
  | taken {address : Std.Array U8 6#usize} {next : Stack p.R p.MB}
      (fits : NetHardwareAddress.Fits before.ifaceState.stack.link.medium (.ethernet address))
      (ran : Stack.set_ethernet_addr before.ifaceState.stack address = ok (true, next)) :
      NetStationCall p before hardware (.ethernet address) (.Ok ()) (before.withStack next) (.ethernet address)
  /-- The stack's setter ran and did not take it. -/
  | declined {address : Std.Array U8 6#usize} {next : Stack p.R p.MB}
      (fits : NetHardwareAddress.Fits before.ifaceState.stack.link.medium (.ethernet address))
      (ran : Stack.set_ethernet_addr before.ifaceState.stack address = ok (false, next)) :
      NetStationCall p before hardware (.ethernet address) (.Err .refused) (before.withStack next) hardware
  /-- An IP interface, given the IP address. The stack is not called. -/
  | ip (bare : NetHardwareAddress.Fits before.ifaceState.stack.link.medium .ip) :
      NetStationCall p before hardware .ip (.Ok ()) before .ip
  /-- Zero, a group, or another medium's address. The stack is not called. -/
  | refused {wanted : NetHardwareAddress}
      (misfit : ¬ wanted.Fits before.ifaceState.stack.link.medium) :
      NetStationCall p before hardware wanted (.Err .refused) before hardware

end StackGlue.Poll
