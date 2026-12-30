import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! The same host states passed to both native configuration rechecks. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerDropTo
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

private def configured6RouteHost (installed : StackDifftest.StackHost im) :
    StackDifftest.StackHost im :=
  { installed with
    config := { installed.config with
      gateway6 := if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router }
    last6 := (0#u128, 0#u128, none)
    last6_until := core.num.U64.MAX }

/-- The IPv6 address copy and both holds identify the full host at the
recheck boundary. An empty ring skips the check at that same host. -/
structure Configure6OwedStages (before after : StackEffect.StackIp im)
    (now : U64) (addresses : Slice Cidr6) (gateway : U128) where
  six : Configured6
  length : Usize
  preferred : StackDifftest.StackHost im
  installed : StackDifftest.StackHost im
  copy : Ip.configure6_loop addresses before.host.six before.host.six 0#usize = ok (six, length)
  preferredHeld : Host.hold6 (ipMem im)
    { before.host with six := { six with len := length, gateway }, v6_len := 0#usize } false = ok preferred
  installedHeld : Host.hold6 (ipMem im) preferred true = ok installed
  ring : installed.icmp = before.host.icmp
  checked :
    let routed := configured6RouteHost installed
    (routed.icmp.len = 0#usize ∧ after.host.icmp = routed.icmp) ∨
      (routed.icmp.len ≠ 0#usize ∧ ∃ checked,
        Host.revalidate_owed (ipMem im) routed now .V6 = ok checked ∧ after.host.icmp = checked.icmp)

def Configure6OwedStages.routed {before after : StackEffect.StackIp im}
    {now : U64} {addresses : Slice Cidr6} {gateway : U128}
    (stages : Configure6OwedStages before after now addresses gateway) : StackDifftest.StackHost im :=
  configured6RouteHost stages.installed

end StackGlue.Poll
