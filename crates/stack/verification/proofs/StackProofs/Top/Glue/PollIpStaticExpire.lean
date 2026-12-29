import IpLayer.Top.Driven.Expires
import StackProofs.Top.Glue.PollIpExpireStep

/-! # The end of the reassemblies past their deadline, on the host relation -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerTop IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The host relation makes the step. -/
theorem ipRelHosts_expireStep {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop} :
    IpExpireStep (IpRelHosts (ipMem im) H c₀ e4 g4 g6 ct) := by
  intro s l h now rel clock
  exact IpLayerDriven.ip_hosts_expire (ipMem im) now rel (clock.trans (Nat.min_le_left _ _))

#print axioms ipRelHosts_expireStep

end StackGlue.Poll
