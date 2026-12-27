import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedOwed
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Routed.FirstHop6

/-! Static-route black-box wrapper for `v6.report` directly
on `IpEvolvedInv` with arbitrary live static routes `r4`/`r6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V6SendReportEvolved

variable {R MB : Usize}

/-- The next hop of the host: by the router of the longest static route, else by the default one. -/
theorem IpEvolvedInv.next_hop6 {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (dst : U128) :
    Host.next_hop6 (StackEffect.Tx.ipMem R MB) s.host dst =
      ok ((hop6Of ((selectRoute6 r6 dst s.host.now).getD c.gateway6) e6 dst).map fun y =>
        .V6 (core.num.U128.to_be_bytes y)) := by
  obtain ⟨addresses, read, bound, same⟩ := inv.addr6
  have rows : triedOrder (·.prefix_len) s.host.default6.val (s.host.routes6.to_slice.val.take s.host.routes6_len.val) = r6 := by
    simpa only [Array.val_to_slice, triedRoutes6, liveRoutes6] using inv.routes6Take
  rw [Host.next_hop6, next_hop6_at_static_exact _ s.host addresses s.host.routes6.to_slice read bound rfl, same,
    ← inv.six.networks, rows, inv.cfgEq]

end V6SendReportEvolved

end StackGlue.Poll
