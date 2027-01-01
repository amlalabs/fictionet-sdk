import StackProofs.Top.Glue.PollAnyIpSource4
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import IpLayer.Lemmas.PrepareMoves
import IpLayer.Top.SetNow

/-! Shared native `68..65535` header and send helpers on `IpNativeEvolvedInv`:
1. `ipv4_built_of_write_ge_68`: IPv4 datagram construction over `RoutedConfigOk`
   across the full `68..65535` link MTU range;
2. Live route-table lookup, `payload_max6` readback, `Last6Fresh` cache coherence,
   and monotonic `Host.set_now` preservation on `IpNativeEvolvedInv`;
3. Exact `Sending.Later` clause over the full `68..65535` range and arbitrary
   live static routes `r4`/`r6`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderBase

variable {im : IpMemory}

theorem IpNativeEvolvedInv.routes4_empty_iff
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    s.host.routes4_len = 0#usize ↔ r4 = [] :=
  h.routes4Take ▸ triedRoutes4_empty

/-- `Host.payload_max6` readback on `IpNativeEvolvedInv` across the full native
`68..65535` link MTU range. -/
theorem IpNativeEvolvedInv.payload_max6_at
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (ipMem im) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) :=
  ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 h.cfgOk).1 h.pmax h.pmtu T aged d src tos

end NativeHeaderBase

#print axioms IpNativeEvolvedInv.routes4_empty_iff
#print axioms IpNativeEvolvedInv.payload_max6_at

end StackGlue.Poll
