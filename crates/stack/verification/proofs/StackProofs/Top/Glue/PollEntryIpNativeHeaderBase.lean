import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.Stack.DrainNotice
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.V4.Base.Taken
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import IpLayer.Lemmas.PrepareMoves
import IpLayer.Top.SetNow

/-! The live IPv4 route table and the longest IPv6 payload, read from `IpNativeEvolvedInv`. -/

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
  h.routes4_tried ▸ triedRoutes4_empty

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
  payload_max6_read _ c e4 e6 g4 g6 s q h.pmtu h.pmax (nativeConfigOk_mtu4_ge_68 h.cfgOk).1 T aged d src tos

end NativeHeaderBase

#print axioms IpNativeEvolvedInv.routes4_empty_iff
#print axioms IpNativeEvolvedInv.payload_max6_at

end StackGlue.Poll
