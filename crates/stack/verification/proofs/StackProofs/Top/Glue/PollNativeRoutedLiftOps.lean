import IpLayer.Lemmas.Queue.Front
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import IpLayer.Step.PathReport
import StackProofs.Lemmas.IpLessons
import IpLayer.Lemmas.Queue.Pop
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase
import IpLayer.Top.SetNow

/-! Lifted non-header / non-arrival operations on `IpNativeRoutedInv`:
* `Ip.set_acquiring4`, `Ip.max_sizes4`, `Ip.wake`,
* Prepared-frame `emit` & `unsent` on `IpNativeRoutedInv` / `IpNativeRoutedStep`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerPmtu IpLayerPathReport
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftOps

variable {im : IpMemory}

/-- `Host.payload_max6` readback on `IpNativeRoutedInv`. -/
theorem IpNativeRoutedInv.payload_max6_at
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (ipMem im) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) :=
  ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 h.cfgOk).1 h.pmax h.pmtu T aged d src tos

end RoutedLiftOps

#print axioms IpNativeRoutedInv.payload_max6_at

end StackGlue.Poll
