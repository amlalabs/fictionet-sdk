import IpLayer.Lemmas.V4.Echo.EchoAnswer
import IpLayer.Top.Routed.Inv

/-! # An IPv4 Echo Request too long to answer -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The rules let a request stay without an answer when its reply is longer than the longest one that the host owes: no packet of
the link and no datagram that the host puts together is as long. -/
theorem RoutedInv.echo4_unanswered (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {sel : Option U32}
    {address : TakenAddress} {w : List UInt8} {link : StackBoundary.LinkCast} {h : fictionet_proto_ip.ipv4.Header}
    {request : fictionet_proto_ip.icmp.Echo}
    (asked : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6) address) e4 w link h request)
    (long : min s.reasm.data_max.val 65535 + 40 < 20 + (payload4 w).length) (t : Nat) :
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address
    ∃ act, Answer4 cfg ipChoices t q.paths q.pmtu4 (emtu4Of cfg q.reassembly_data4 - 20) w link act [] q.paths := by
  intro cfg
  have link_ := inv.mtu_le_longest
  rw [inv.icmpRoom.longest (inv.ringFrozen ▸ inv.ringPos)] at link_
  have := inv.cfgOk.mtu_le
  refine asked.unanswered inv.cfgOk.hop_limit_pos (by omega) ?_
  rw [inv.reassemblyData4]
  show min (max s.reasm.data_max.val (c.mtu.val - 20) + 20) 65535 - 20 < _
  omega

end IpLayerTop
