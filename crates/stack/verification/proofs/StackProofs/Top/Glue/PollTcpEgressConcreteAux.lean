import IpLayer.Top.HeaderForm
import IpLayer.Top.HeaderReady
import LinkLayer.Top.WantRetry
import StackProofs.Top.Glue.PollTcpEgressSpecCore
import IpLayer.Top.SameHeader
import LinkLayer.Effect.Header

/-! Unconditional native dispatch helpers for concrete active TCP steps:
IPv6-disabled next-hop classification, `Ip.want` preservation of
`Chain.resolving_v6 = none`, Ethernet `Link.prepare_header` header shape, and
network `prepare` totality from live Link + IP RFC relations without `ChainInv`
or any `deviceMtu` cap. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (ipLayer ipTakes networkTakes)
open StackEffect.Tx (ipMem)
open Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- When `Link.supports_family` refuses an offer destination and IP produces a
ready header, both the destination and IP's chosen next hop are IPv6 addresses
on a link with IPv6 disabled (`v6DisabledHop`). -/
theorem ip_ready_v6_next_hop_disabled
    {s : stackOn! lm im} {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (notCarried : Link.supports_family lm.mem s.link request.destination = ok false)
    (ipReady : (ipLayer im).header s.ip request = ok (.Now header, s.ip)) :
    LinkEffect.v6DisabledHop s.link request.destination ∧
    LinkEffect.v6DisabledHop s.link header.requested.next_hop := by
  have hDest : LinkEffect.v6DisabledHop s.link request.destination := by
    rw [LinkEffect.supports_family_eq] at notCarried
    cases hD : request.destination with
    | V4 _ => simp only [hD, ok.injEq, Bool.true_eq_false] at notCarried
    | V6 bytes =>
      simp only [hD, ok.injEq, Bool.not_eq_false', decide_eq_true_eq] at notCarried
      exact ⟨⟨bytes, rfl⟩, notCarried⟩
  refine ⟨hDest, ?_⟩
  obtain ⟨⟨dBytes, hD⟩, hMtu⟩ := hDest
  have form := IpLayerTop.header_form (IpLayerTop.header_ready.mp ipReady).1
  rw [IpLayerTop.FormOf, hD] at form
  exact ⟨form.2.1, hMtu⟩

/-- After an IP `.Later` header answer, `Ip.want` updates only wake fields, so
`Chain.resolving_v6` on `(Link, waitingIp)` still sees `.Later` from IP and
returns `none` without modifying state. -/
theorem ip_want_keeps_resolving_v6_none
    {link : lm.State} {ip waitingIp : StackDriven.IpState im}
    {pending : layer.Pending (Frame U32)} {tick : U64} {req : IpSend U32 Unit}
    (waiting : (ipLayer im).header ip req = ok (.Later, ip))
    (want : (ipLayer im).want ip tick req = ok waitingIp) :
    (networkTakes lm im).LayerInst.resolving_v6 ⟨link, waitingIp, pending⟩ req =
      ok (none, ⟨link, waitingIp, pending⟩) := by
  have hStillLater : (ipLayer im).header waitingIp req = ok (.Later, waitingIp) :=
    IpLayerTop.want_keeps_header want waiting
  change layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 (ipTakes im) (ipLayer im)
    lm.takes StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns im)
    ⟨link, _, pending⟩ req = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
  rw [hStillLater, bind_ok]
  simp only [layer.Layer.resolving_v6.default, bind_ok, uncurry_apply_pair]

theorem ip_header_of_host_header_for
    {ip : StackDriven.IpState im} {req : IpSend U32 Unit}
    {ans : layer.Sending (Frame U32) SendRefusal}
    (h : fictionet_layer_ip.Host.header_for (ipMem im) ip.host { req with options := () } = ok ans) :
    (ipLayer im).header ip req = ok (ans, ip) := by
  have hOpt : { req with options := () } = req := by
    cases req with
    | mk _ _ _ _ _ _ opts _ _ _ => cases opts; rfl
  rw [hOpt] at h
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem im) ip req = ok (ans, ip)
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  rw [h, bind_ok]

end StackGlue.Poll
