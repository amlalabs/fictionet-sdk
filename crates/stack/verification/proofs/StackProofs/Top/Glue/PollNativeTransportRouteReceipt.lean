import StackProofs.Top.Glue.PollNativeTransportRouteHistory

/-! The route event of the native wrap, tied to its actual header, packet
and reached history prefix on either device medium. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Read the exact IPv4 transport route on the request and frame of the
native wrap. The wrap may advance the time, while the selected route was
looked up against the clock at which the native header answered. -/
theorem IpNativeUnifiedRel.transport_wrap_v4
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (live : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    {now : U64} {out out' : Slice U8} {s' : StackDriven.IpState im}
    (size : out.length = hd.requested.bytes.val)
    (actual : (ipLayer im).wrap s now rq out = ok (s', out')) :
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
    ∃ c e4 e6 r4 r6 st after address selected dg,
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st ∧
      NativeWrap4Selected c e4 r4 s.host.redirect4_router (redirOf s.host) rq hd s.host.now selected ∧
      NativeTransportRoute4 st s.host.now.val req selected ∧
      IpNativeRoutedStep c₀ st
        (.evolved (.routedWrap4
          (.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent)
          s.host.now.val address selected (redirOf s.host))) after := by
  intro req frame
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := live
  obtain ⟨selected, reached, bytes, dg, wrap, _, _, _, chosen, longest, _, _, _, _, _, _, _, step⟩ :=
    ipNativeRoutedInv_wrap4_of_header atSt.inv atSt.aged atSt.hostConfig_eq
      (by rw [atSt.cfgBase]) (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.noStale4 destination header now out size
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (wrap.symm.trans actual))
  have stepAt : IpNativeRoutedStep c₀ st
      (.evolved (.routedWrap4 (.send4 reached.host.now.val 0 req
        (.sent (addrOf hd.requested.next_hop) [dg])
        [⟨addrOf hd.requested.next_hop, wire bytes.val, hd.requested.tos.val⟩] .sent)
        st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (redirOf s.host))) _ := step
  rw [atSt.aged] at stepAt
  refine ⟨c, e4, e6, r4, r6, st, _, _, selected, dg, atSt, chosen, ⟨atSt.aged.symm, ?_⟩, stepAt⟩
  rw [← atSt.aged]
  exact longest4_set (atSt.routes4Eq ▸ longest)

#print axioms IpNativeUnifiedRel.transport_wrap_v4

end StackGlue.Poll
