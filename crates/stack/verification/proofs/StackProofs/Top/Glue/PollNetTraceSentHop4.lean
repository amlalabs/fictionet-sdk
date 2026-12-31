import StackProofs.Top.Glue.PollNativeRoutedLiftHeader4Selected
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4HeaderReplay
import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! # The next hop IP gives an IPv4 unit is the one first hop its record allows -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The host counts the source of the unit as its own, as it does when it sends it. -/
theorem IpNativeUnifiedAt.first_hop4 {im : _root_.Ip.Calls.IpMemory} {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l h st}
    {s : StackDriven.IpState im} (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {rq : IpSend U32 Unit} {source destination : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (from_ : rq.source = .V4 source) (to_ : rq.destination = .V4 destination)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd)) {hop : List UInt8} :
    OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) (senderOf c e4 e6 r4 r6 s.host.now rq)) st.tried4
      st.routes6 st.q.paths s.host.now.val (sendKey (sendOf rq [])) hop ↔ hop = addrOf hd.requested.next_hop := by
  obtain ⟨-, -, -, -, -, selected, _, _, next, from', to', ordered, chosen, goes⟩ :=
    ipNativeRouted_header4_now atSt.inv from_ to_ header
  cases from_.symm.trans from'
  cases to_.symm.trans to'
  have key : sendKey (sendOf rq []) = ⟨false, natBytes 4 (core.num.U32.from_be_bytes source).val,
      natBytes 4 (core.num.U32.from_be_bytes destination).val, rq.tos.val⟩ := by
    simp [sendKey, RfcFormIpReading.ipSendOf, from_, to_, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire,
      ← u32_from_be_bytes_wire]
  have first := ipNativeRouted_firstHop4_selected atSt.inv atSt.noStale4 from_ to_ ordered [] hop
  rw [key] at first ⊢
  rw [atSt.hostConfig_eq, atSt.routes4Eq]
  refine (orderedFirstHop4_iff atSt.inv.paths.failed (by rw [addr4_natBytes]; exact ordered)).trans (first.trans ?_)
  simp [chosen, goes, (addrOf_v4 next).2]

end StackGlue.Poll
