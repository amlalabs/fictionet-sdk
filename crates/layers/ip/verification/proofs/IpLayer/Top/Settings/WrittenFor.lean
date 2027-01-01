import IpLayer.Lemmas.RefusedCall
import IpLayer.Top.HeaderReady
import IpLayer.Top.Runs.Counted4
import IpLayer.Top.Settings.CallsAt

/-! # A datagram of a transport that IP wrote for the link -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The event of the datagram that `request` asks for, written as `frame` at `now`: the host sends it toward the
router `selected` of its static routes, if one leads there, from an address of its own or the one in `address`. The 0 is the
clock of a Timestamp option; a transport asks for none. An IPv6 packet is no longer than the host counts its path to carry. -/
inductive WroteEvent (c₀ : Config) (st : IpEvolvedState) (redirect : Option (U32 × U32 × U8 × U32)) (address : TakenAddress)
    (now : Nat) (request : Send) (frame : StackBoundary.Frame) : IpNativeRoutedEv → Prop
  | v4 (datagram : Ipv4Datagram) (selected : Option U32) : WroteEvent c₀ st redirect address now request frame
      (.evolved (.routedWrap4 (.send4 now 0 request (.sent frame.nextHop [datagram]) [frame] .sent)
        st.q.aged address selected redirect))
  | v6 (selected : Option U128)
      (fits : frame.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (sendKey request)) :
      WroteEvent c₀ st redirect address now request frame
        (.evolved (.routedWrap6 (.send6 now request [frame] .sent) st.q.aged address selected))

/-- IP wrote the datagram that `request` asks for, whose header it had given as `head`, into `out`, and the rules send it
by `ev`. -/
structure WrittenFor {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c₀ : Config) (h : Hosted) (st : IpEvolvedState) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (request : IpSend U32 fictionet_interface_datagrams.Leading) (head : layer.Header (Frame U32)) (now : U64) (out : Slice U8)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (out' : Slice U8) (address : TakenAddress) (ev : IpNativeRoutedEv)
    (q : Whole.State) : Prop where
  run : (ipCompletionNativeLayer mem).LayerInst.wrap s now request out = ok (s', out')
  length : out'.length = out.length
  payload : out'.val.drop (head.len.val + request.options.len.val) = out.val.drop (head.len.val + request.options.len.val)
  event : WroteEvent c₀ st (redirOf s.host) address (st.clock now) (sendOf request (wire (out.val.drop head.len.val)))
    ⟨addrOf head.requested.next_hop, wire out'.val, head.requested.tos.val⟩ ev
  step : IpNativeRoutedStep c₀ st ev { st with q }
  ids : RoutedIds c₀ st (hostIds s.host) ev { st with q } (hostIds s'.host)
  inv : RoutedInv mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s' q
  kept : q = { st.q with sent4 := q.sent4, sent6 := q.sent6 }

end IpLayerTop
