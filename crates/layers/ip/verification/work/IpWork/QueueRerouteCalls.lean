import IpWork.Loops.QueueReroute
import IpWork.QueueRerouteFrame
import IpWork.RouteCalls
import IpWork.AddressCalls
import IpWork.SendsFrom4
import FictionetLayerIpCounted.v4_on_arrival_net_loop
import FictionetLayerIp.Groups.v4_handle_redirect
import FictionetLayerIpCounted.v4_handle_redirect

/-! # Work of table and queue lookup composition -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.icmp.Icmp.reroute4

namespace fictionet_layer_ip.Counted

theorem v4.handle_redirect.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (sender : Std.U32)
  (message : Slice Std.U8) :
    Bounded (v4.handle_redirect memoryMemoryInst host sender message)
      (260 + 100 * host.v4_len.val + 50 * host.routes4_len.val +
        2 * host.icmp.len.val * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)) := by
  have hLen := fun src dst tos hop out c h =>
    congrArg (·.len) (icmp.Icmp.reroute4_frame memoryMemoryInst host.icmp src dst tos hop out c h)
  unfold v4.handle_redirect
  bound_done_split

end fictionet_layer_ip.Counted
