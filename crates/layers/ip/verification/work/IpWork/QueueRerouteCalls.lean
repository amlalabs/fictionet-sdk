import IpWork.Loops.QueueReroute
import IpWork.QueueRerouteFrame
import IpWork.RouteCalls
import IpWork.AddressCalls
import IpWork.SendsFrom4
import FictionetLayerIpCounted.v4_on_arrival_net_loop
import FictionetLayerIp.Groups.v4_handle_redirect
import FictionetLayerIpCounted.v4_handle_redirect
import IpWork.HostKept

/-! # Work of an ICMP Redirect -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.icmp.Icmp.reroute4

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem v4.handle_redirect_work (kept : HostKept mem 0 host after) (sender : U32) (message : Slice U8) :
    Bounded (v4.handle_redirect mem after sender message)
      (260 + 100 * host.v4_len.val + 50 * host.routes4_len.val +
        2 * host.icmp.len.val * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)) := by
  have own : Bounded (v4.handle_redirect mem after sender message)
      (260 + 100 * after.v4_len.val + 50 * after.routes4_len.val +
        2 * after.icmp.len.val * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)) := by
    have len := fun src dst tos hop out c run =>
      (icmp.Icmp.reroute4_keeps (mem := mem) (q := after.icmp) (source := src) (destination := dst) (tos := tos) (gateway := hop)
        (next := out) (cost := c) run).2
    unfold v4.handle_redirect
    bound_done_split
  rw [kept.v4, kept.routes4] at own
  exact own.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 kept.owed)) _)

end fictionet_layer_ip.Counted
