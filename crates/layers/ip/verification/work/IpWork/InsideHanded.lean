import FictionetLayerIpCounted.Host_arrive_local
import IpWork.RefusalEntranceCapacity

/-! # What a packet that stays inside hands up is no longer than it -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {p : Slice U8} {cost : Nat}
  {up : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))}

private theorem v4.quoted_length {header arrived}
    (h : (v4.quoted mem host header arrived p).run = ok (some up, cost)) : refusalInputLength (.Neither up) ≤ p.length := by
  unfold v4.quoted at h
  run_walk h
  all_goals cases (Counted.run_pure_value_ok h).1
  all_goals exact Counted.len_le_index_range_to (by assumption)

private theorem v4.datagram_length {header cast link} {packet : Slice U8} {datagram}
    (h : (v4.datagram mem host header cast link packet).run = ok (datagram, cost)) : datagram.packet = packet := by
  unfold v4.datagram at h
  run_walk h
  all_goals rw [(Counted.run_pure_value_ok h).1]

private theorem v4.deliver_length {header arrived}
    (h : (v4.deliver mem host now header arrived p).run = ok ((.Up up, after), cost)) :
    refusalInputLength (.Neither up) ≤ p.length := by
  unfold v4.deliver v4.icmp at h
  run_walk h
  all_goals cases (Counted.run_pure_value_ok h).1
  all_goals first
    | exact v4.quoted_length (by assumption)
    | exact (congrArg (·.length) (v4.datagram_length (by assumption))).trans_le (Counted.len_le_index_range_to (by assumption))

private theorem v6.quoted_length {header at_ fragments}
    (h : (v6.quoted header at_ fragments p).run = ok (some up, cost)) : refusalInputLength (.Neither up) ≤ p.length := by
  unfold v6.quoted at h
  run_walk h
  all_goals cases (Counted.run_pure_value_ok h).1
  all_goals exact Counted.len_le_index_range_to (by assumption)

private theorem v6.transport_length {header protocol at_ link}
    (h : (v6.transport header protocol at_ link p).run = ok (up, cost)) : refusalInputLength (.Neither up) ≤ p.length := by
  unfold v6.transport at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_value_ok h).1]
    exact Counted.len_le_index_range_to (by assumption)

private theorem v6.icmp_length {fragments}
    (h : (v6.icmp mem host now fragments p).run = ok ((.Up up, after), cost)) :
    refusalInputLength (.Neither up) ≤ p.length := by
  unfold v6.icmp at h
  run_walk h
  all_goals cases (Counted.run_pure_value_ok h).1
  all_goals exact v6.quoted_length (by assumption)

private theorem v6.deliver_length {header link fragments}
    (h : (v6.deliver mem host now header link fragments p).run = ok ((.Up up, after), cost)) :
    refusalInputLength (.Neither up) ≤ p.length := by
  unfold v6.deliver at h
  run_walk h
  all_goals first
    | exact v6.icmp_length h
    | cases (Counted.run_pure_value_ok h).1; done
    | cases (Counted.run_pure_value_ok h).1; exact v6.transport_length (by assumption)

theorem Host.arrive_local_length (h : (Host.arrive_local mem host now p).run = ok ((.Up up, after), cost)) :
    refusalInputLength (.Neither up) ≤ p.length := by
  unfold Host.arrive_local v4.arrive_local v6.arrive_local at h
  run_walk h
  all_goals first
    | exact v4.deliver_length h
    | exact v6.deliver_length h
    | cases (Counted.run_pure_value_ok h).1

end fictionet_layer_ip.Counted
