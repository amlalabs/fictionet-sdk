import IpWork.V4Send
import IpWork.AddressCalls
import IpWork.SendsFrom4
import IpWork.VersionReadWork
import IpWork.SettlementCapacityFrame
import IpWork.QueueRerouteCalls
import IpWork.QueueFrontCalls
import CodecWork.Blocks
import IpWork.V4TimeoutCapacity
import FictionetLayerIpCounted.v4_icmp
import FictionetLayerIpCounted.v4_reply_target_forbidden_loop
import FictionetLayerIpCounted.v4_deliver
import FictionetLayerIpCounted.v4_echo

/-! # Work composition from checked storage bounds -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v4.quoted
counted_work fictionet_layer_ip.Counted.v4.datagram

namespace fictionet_layer_ip.Counted

theorem v4.echo.work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (h : fictionet_proto_ip.ipv4.Header) (request : fictionet_proto_ip.icmp.Echo)
  (p : Slice Std.U8) :
    Bounded (v4.echo memoryMemoryInst host h request p)
      (10000 + 1000 * (host.icmp.size.val + p.length) + 100 * (host.v4_len.val + host.routes4_len.val)) := by
  unfold v4.echo
  bound_done_split

theorem v4.icmp.work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (arrived : v4.Arrived) (d : Slice Std.U8) :
    Bounded (v4.icmp memoryMemoryInst host now arrived d)
      (100000 + 5000 * (host.icmp.size.val + d.length) +
        1000 * (host.v4_len.val + host.routes4_len.val) +
        host.icmp.len.val * (1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost +
          icmp.Icmp.front.cost + icmp.Icmp.pop.cost) +
        2 * host.icmp.len.val * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)) := by
  have htSize : ∀ st t result c, (Host.tick memoryMemoryInst st t).run = ok (result, c) →
    result.2.icmp.size = st.icmp.size :=
    fun st t result c eq => (Host.tick_capacity_sizes memoryMemoryInst st t eq).1
  have hsSize : ∀ st t result c, (Host.settle_owed memoryMemoryInst st t).run = ok (result, c) →
    result.icmp.size = st.icmp.size :=
    fun st t result c eq => (Host.settle_owed_capacity_sizes memoryMemoryInst st t eq).1
  have hnSize : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.icmp.size = st.icmp.size :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.1
  have htV : ∀ st t result c, (Host.tick memoryMemoryInst st t).run = ok (result, c) →
    result.2.v4_len = st.v4_len :=
    fun st t result c eq => (Host.tick_capacity_sizes memoryMemoryInst st t eq).2.1
  have hsV : ∀ st t result c, (Host.settle_owed memoryMemoryInst st t).run = ok (result, c) →
    result.v4_len = st.v4_len :=
    fun st t result c eq => (Host.settle_owed_capacity_sizes memoryMemoryInst st t eq).2.1
  have hnV : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.v4_len = st.v4_len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.2.1
  have htR : ∀ st t result c, (Host.tick memoryMemoryInst st t).run = ok (result, c) →
    result.2.routes4_len = st.routes4_len :=
    fun st t result c eq => (Host.tick_capacity_sizes memoryMemoryInst st t eq).2.2.1
  have hsR : ∀ st t result c, (Host.settle_owed memoryMemoryInst st t).run = ok (result, c) →
    result.routes4_len = st.routes4_len :=
    fun st t result c eq => (Host.settle_owed_capacity_sizes memoryMemoryInst st t eq).2.2.1
  have hnR : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.routes4_len = st.routes4_len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.2.2.1
  have htLen : ∀ st t result c, (Host.tick memoryMemoryInst st t).run = ok (result, c) →
    result.2.icmp.len = st.icmp.len :=
    fun st t result c eq => Host.tick_queue_len memoryMemoryInst st t eq
  have hnLen : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.icmp.len = st.icmp.len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).1
  have hsLen : ∀ st t result c, (Host.settle_owed memoryMemoryInst st t).run = ok (result, c) →
    result.icmp.len.val ≤ st.icmp.len.val :=
    fun st t result c eq => Host.settle_owed_queue_len_le memoryMemoryInst st t eq
  unfold v4.icmp
  bound_done_split

theorem v4.deliver.work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (h : fictionet_proto_ip.ipv4.Header) (arrived : v4.Arrived)
  (d : Slice Std.U8) :
    Bounded (v4.deliver memoryMemoryInst host now h arrived d)
      (100100 + 5000 * (host.icmp.size.val + d.length) +
        1000 * (host.v4_len.val + host.routes4_len.val) +
        host.icmp.len.val * (1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost +
          icmp.Icmp.front.cost + icmp.Icmp.pop.cost) +
        2 * host.icmp.len.val * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)) := by
  unfold v4.deliver
  bound_done_split

end fictionet_layer_ip.Counted
