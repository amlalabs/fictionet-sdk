import FictionetLayerIp.Groups.ADDRESSES
import FictionetLayerIp.Groups.ALL_ROUTERS6
import FictionetLayerIp.Groups.CONFIGURED6
import FictionetLayerIp.Groups.LENGTH_MAX
import FictionetLayerIp.Groups.LINK_MTU_MIN
import FictionetLayerIp.Groups.MIN_PMTU4
import FictionetLayerIp.Groups.PATH_MTU_EXPIRY_MIN6_MS
import FictionetLayerIp.Groups.PATH_MTU_EXPIRY_MS
import FictionetLayerIp.Groups.SOLICITED_NODE_PREFIX
import FictionetLayerIp.Groups.UDP
import FictionetLayerIp.Groups.icmp_BURST
import FictionetLayerIp.Groups.id4_IDS
import FictionetLayerIp.Groups.id4_SLOTS
import FictionetLayerIp.Groups.igmp_ALL_HOSTS
import FictionetLayerIp.Groups.igmp_ALL_ROUTERS
import FictionetLayerIp.Groups.igmp_HEADER_LEN
import FictionetLayerIp.Groups.igmp_LEAVE
import FictionetLayerIp.Groups.igmp_PROTOCOL
import FictionetLayerIp.Groups.igmp_QUERY
import FictionetLayerIp.Groups.igmp_V1_REPORT
import FictionetLayerIp.Groups.igmp_V2_REPORT
import FictionetLayerIp.Groups.memory_REASSEMBLED6
import FictionetLayerIp.Groups.mld_ALL_MLDV2_ROUTERS
import FictionetLayerIp.Groups.mld_ALL_NODES
import FictionetLayerIp.Groups.mld_QUERY_MIN_LEN
import FictionetLayerIp.Groups.mld_QUERY_TYPE
import FictionetLayerIp.Groups.mld_SINGLE_REPORT_LEN
import FictionetLayerIp.Groups.mld_V2_REPORT_TYPE
import FictionetLayerIp.Groups.multicast_IGMP_IPV4_HEADER
import FictionetLayerIp.Groups.multicast_IGMP_PACKET_LEN
import FictionetLayerIp.Groups.multicast_MLD_REPORT_AT
import FictionetLayerIp.Groups.reasm_HEAD
import FictionetLayerIp.Groups.reasm_SLOTS
import FictionetLayerIp.Groups.v4_HEADER
import FictionetLayerIp.Groups.v4_ICMP
import FictionetLayerIp.Groups.v4_LINK_LOCAL_BROADCAST
import FictionetLayerIp.Groups.v6_HEADER
import FictionetLayerIp.Groups.v6_ICMP6
import FictionetLayerIp.Groups.v6_MTU_MIN
import Ipv4Encode.Constants
import Ipv6Walk.Constants
import Library

/-! # The values of the IP layer's constants

The one place that reads their definitions. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

theorem ADDRESSES_eq : ADDRESSES = 4#usize := by unfold ADDRESSES; rfl

theorem ALL_ROUTERS6_eq : ALL_ROUTERS6 = 338963523518870617245727861364146307074#u128 := by
  unfold ALL_ROUTERS6; rfl

theorem LENGTH_MAX_eq : LENGTH_MAX = 65535#usize := by unfold LENGTH_MAX; rfl

theorem LINK_MTU_MIN_eq : LINK_MTU_MIN = 68#usize := by unfold LINK_MTU_MIN; rfl

theorem MIN_PMTU4_eq : MIN_PMTU4 = 552#u16 := by unfold MIN_PMTU4; rfl

theorem PATH_MTU_EXPIRY_MS_eq : PATH_MTU_EXPIRY_MS = 600000#u64 := by unfold PATH_MTU_EXPIRY_MS; rfl

theorem PATH_MTU_EXPIRY_MIN6_MS_eq : PATH_MTU_EXPIRY_MIN6_MS = 300000#u64 := by
  unfold PATH_MTU_EXPIRY_MIN6_MS; rfl

theorem SOLICITED_NODE_PREFIX_eq : SOLICITED_NODE_PREFIX = 20203800411157048776491156898303#u128 := by
  unfold SOLICITED_NODE_PREFIX; rfl

theorem UDP_eq : UDP = 17#u8 := by unfold UDP; rfl

theorem icmp_BURST_eq : icmp.BURST = 10#u64 := by unfold icmp.BURST; rfl

theorem id4_IDS_eq : id4.IDS = 65536#u32 := by unfold id4.IDS; rfl

theorem id4_SLOTS_eq : id4.SLOTS = 64#usize := by unfold id4.SLOTS; rfl

theorem igmp_ALL_HOSTS_eq : igmp.ALL_HOSTS = 3758096385#u32 := by unfold igmp.ALL_HOSTS; rfl

theorem igmp_ALL_ROUTERS_eq : igmp.ALL_ROUTERS = 3758096386#u32 := by
  unfold igmp.ALL_ROUTERS; rfl

theorem igmp_HEADER_LEN_eq : igmp.HEADER_LEN = 8#usize := by unfold igmp.HEADER_LEN; rfl

theorem igmp_LEAVE_eq : igmp.LEAVE = 23#u8 := by unfold igmp.LEAVE; rfl

theorem igmp_PROTOCOL_eq : igmp.PROTOCOL = 2#u8 := by unfold igmp.PROTOCOL; rfl

theorem igmp_QUERY_eq : igmp.QUERY = 17#u8 := by unfold igmp.QUERY; rfl

theorem igmp_V1_REPORT_eq : igmp.V1_REPORT = 18#u8 := by unfold igmp.V1_REPORT; rfl

theorem igmp_V2_REPORT_eq : igmp.V2_REPORT = 22#u8 := by unfold igmp.V2_REPORT; rfl

theorem memory_REASSEMBLED6_eq : memory.REASSEMBLED6 = 1500#usize := by
  unfold memory.REASSEMBLED6; rfl

theorem mld_ALL_MLDV2_ROUTERS_eq : mld.ALL_MLDV2_ROUTERS = 338963523518870617245727861364146307094#u128 := by
  unfold mld.ALL_MLDV2_ROUTERS; rfl

theorem mld_ALL_NODES_eq : mld.ALL_NODES = 338963523518870617245727861364146307073#u128 := by
  unfold mld.ALL_NODES; rfl

theorem mld_QUERY_MIN_LEN_eq : mld.QUERY_MIN_LEN = 28#usize := by unfold mld.QUERY_MIN_LEN; rfl

theorem mld_QUERY_TYPE_eq : mld.QUERY_TYPE = 130#u8 := by unfold mld.QUERY_TYPE; rfl

theorem mld_SINGLE_REPORT_LEN_eq : mld.SINGLE_REPORT_LEN = 28#usize := by
  unfold mld.SINGLE_REPORT_LEN; rfl

theorem mld_V2_REPORT_TYPE_eq : mld.V2_REPORT_TYPE = 143#u8 := by unfold mld.V2_REPORT_TYPE; rfl

theorem reasm_HEAD_eq : reasm.HEAD = 128#usize := by unfold reasm.HEAD; rfl

theorem reasm_SLOTS_eq : reasm.SLOTS = 4#usize := by unfold reasm.SLOTS; rfl

theorem icmp_QUEUE_eq : icmp.QUEUE = 4#usize := by unfold icmp.QUEUE; exact reasm_SLOTS_eq

theorem v4_ICMP_eq : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl

theorem v6_MTU_MIN_eq : v6.MTU_MIN = 1280#usize := by unfold v6.MTU_MIN; rfl

theorem v4_HEADER_eq : v4.HEADER = 20#usize := by
  unfold v4.HEADER; exact ProtoIp.ipv4_HEADER_MIN_eq

theorem v6_HEADER_eq : v6.HEADER = 40#usize := by unfold v6.HEADER; exact ProtoIp.ipv6_HEADER_eq

/-- 169.254.255.255. -/
theorem link_local_broadcast_eq : v4.LINK_LOCAL_BROADCAST = 2852061183#u32 := by unfold v4.LINK_LOCAL_BROADCAST; rfl

theorem v6_ICMP6_eq : v6.ICMP6 = 58#u8 := by unfold v6.ICMP6; exact ProtoIp.ipv6_ICMPV6_eq

theorem CONFIGURED6_eq : CONFIGURED6 = ok 8#usize := by
  obtain ⟨x, hx, hv⟩ := Library.ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
  rw [CONFIGURED6, ADDRESSES_eq, hx]
  congr 1
  scalar_tac

theorem multicast_IGMP_IPV4_HEADER_eq : multicast.IGMP_IPV4_HEADER = 24#usize := by
  unfold multicast.IGMP_IPV4_HEADER; rfl

theorem multicast_IGMP_PACKET_LEN_eq : multicast.IGMP_PACKET_LEN = ok 32#usize := by
  obtain ⟨x, hx, hv⟩ := Library.ok_of_spec (UScalar.add_spec (x := 24#usize) (y := 8#usize) (by scalar_tac))
  rw [multicast.IGMP_PACKET_LEN, multicast_IGMP_IPV4_HEADER_eq, igmp_HEADER_LEN_eq, hx]
  congr 1
  scalar_tac

theorem multicast_MLD_REPORT_AT_eq : multicast.MLD_REPORT_AT = ok 48#usize := by
  obtain ⟨x, hx, hv⟩ := Library.ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
  rw [multicast.MLD_REPORT_AT, ProtoIp.ipv6_HEADER_eq, hx]
  congr 1
  scalar_tac

theorem multicast_MLD_REPORT_PACKET_LEN_eq : multicast.MLD_REPORT_PACKET_LEN = ok 76#usize := by
  obtain ⟨x, hx, hv⟩ := Library.ok_of_spec (UScalar.add_spec (x := 48#usize) (y := 28#usize) (by scalar_tac))
  rw [multicast.MLD_REPORT_PACKET_LEN, multicast_MLD_REPORT_AT_eq, bind_ok, mld_SINGLE_REPORT_LEN_eq, hx]
  congr 1
  scalar_tac

end IpEffect
