import FictionetLayerIpCounted.Host_path_too_big_local
import FictionetLayerIpCounted.Host_refused_local
import IpWork.ClockCapacityFrame
import IpWork.InsideSizes
import IpWork.NestedAddressCalls
import IpWork.PathWork
import IpWork.RefusalEntranceCapacity
import IpWork.V4DeliveryCapacity
import IpWork.V6DeliveryCapacity
import IpWork.VersionReadWork

/-! # Work of the calls for a packet that stays inside the host -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)

/-- Taking an owed message out of a queue of `N` octets. -/
theorem Host.emit_icmp_at_work (i : Usize) (out : Slice U8) (N : Nat)
    (hCap : ∀ a bytes, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N) :
    Bounded (Host.emit_icmp_at mem host now i out)
      (100 + out.length + host.icmp.len.val * icmp.Icmp.moveUpWork N) := by
  have take := fun q => icmp.Icmp.take_into.work mem q i out N hCap
  have same := fun st t r c (h : (Host.tick mem st t).run = ok (r, c)) => Host.tick_queue_len mem st t h
  unfold Host.emit_icmp_at
  bound_done_split

/-- An IPv4 packet of `n` octets that arrives inside the host. -/
noncomputable def v4.arriveLocalBound (n size len own4 r4 g4 : Nat) : Nat :=
  130000 + 7000 * n + 5000 * size + 1100 * own4 + 1000 * r4 + (own4 + 1) * (40 + 4 * r4 + 2 * g4 + 2 * own4) +
    len * icmp.Icmp.dropRound + 2 * len * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)

theorem v4.arrive_local.work (p : Slice U8) :
    Bounded (v4.arrive_local mem host now p)
      (v4.arriveLocalBound p.length host.icmp.size.val host.icmp.len.val host.v4_len.val host.routes4_len.val
        host.groups4_len.val) := by
  unfold v4.arrive_local v4.arriveLocalBound
  rw [Nat.add_mul, Nat.one_mul]
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
    omega

/-- An IPv6 packet of `n` octets that arrives inside the host. -/
noncomputable def v6.arriveLocalBound (n size len own6 r6 g6 : Nat) : Nat :=
  60000 + 3000 * n + 2 * fictionet_proto_ip.Counted.decodeInputBound n + (own6 + 1) * (40 + 2 * g6 + 4 * r6 + 2 * own6) +
    v6.reportBound size own6 r6 + len * icmp.Icmp.dropRound

theorem v6.arrive_local.work (p : Slice U8) :
    Bounded (v6.arrive_local mem host now p)
      (v6.arriveLocalBound p.length host.icmp.size.val host.icmp.len.val host.v6_len.val host.routes6_len.val
        host.groups6_len.val) := by
  have decode := fictionet_proto_ip.Counted.ipv6.decode.work p
  have deliver := v6.deliver_capacity_work mem host now
  unfold v6.arrive_local v6.arriveLocalBound
  rw [Nat.add_mul, Nat.one_mul]
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
    omega

/-- A packet of `n` octets at most that arrives inside a host with the sizes of `host`, which owes `owed` messages at most. -/
noncomputable def Host.arriveLocalBound (n owed : Nat) : Nat :=
  100 + v4.arriveLocalBound n host.icmp.size.val owed host.v4_len.val host.routes4_len.val host.groups4_len.val +
    v6.arriveLocalBound n host.icmp.size.val owed host.v6_len.val host.routes6_len.val host.groups6_len.val

theorem Host.arrive_local_work (p : Slice U8) {n owed : Nat} (fits : p.length ≤ n) (owes : host.icmp.len.val ≤ owed) :
    Bounded (Host.arrive_local mem host now p) (Host.arriveLocalBound host n owed) := by
  have own : Bounded (Host.arrive_local mem host now p) (Host.arriveLocalBound host p.length host.icmp.len.val) := by
    unfold Host.arrive_local Host.arriveLocalBound
    bound_walk_split
    bound_prep
    all_goals
      try
        have same := Host.set_now_capacity_sizes mem host _ (by assumption)
        simp only [same]
      scalar_tac
  have decode := fictionet_proto_ip.Counted.decodeInputBound_mono fits
  apply own.mono
  unfold Host.arriveLocalBound v4.arriveLocalBound v6.arriveLocalBound
  gcongr

/-- A refusal that hands back `n` octets at most, to a host with the sizes of `host` that owes `owed` messages at most: an error of
either version at most, and the room made for it. -/
noncomputable def Host.refusedLocalBound (n owed : Nat) : Nat :=
  20000 + 1000 * n + v4.reportBound n host.icmp.size.val host.v4_len.val host.routes4_len.val host.groups4_len.val +
    fictionet_proto_ip.Counted.decodeInputBound n +
    v6.reportBound host.icmp.size.val host.v6_len.val host.routes6_len.val + roomForAnswerBound owed

theorem Host.refused_local_work (why) {n owed : Nat} (fits : refusalInputLength why ≤ n) (owes : host.icmp.len.val ≤ owed) :
    Bounded (Host.refused_local mem host now why) (Host.refusedLocalBound host n owed) := by
  have own : Bounded (Host.refused_local mem host now why) (Host.refusedLocalBound host (refusalInputLength why)
      host.icmp.len.val) := by
    have four := v4.refused_capacity_work mem
    have six := v6.refused_capacity_work mem
    unfold Host.refused_local Host.refusedLocalBound
    bound_walk_split
    bound_prep
    all_goals
      try
        have same := Host.tick_capacity_sizes mem host now (by assumption)
        have owes := Host.tick_queue_len mem host now (by assumption)
        have length := refusal_of_length why _ _ _ (by assumption)
        simp only [same, owes, length]
      try simp only [v4.reportBound, v6.reportBound, Nat.mul_add] at *
      scalar_tac
  have decode := fictionet_proto_ip.Counted.decodeInputBound_mono fits
  have room := roomForAnswerBound_mono owes
  apply own.mono
  unfold Host.refusedLocalBound v4.reportBound
  gcongr

/-- The bounds read the sizes alone. -/
theorem HostSizes.arriveLocalBound {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (sizes : HostSizes host after) : Host.arriveLocalBound after = Host.arriveLocalBound host := by
  unfold Host.arriveLocalBound
  rw [sizes.size, sizes.v4, sizes.routes4, sizes.groups4, sizes.v6, sizes.routes6, sizes.groups6]

theorem HostSizes.refusedLocalBound {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (sizes : HostSizes host after) : Host.refusedLocalBound after = Host.refusedLocalBound host := by
  unfold Host.refusedLocalBound
  rw [sizes.size, sizes.v4, sizes.routes4, sizes.groups4, sizes.v6, sizes.routes6]

/-- The work of `Host::path_too_big_local`, which writes at one place of the table. -/
noncomputable def Host.pathTooBigLocalWork : Nat :=
  30 + Host.tick.cost + Host.too_big6.cost + Host.lower_pmtu4.cost + Host.payload_max4.cost + routes.is_unicast4.cost

theorem Host.path_too_big_local.work (told : fictionet_interface_datagrams.TooBig) :
    Bounded (Host.path_too_big_local mem host now told) Host.pathTooBigLocalWork := by
  unfold Host.path_too_big_local Host.pathTooBigLocalWork
  bound_done_split

end fictionet_layer_ip.Counted
