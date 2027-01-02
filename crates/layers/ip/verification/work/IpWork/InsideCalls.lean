import FictionetLayerIpCounted.Host_path_too_big_local
import FictionetLayerIpCounted.Host_refused_local
import IpWork.InsideKept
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

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (now : U64)
  (waits : icmp.Icmp.Waits mem host.icmp)
include waits

/-- Taking an owed message out of the ring. -/
theorem Host.emit_icmp_at_work (i : Usize) (out : Slice U8) :
    Bounded (Host.emit_icmp_at mem host now i out) (100 + out.length + host.icmp.len.val * icmp.Icmp.moveUpRound) := by
  unfold Host.emit_icmp_at
  bound_walk_split
  bound_prep
  all_goals first
    | exact (Host.tick_clocked (by assumption)).queue.waits waits
    | scalar_tac
    | have ticked := Host.tick_clocked (by assumption)
      rw [ticked.len]
      scalar_tac

/-- An IPv4 packet of `n` octets that arrives inside the host. -/
noncomputable def v4.arriveLocalBound (n len own4 r4 g4 : Nat) : Nat :=
  130000 + 7000 * n + 1100 * own4 + 1000 * r4 + (own4 + 1) * (40 + 4 * r4 + 2 * g4 + 2 * own4) +
    roomForAnswerBound len + 2 * len * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)

theorem v4.arrive_local_work (p : Slice U8) :
    Bounded (v4.arrive_local mem host now p)
      (v4.arriveLocalBound p.length host.icmp.len.val host.v4_len.val host.routes4_len.val
        host.groups4_len.val) := by
  have deliver := v4.deliver_work waits now
  unfold v4.arrive_local v4.arriveLocalBound
  rw [Nat.add_mul, Nat.one_mul]
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
    omega

/-- An IPv6 packet of `n` octets that arrives inside the host. -/
noncomputable def v6.arriveLocalBound (n len own6 r6 g6 : Nat) : Nat :=
  70000 + 5000 * n + 2 * fictionet_proto_ip.Counted.decodeInputBound n + (own6 + 1) * (40 + 2 * g6 + 4 * r6 + 2 * own6) +
    500 * (own6 + r6) + roomForAnswerBound len

theorem v6.arrive_local_work (p : Slice U8) :
    Bounded (v6.arrive_local mem host now p)
      (v6.arriveLocalBound p.length host.icmp.len.val host.v6_len.val host.routes6_len.val
        host.groups6_len.val) := by
  have decode := fictionet_proto_ip.Counted.ipv6.decode.work p
  have deliver := v6.deliver_work waits now
  unfold v6.arrive_local v6.arriveLocalBound
  rw [Nat.add_mul, Nat.one_mul]
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero]
    omega

/-- A packet of `n` octets at most that arrives inside a host with the sizes of `host`, which owes `owed` messages at most. -/
noncomputable def Host.arriveLocalBound (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (n owed : Nat) : Nat :=
  100 + v4.arriveLocalBound n owed host.v4_len.val host.routes4_len.val host.groups4_len.val +
    v6.arriveLocalBound n owed host.v6_len.val host.routes6_len.val host.groups6_len.val

theorem Host.arrive_local_work (p : Slice U8) {n owed : Nat} (fits : p.length ≤ n) (owes : host.icmp.len.val ≤ owed) :
    Bounded (Host.arrive_local mem host now p) (Host.arriveLocalBound host n owed) := by
  have own : Bounded (Host.arrive_local mem host now p) (Host.arriveLocalBound host p.length host.icmp.len.val) := by
    have four := fun after t (kept : HostKept mem 0 host after) => v4.arrive_local_work t (kept.waits waits)
    have six := fun after t (kept : HostKept mem 0 host after) => v6.arrive_local_work t (kept.waits waits)
    unfold Host.arrive_local Host.arriveLocalBound
    bound_walk_split
    bound_prep
    all_goals first
      | exact .refl
      | exact (Host.set_now_clocked (by assumption)).toHostKept
      | scalar_tac
      | have timed := Host.set_now_clocked (by assumption)
        simp only [timed.len, timed.v4, timed.routes4, timed.groups4, timed.v6, timed.routes6, timed.groups6]
        scalar_tac
  have decode := fictionet_proto_ip.Counted.decodeInputBound_mono fits
  apply own.mono
  have room := roomForAnswerBound_mono owes
  unfold Host.arriveLocalBound v4.arriveLocalBound v6.arriveLocalBound
  gcongr

/-- A refusal that hands back `n` octets at most, to a host with the sizes of `host` that owes `owed` messages at most: an error of
either version at most, and the room made for it. -/
noncomputable def Host.refusedLocalBound (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (n owed : Nat) : Nat :=
  20000 + 1000 * n + v4.reportBound n host.v4_len.val host.routes4_len.val host.groups4_len.val +
    fictionet_proto_ip.Counted.decodeInputBound n +
    v6.reportBound host.v6_len.val host.routes6_len.val + roomForAnswerBound owed

theorem Host.refused_local_work (why) {n owed : Nat} (fits : refusalInputLength why ≤ n) (owes : host.icmp.len.val ≤ owed) :
    Bounded (Host.refused_local mem host now why) (Host.refusedLocalBound host n owed) := by
  have own : Bounded (Host.refused_local mem host now why) (Host.refusedLocalBound host (refusalInputLength why)
      host.icmp.len.val) := by
    have four := fun after kept => v4.refused_after (after := after) waits kept
    have six := fun after kept => v6.refused_after (after := after) waits kept
    unfold Host.refused_local Host.refusedLocalBound
    bound_walk_split
    bound_prep
    all_goals first
      | exact (Host.tick_clocked (by assumption)).toHostKept
      | try rw [refusal_of_length why _ _ _ (by assumption)]
        simp only [v4.reportBound, v6.reportBound, Nat.mul_add] at *
        scalar_tac
  have decode := fictionet_proto_ip.Counted.decodeInputBound_mono fits
  have room := roomForAnswerBound_mono owes
  apply own.mono
  unfold Host.refusedLocalBound v4.reportBound
  gcongr

omit waits

/-- The bounds read the sizes alone. -/
theorem HostKept.arriveLocalBound {n : Nat} {after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (kept : HostKept mem n host after) :
    Host.arriveLocalBound after = Host.arriveLocalBound host := by
  unfold Host.arriveLocalBound
  rw [kept.v4, kept.routes4, kept.groups4, kept.v6, kept.routes6, kept.groups6]

theorem HostKept.refusedLocalBound {n : Nat} {after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (kept : HostKept mem n host after) :
    Host.refusedLocalBound after = Host.refusedLocalBound host := by
  unfold Host.refusedLocalBound
  rw [kept.v4, kept.routes4, kept.groups4, kept.v6, kept.routes6]

/-- The work of `Host::path_too_big_local`, which writes at one place of the table. -/
noncomputable def Host.pathTooBigLocalWork : Nat :=
  30 + Host.tick.cost + Host.too_big6.cost + Host.lower_pmtu4.cost + Host.payload_max4.cost + routes.is_unicast4.cost

theorem Host.path_too_big_local.work (told : fictionet_interface_datagrams.TooBig) :
    Bounded (Host.path_too_big_local mem host now told) Host.pathTooBigLocalWork := by
  unfold Host.path_too_big_local Host.pathTooBigLocalWork
  bound_done_split

end fictionet_layer_ip.Counted
