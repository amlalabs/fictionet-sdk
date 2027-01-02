import IpWork.RoomKept
import IpWork.V4Send
import IpWork.CutToFitCapacity
import IpWork.ArrayViewFrame
import IpWork.NestedAddressCalls
import FictionetLayerIpCounted.v4_broadcast_of
import IpWork.ArenaReadWork
import IpWork.ProtocolHelpers
import IpWork.ReadV6Helpers
import FictionetLayerIp.Groups.v4_timed_out
import FictionetLayerIpCounted.v4_Cast4
import FictionetLayerIpCounted.v4_is_icmp_error
import FictionetLayerIpCounted.v4_timed_out

/-! # Work of the end of an IPv4 reassembly -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.v4.may_report4
counted_work fictionet_layer_ip.Counted.v4.is_icmp_error

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The ring with room made for the report holds as many messages, in order. -/
private theorem v4.sends_after_room (waits : icmp.Icmp.Waits mem host.icmp) {kept len : Usize} {room : Bool} {ring} {cost : Nat}
    (run : (icmp.Icmp.make_room mem host.icmp kept len).run = ok ((room, ring), cost)) (ends : U32 × U32)
    (message : fictionet_proto_ip.icmp.Message) (data : Slice U8) :
    Bounded (v4.send mem { host with icmp := ring } ends message data)
      (21000 + 1000 * data.length + icmp.Icmp.slotBound host.icmp.len.val + 40 * (host.v4_len.val + host.routes4_len.val)) := by
  obtain ⟨kept, len⟩ := icmp.Icmp.make_room_keeps run
  rw [← len]
  exact v4.send_work (host := { host with icmp := ring }) (kept.waits waits) ends message data

theorem v4.timed_out_capacity_work (waits : icmp.Icmp.Waits mem host.icmp)
    (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) (N : Nat)
    (hSize : ∀ bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref gathered.memory = ok bytes → bytes.length ≤ N) :
    Bounded (v4.timed_out mem host gathered at_)
      (100000 + 3000 * N + roomForAnswerBound host.icmp.len.val + 200 * host.v4_len.val + 100 * host.routes4_len.val +
        host.v4_len.val * (44 + 16 * host.v4_len.val + 9 * host.routes4_len.val) +
        host.v4_len.val * (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val) +
        (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val)) := by
  have hUnit := reasm.Reassembly.unit_capacity mem gathered at_ N hSize
  have hCut := v4.cut_to_fit_capacity mem
  have send := fun kept len room ring cost run => v4.sends_after_room waits (kept := kept) (len := len) (room := room) (ring := ring)
    (cost := cost) run
  have slot : icmp.Icmp.slotBound host.icmp.len.val ≤ roomForAnswerBound host.icmp.len.val := by
    unfold icmp.Icmp.slotBound roomForAnswerBound; rw [Nat.mul_add]; omega
  generalize icmp.Icmp.slotBound host.icmp.len.val = slotWork at send slot
  generalize roomForAnswerBound host.icmp.len.val = roomWork at slot ⊢
  unfold v4.timed_out
  bound_walk_split
  all_goals
    bound_prep
    try simp_all only
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    clear hCut hUnit hSize send
    try simp only [Nat.mul_add, Nat.sub_sub] at *
    try refine Nat.le_sub_of_add_le ?_
    omega

end fictionet_layer_ip.Counted
