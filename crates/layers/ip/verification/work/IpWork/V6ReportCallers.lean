import IpWork.V6ReportCapacity
import IpWork.ArenaReadWork
import IpWork.ProtocolHelpers
import FictionetLayerIpCounted.v6_Problem
import FictionetLayerIp.Groups.v6_timed_out
import FictionetLayerIpCounted.v6_timed_out

/-! # Work composition from actual reporting and storage bounds -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem v6.parameter_capacity_work (waits : icmp.Icmp.Waits mem host.icmp) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (problem : v6.Problem) :
    Bounded (v6.parameter mem host now cast p problem)
      (20000 + 1000 * p.length + v6.reportBound host.v6_len.val host.routes6_len.val + roomForAnswerBound host.icmp.len.val) := by
  have report := v6.report_capacity_work waits
  unfold v6.parameter
  bound_done_split

/-- A host of the same tables that owes no more messages reports with the same work. -/
theorem v6.parameter_after (waits : icmp.Icmp.Waits mem host.icmp) {after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (kept : HostKept mem 0 host after) (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (problem : v6.Problem) :
    Bounded (v6.parameter mem after now cast p problem)
      (20000 + 1000 * p.length + v6.reportBound host.v6_len.val host.routes6_len.val + roomForAnswerBound host.icmp.len.val) := by
  have work := v6.parameter_capacity_work (kept.waits waits) now cast p problem
  rw [kept.v6, kept.routes6] at work
  exact work.mono (Nat.add_le_add_left (roomForAnswerBound_mono kept.owed) _)

theorem v6.timed_out_capacity_work (waits : icmp.Icmp.Waits mem host.icmp) (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (at_ : Usize) (now : U64) (N : Nat)
    (hSize : ∀ bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref gathered.memory = ok bytes → bytes.length ≤ N) :
    Bounded (v6.timed_out mem host gathered at_ now)
      (20000 + 20 * N + v6.reportBound host.v6_len.val host.routes6_len.val + roomForAnswerBound host.icmp.len.val) := by
  have unit := reasm.Reassembly.unit_capacity mem gathered at_ N hSize
  have report := v6.report_capacity_work waits
  unfold v6.timed_out
  bound_done_split

end fictionet_layer_ip.Counted
