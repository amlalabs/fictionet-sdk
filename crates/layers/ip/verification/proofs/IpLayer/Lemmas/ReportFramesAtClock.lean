import IpLayer.Top.Join.OwedSameLimit4
import IpLayer.Lemmas.NativeReportRoom
import FictionetLayerIp.Groups.v4_timed_out
import FictionetLayerIp.Groups.v6_timed_out
import FictionetLayerIp.Groups.v6_Problem

/-! # The clock of a report whose call time has already been reached -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerTop Machines

set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

private theorem v6_report_same_limit4_at_clock (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (invoking : Array (Slice U8) 3#usize) (report : v6.Report6)
    (clock : (callNow now).val ≤ h.now.val) :
    v6.report mem h now cast invoking report =
      Std.bind (v6.report mem h now cast invoking report) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v6.report
  rw [room_for_error_readback_at_clock (mem := mem) h now clock]
  frame_steps closing (v6_send_same_limit4 _ _ _ _ _)

theorem v4_timed_out_at_clock_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize)
    (clock : (callNow now).val ≤ h.now.val) :
    v4.timed_out mem h gathered at_ now =
      Std.bind (v4.timed_out mem h gathered at_ now) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v4.timed_out
  rw [room_for_error_readback_at_clock (mem := mem) h now clock]
  frame_steps closing (v4_send_same_limit4 _ _ _ _ _)

theorem v6_timed_out_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize)
    (clock : (callNow now).val ≤ h.now.val) :
    v6.timed_out mem h gathered at_ now =
      Std.bind (v6.timed_out mem h gathered at_ now) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v6.timed_out
  frame_steps closing (v6_report_same_limit4_at_clock _ _ _ _ _ _ clock)

theorem v6_parameter_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (problem : v6.Problem) (clock : (callNow now).val ≤ h.now.val) :
    v6.parameter mem h now cast p problem =
      Std.bind (v6.parameter mem h now cast p problem) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v6.parameter
  frame_steps closing (v6_report_same_limit4_at_clock _ _ _ _ _ _ clock)

end IpLayerMoves
