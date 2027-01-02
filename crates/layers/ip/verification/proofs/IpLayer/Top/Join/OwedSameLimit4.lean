import IpLayer.Lemmas.NativeReportRoom
import IpLayer.Top.Join.HostParts
import FictionetLayerIp.Groups.v4_send
import FictionetLayerIp.Groups.v6_refused

/-! # What sends an ICMP message and leaves the IPv4 error rate limit

`v4::reply_to`, `v4::send`, `v6::send`, `v6::report` and `v6::refused` (`crates/layers/ip/src/v4.rs`, `v6.rs`)
write the ICMPv6 error rate limit, the queue of ICMP messages owed and its identification counters.
Checking for room can advance the host clock. Only `v4::report` counts in `limit4`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem v4_reply_to_same_limit4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e : U32 × U32) (hop : fictionet_core.addresses.Address)
    (m : fictionet_proto_ip.icmp.Message) (d : Slice U8) :
    v4.reply_to mem h e hop m d =
      Std.bind (v4.reply_to mem h e hop m d) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v4.reply_to
  frame_steps

theorem v4_send_same_limit4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e : U32 × U32)
    (m : fictionet_proto_ip.icmp.Message) (d : Slice U8) :
    v4.send mem h e m d = Std.bind (v4.send mem h e m d) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v4.send
  frame_steps closing (v4_reply_to_same_limit4 _ _ _ _ _ _)

theorem v6_send_same_limit4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e : U128 × U128)
    (m : fictionet_proto_ip.icmp.Message) (d : Array (Slice U8) 3#usize) :
    v6.send mem h e m d =
      Std.bind (v6.send mem h e m d) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v6.send
  frame_steps

theorem v6_report_same_limit4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (invoking : Array (Slice U8) 3#usize)
    (report : v6.Report6) :
    v6.report mem h now cast invoking report =
      Std.bind (v6.report mem h now cast invoking report) (fun r => ok (withOwedSameLimit4 { h with now := r.now } r)) := by
  unfold v6.report
  rw [IpLayerMoves.room_for_answer_readback (mem := mem) h now]
  frame_steps closing (IpLayerMoves.owed_frame_after_clock (v6_send_same_limit4 _ _ _ _ _) (fun _ => rfl))

/-- A Time Exceeded has a place of its own, so the clock stays. -/
theorem v6_report_timeout_same_limit4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (invoking : Array (Slice U8) 3#usize)
    (error : fictionet_proto_ip.icmp.Message) (group : Bool) :
    v6.report mem h now cast invoking { error, group, timeout := true } =
      Std.bind (v6.report mem h now cast invoking { error, group, timeout := true })
        (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v6.report
  simp only [↓reduceIte]
  frame_steps closing (v6_send_same_limit4 _ _ _ _ _)

theorem v6_refused_same_limit4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (pk : Slice U8) (why : Refused) :
    v6.refused mem h now cast pk why =
      Std.bind (v6.refused mem h now cast pk why) (fun r => ok (withOwedSameLimit4 { h with now := r.now } r)) := by
  unfold v6.refused
  frame_steps closing (v6_report_same_limit4 _ _ _ _ _ _)

/-- An IPv6 datagram handed back does not count in the IPv4 error rate limit. -/
theorem v6_refused_keeps_limit4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {pk : Slice U8} {why : Refused}
    (run : v6.refused mem h now cast pk why = ok h') : h'.limit4 = h.limit4 := by
  have frame := v6_refused_same_limit4 mem h now cast pk why
  rw [run, Std.bind_ok, ok.injEq] at frame
  rw [frame]

end IpLayerTop
