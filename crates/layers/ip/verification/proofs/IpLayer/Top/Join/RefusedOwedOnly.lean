import IpLayer.Lemmas.NativeReportRoom
import IpLayer.Top.HostReading
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Top.Join.HostParts
import FictionetLayerIp.Groups.v4_taken
import FictionetLayerIp.Groups.v6_refused
import FictionetLayerIp.Groups.v4_refused

/-! # A refusal's answer changes only what the host owes

`v4::refused` and `v6::refused` (`crates/layers/ip/src/v4.rs`, `v6.rs`) write the
ICMP error rate limits (`limit4`, `limit`) and the queue of ICMP messages
owed (`icmp`), and may advance the clock while making room. At the already advanced clock, the host they
answer is the one they were given owing what it now owes (`v4_refused_owed`,
`v6_refused_owed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip Machines
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem v4_reply_to_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e : U32 × U32) (hop : fictionet_core.addresses.Address)
    (m : fictionet_proto_ip.icmp.Message) (d : Slice U8) :
    v4.reply_to mem h e hop m d = Std.bind (v4.reply_to mem h e hop m d) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v4.reply_to
  frame_steps

/-- A refusal uses the time of the tick that dispatched it. -/
theorem _root_.IpLayerMoves.host_tick_reached
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64}
    (ran : Host.tick mem h now = ok (t, h')) : (callNow t).val ≤ h'.now.val := by
  rw [(IpLayerMoves.host_tick_moves ran).2, callNow_val]
  exact Nat.min_le_left _ _

theorem v4_send_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e : U32 × U32)
    (m : fictionet_proto_ip.icmp.Message) (d : Slice U8) :
    v4.send mem h e m d = Std.bind (v4.send mem h e m d) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v4.send
  frame_steps closing (v4_reply_to_owed _ _ _ _ _ _)

theorem v4_report_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast × Bool) (hd : fictionet_proto_ip.ipv4.Header)
    (d : Slice U8) (error : fictionet_proto_ip.icmp.Message)
    (clock : (callNow now).val ≤ h.now.val) :
    v4.report mem h now cast hd d error =
      Std.bind (v4.report mem h now cast hd d error) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v4.report
  obtain ⟨cast, _ | _⟩ := cast
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]
    rw [IpLayerMoves.room_for_answer_readback_at_clock (mem := mem) h now clock]
    frame_steps closing (v4_reply_to_owed _ _ _ _ _ _)

theorem v4_refused_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (own : Bool) (pk : Slice U8) (why : Refused)
    (clock : (callNow now).val ≤ h.now.val) :
    v4.refused mem h now cast own pk why =
      Std.bind (v4.refused mem h now cast own pk why) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v4.refused
  frame_steps closing (v4_report_owed _ _ _ _ _ _ _ clock)

theorem v6_send_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e : U128 × U128)
    (m : fictionet_proto_ip.icmp.Message) (d : Array (Slice U8) 3#usize) :
    v6.send mem h e m d =
      Std.bind (v6.send mem h e m d) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v6.send
  frame_steps

theorem v6_report_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (invoking : Array (Slice U8) 3#usize)
    (report : v6.Report6) (clock : (callNow now).val ≤ h.now.val) :
    v6.report mem h now cast invoking report =
      Std.bind (v6.report mem h now cast invoking report) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v6.report
  rw [IpLayerMoves.room_for_answer_readback_at_clock (mem := mem) h now clock]
  frame_steps closing (v6_send_owed _ _ _ _ _)

theorem v6_refused_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (pk : Slice U8) (why : Refused)
    (clock : (callNow now).val ≤ h.now.val) :
    v6.refused mem h now cast pk why =
      Std.bind (v6.refused mem h now cast pk why) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v6.refused
  frame_steps closing (v6_report_owed _ _ _ _ _ _ clock)

end IpLayerTop
