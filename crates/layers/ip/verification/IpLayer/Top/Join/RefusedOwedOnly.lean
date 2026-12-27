import IpLayer.Top.Report4
import IpLayer.Top.Join.HostParts
import FictionetLayerIp.Groups.v4_taken
import FictionetLayerIp.Groups.v6_refused
import FictionetLayerIp.Groups.v4_refused

/-! # A refusal's answer changes only what the host owes

`v4::refused` and `v6::refused` (`crates/layers/ip/src/v4.rs`, `v6.rs`) write the
ICMP error rate limits (`limit4`, `limit`) and the queue of ICMP messages
owed (`icmp`), and no other field of the host: the host they answer is the
one they were given owing what it now owes (`v4_refused_owed`,
`v6_refused_owed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem v4_send_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e : U32 × U32)
    (m : fictionet_proto_ip.icmp.Message) (d : Slice U8) :
    v4.send mem h e m d = Std.bind (v4.send mem h e m d) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v4.send
  frame_steps

theorem v4_report_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (hd : fictionet_proto_ip.ipv4.Header)
    (d : Slice U8) (error : fictionet_proto_ip.icmp.Message) :
    v4.report mem h now cast hd d error =
      Std.bind (v4.report mem h now cast hd d error) (fun r => ok (withOwed h (hostOwed r))) := by
  exact IpLayerV4.v4_report_keeps (fun r => withOwed h (hostOwed r)) now cast hd d error
    rfl (fun _ => rfl) (fun _ _ _ => v4_send_owed _ _ _ _ _)

theorem v4_refused_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (pk : Slice U8) (why : Refused) :
    v4.refused mem h now cast pk why =
      Std.bind (v4.refused mem h now cast pk why) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v4.refused
  frame_steps closing (v4_report_owed _ _ _ _ _ _ _)

theorem v6_send_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e : U128 × U128)
    (m : fictionet_proto_ip.icmp.Message) (d : Array (Slice U8) 3#usize) (room : Usize) :
    v6.send mem h e m d room =
      Std.bind (v6.send mem h e m d room) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v6.send
  frame_steps

theorem v6_report_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (invoking : Array (Slice U8) 3#usize)
    (report : v6.Report6) :
    v6.report mem h now cast invoking report =
      Std.bind (v6.report mem h now cast invoking report) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v6.report
  frame_steps closing (v6_send_owed _ _ _ _ _ _)

theorem v6_refused_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (pk : Slice U8) (why : Refused) :
    v6.refused mem h now cast pk why =
      Std.bind (v6.refused mem h now cast pk why) (fun r => ok (withOwed h (hostOwed r))) := by
  unfold v6.refused
  frame_steps closing (v6_report_owed _ _ _ _ _ _)

end IpLayerTop
