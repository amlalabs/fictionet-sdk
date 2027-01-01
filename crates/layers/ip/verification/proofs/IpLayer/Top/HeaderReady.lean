import IpLayer.Effect.Ip.Header

/-! # IP's header for a unit is the one the host finds, and asking for it changes nothing -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem header_ready {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {answer : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal} :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header mem ip send = ok (answer, next) ↔
      Host.header_for mem ip.host send = ok answer ∧ next = ip :=
  IpEffect.header_effect mem ip next send answer

/-- `header_ready` as an equation. -/
theorem header_run (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header mem ip send =
      Std.bind (Host.header_for mem ip.host send) fun answer => ok (answer, ip) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
  rfl

end IpLayerTop
