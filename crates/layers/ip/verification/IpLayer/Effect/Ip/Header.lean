import FictionetLayerIp
import CodecMeaning

/-! # `Ip::header`, read through its spec -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip::header` answers what `Host::header_for` answers, and changes nothing. -/
theorem header_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (send : fictionet_interface_datagrams.IpSend U32 Unit)
    (answer : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem ip send = ok (answer, next) ↔
      Host.header_for mem ip.host send = ok answer ∧ next = ip := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  constructor
  · intro header
    obtain ⟨found, asked, same⟩ := CodecMeaning.bind_eq_ok header
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj same)
    exact ⟨asked, rfl⟩
  · rintro ⟨asked, rfl⟩
    rw [asked, bind_ok]

end IpEffect
