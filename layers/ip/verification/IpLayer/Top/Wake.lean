import IpLayer.Effect.Ip.Wake

/-! # IP's wake against its timers -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- No ICMP message to send, no IPv4 identification to wait for, and the reassembly and resolution
timers after 0: the wake is after 0. -/
theorem wake_later (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (icmp : s.host.icmp.len = 0#usize) (ident : s.host.ident4_wake = 0#u64) (want : 0 < s.host.want_wake.val)
    (reasm : 0 < s.reasm.earliest.val) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧ 0 < w.val := by
  obtain ⟨w, run, value⟩ := IpEffect.ip_wake_quiet mem s (congrArg UScalar.val icmp)
  have none_ : IpEffect.identificationWake s.host.ident4_wake = U64.max := by rw [ident]; rfl
  have some_ : 0 < U64.max := by scalar_tac
  exact ⟨w, run, by rw [value, none_]; omega⟩

#print axioms wake_later

end IpLayerTop
