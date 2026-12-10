import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_unblocked

/-! # `Ip::unblocked`, the one place proofs read it

`unblocked` clears the deferral (`deferred_at := u64::MAX`) and changes
nothing else. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ip_unblocked_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem s =
      ok { s with deferred_at := core.num.U64.MAX } := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
  rfl

end IpEffect
