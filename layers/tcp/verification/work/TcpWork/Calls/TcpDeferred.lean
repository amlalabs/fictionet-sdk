import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_deferred
import TcpWork.Calls.AliveConnPutOff

/-! # Work of `deferred`

The clock stepped and the chosen row's segment put off
(`alive.Conn.put_off.work`), a fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.deferred.work {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (self : Tcp M Bf Rn Rw Ow) (now : Std.U64) :
    Bounded (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem self now) 32 := by
  have mark := @alive.Conn.put_off.work Bf Rn
  have first : output.Conn.arm_deferred_first.cost ≤ 9 := by decide
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Tcp.deferred_chosen
  generalize @alive.Conn.put_off Bf Rn = put at mark ⊢
  bound_done

end fictionet_layer_tcp.Counted
