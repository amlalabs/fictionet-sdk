import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_deferred
import TcpWork.Calls.AliveConnPutOff
import TcpWork.Calls.TcpTakeOwed
import TcpWork.Hosts.StepClockRows

/-! # Work of `deferred`

The clock stepped, the chosen row's first segment and the text it holds back timed, and its segment put off
(`alive.Conn.put_off.work`), a fixed number of steps. An owed reset is put off in fewer, or at the last clock taken
from the ring's `O` places (`Tcp.take_owed.work`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.deferred_chosen.work {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (self : Tcp M Bf Rn Rw Ow) {O : Nat}
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) :
    Bounded (Tcp.deferred_chosen mem self now) (103 + 6 * O) := by
  have places : ∀ e s1 c, (Tcp.step_clock mem self now).run = ok ((e, s1), c) →
      ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s1.owed = ok (places, back) →
        places.length ≤ O :=
    fun e s1 c stepped => Tcp.step_clock_owed mem self now e s1 c stepped ▸ hO
  have mark := @alive.Conn.put_off.work Bf Rn
  unfold Tcp.deferred_chosen
  generalize @alive.Conn.put_off Bf Rn = put at mark ⊢
  bound_done

theorem Tcp.deferred.work {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (self : Tcp M Bf Rn Rw Ow) {O : Nat}
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) :
    Bounded (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem self now) (104 + 6 * O) :=
  (Bounded.bind_tick (Tcp.deferred_chosen.work mem self hO now)).mono (by omega)

end fictionet_layer_tcp.Counted
