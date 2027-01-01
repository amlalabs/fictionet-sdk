import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Effect.Tcp.LayerUnsentNotRow

/-! # At the clock's ceiling a deferred head reset is an unsent one

`deferred_eq_unsent_ceiling`: when the segment `prepare` offered is the owed
head reset and the time the move runs at (`effNow s now`) is at the clock's
ceiling, `deferred` is `unsent` with any refusal: no later time comes to wait
for, so the reply is dropped (`deferred_chosen_reset_ceiling`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem deferred_eq_unsent_ceiling {s : Tcp M Bf Rn Rw Ow} {now : U64}
    (f : fictionet_interface_datagrams.SendRefusal)
    (hp : s.prepared = .Reset) (ceil : ¬ (effNow s now).val < seq.FAR.val - 1) :
    (tcpTakes mem).LayerInst.deferred s now = (tcpTakes mem).LayerInst.unsent s now f := by
  change Tcp.deferred_chosen mem s now =
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s now f
  rw [TcpEffect.Tcp.layer_unsent_not_row mem s now f (fun r h => by rw [hp] at h; cases h)]
  exact TcpLayerTopTimersChosen.deferred_chosen_reset_ceiling mem s now hp (by omega)

#print axioms deferred_eq_unsent_ceiling

end TcpLayerNoHangs
