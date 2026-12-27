import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Lemmas.Late.RowWake
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts

/-! # A row whose first SYN did not go plans it -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}

/-- SND.NXT at ISS: the SYN of SYN-SENT, or the SYN,ACK of any other state but TIME-WAIT. -/
theorem plans_first_syn (four : HasFourTuple row.state) (timed : row.state ≠ .TimeWait)
    (atIss : row.send.next = row.send.iss) : Plans mem row := by
  rintro p plan rfl
  by_cases syn : row.state = .SynSent ∨ row.state = .SynReceived
  · exact TcpLayerTopTimersProgress.plan_nothing_not_initial_syn mem row plan syn atIss
  have opened : TcpEffect.Opened row.incarnation.state := by
    change TcpEffect.Opened row.state
    cases state : row.state <;> simp_all [HasFourTuple, TcpEffect.Opened]
  change output.Conn.plan _ _ _ _ row = ok .Nothing at plan
  rw [TcpEffect.plan_of_opened _ _ _ _ opened, TcpEffect.plan_open_at_iss _ _ _ _ atIss] at plan
  cases TcpLayerScoreboard.ok_inj plan

end TcpLayerLetGo
