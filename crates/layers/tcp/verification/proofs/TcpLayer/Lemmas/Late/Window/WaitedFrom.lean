import TcpLayer.Effect.Output.WaitFrom
import TcpLayer.Effect.Output.Constants
import TcpLayer.Lemmas.Late.Window.Open

/-! # `wait_from` keeps the clause on what waits for the window

It moves the persist timer only forward, for what waits in the log too, to one persist timeout after `since`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {P : Prop} {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {row : conn.Conn Bf Rn}

theorem WindowWaits.waitedFrom {since : U64} (kept : WindowWaits row inc.agreed (entries inc.log))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (wf : HasFourTuple row.state → ConnectedRowWfWith laws P row)
    (syn : row.state = .SynSent → row.send.una = row.send.iss)
    (went : HasFourTuple row.state → ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (past : HasFourTuple row.state → row.send.una = row.send.max → since.val ≤ row.now.val) :
    WindowWaits (TcpEffect.waitedFrom row since) inc.agreed (entries inc.log) := by
  unfold TcpEffect.waitedFrom
  rcases TcpEffect.waitTimersFrom_cases row since with same | ⟨settled, unprobed, -, acked, waits, sooner, moved⟩
  · rw [same]; exact kept
  rw [moved]
  have soon {shut : Bool} (rested : RestedWith shut inc.agreed (entries inc.log)) :
      (TcpEffect.persistFrom row since).val ≤ row.now.val + (TcpEffect.persistMsOf row (TcpEffect.rtoMs row)).val :=
    (TcpEffect.persistFrom_le row since).trans (Nat.add_le_add_right (past (rested.four matched) settled.symm) _)
  refine kept.of_frame id (persist := .inr ⟨Nat.le_of_lt sooner, fun live waiting => ?_, fun _ rested none_ => ?_,
      fun live rested => .inl ((soon rested).trans ?_)⟩)
    (opening := fun opens => absurd (congrArg UScalar.val (syn opens)) (Nat.ne_of_gt acked))
  · have rested : RestedWith true inc.agreed (entries inc.log) := ⟨⟨waiting.1.1, waiting.1.2.1⟩, waiting.2⟩
    have four := rested.four matched
    have zero : row.incarnation.send.window = 0#u64 :=
      of_decide_eq_true ((regime matched four (wf four) live acked).symm.trans waiting.2)
    have soon := soon rested
    rw [show TcpEffect.persistMsOf row (TcpEffect.rtoMs row) = TcpEffect.rtoMs row by simp [TcpEffect.persistMsOf, zero]] at soon
    exact (kept.closed live waiting).frame rfl
      { ready := id, persist := .inr ⟨unprobed, .inr soon, .inl (Nat.le_of_lt sooner)⟩ }
  · have four := rested.four matched
    exact absurd (TcpLayerNothingLeft.dataWaits_of_waits matched four (wf four) rested.1 (went four)
      ((TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mp waits)) none_
  · have four := rested.four matched
    exact (Nat.add_le_add_left (TcpEffect.persistMsOf_open (rested.window matched four (wf four) live) _) _).trans
      (le_max_right _ _)

end TcpLayerTopInv
