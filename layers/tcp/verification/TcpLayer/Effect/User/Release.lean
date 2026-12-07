import FictionetLayerTcp.Groups.user_CallError
import TcpLayer.Effect.Alive.FinWait2
import Library

/-! Releasing application ownership closes its send side and arms the
unowned FIN-WAIT-2 deadline if the row has already reached that state. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem release_application_eq (row : conn.Conn B E) (now : U64) :
    user.Conn.release_application iR iM eR eM row now =
      (if row.orphaned then ok row else do
        let clock ← if now > row.now then ok now else ok row.now
        let (_, closed) ← user.Conn.close iR iM eR eM { row with orphaned := true, now := clock }
        if finWait2State closed.incarnation.state then ok (armedFinWait2 closed) else ok closed) := by
  unfold user.Conn.release_application
  split
  · rfl
  · congr 1
    funext clock
    congr 1
    funext answer
    obtain ⟨result, closed⟩ := answer
    simp only [uncurry_apply_pair]
    cases state : closed.incarnation.state <;>
      simp [finWait2State, arm_fin_wait_2_eq]
    all_goals rw [← state]

end TcpEffect
