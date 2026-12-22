import FictionetLayerTcp.Groups.user_Conn_close_refusal
import TcpLayer.Effect.Alive.FinWait2
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.User.Close
import TcpLayer.Effect.User.CloseRefusal
import Library
import FictionetLayerTcp.Groups.user_Conn_close
import FictionetLayerTcp.Groups.user_Conn_release_application

/-! Releasing application ownership closes its send side and arms the
unowned FIN-WAIT-2 deadline if the row has already reached that state. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- CLOSE reads the transport row independently of application ownership. -/
theorem close_orphaned {row next : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError} (owner : Bool)
    (run : user.Conn.close iR iM eR eM row = ok (answer, next)) :
    user.Conn.close iR iM eR eM { row with orphaned := owner } =
      ok (answer, { next with orphaned := owner }) := by
  have refusal (choice : Option user.CallError) (call : user.Conn.close_refusal row = ok choice) :
      user.Conn.close_refusal { row with orphaned := owner } = ok choice := by
    rw [close_refusal_eq] at call ⊢
    exact call
  have prepare (prepared : conn.Conn B E)
      (call : closePrepared iR iM eR eM row = ok prepared) :
      closePrepared iR iM eR eM { row with orphaned := owner } =
        ok { prepared with orphaned := owner } := by
    cases state : row.incarnation.state
    case SynSent =>
      simp only [closePrepared, state] at call ⊢
      obtain ⟨held, clear, done⟩ := Library.bind_ok_inv call
      have clear' : ring.Ring.clear iR iM ({ row with orphaned := owner } : conn.Conn B E).send_buffer =
          ok held := clear
      rw [clear', bind_ok, close_row_eq]
      rw [close_row_eq] at done
      obtain rfl := Result.ok_injective done
      rfl
    case Established | SynReceived =>
      cases idle : row.incarnation.idle <;>
        simp only [closePrepared, state, finQueued, TcpLayerIdleOn.idle_on_eq,
          TcpLayerIdleOn.idleOn, idle, bind_ok, Bool.false_eq_true, ↓reduceIte, arm_idle_eq] at call ⊢ <;>
        obtain rfl := Result.ok_injective call <;> rfl
    case Listen =>
      simp only [closePrepared, state, close_row_eq] at call ⊢
      obtain rfl := Result.ok_injective call
      rfl
    all_goals
      simp only [closePrepared, state, finQueued] at call ⊢
      obtain rfl := Result.ok_injective call
      rfl
  cases (close_effect iR iM eR eM row (answer, next)).mp run with
  | refused decision =>
    exact (close_effect iR iM eR eM _ _).mpr (.refused (refusal _ decision))
  | @closed preparedRow unsent decision prepared remaining =>
    have remaining' : conn.Conn.unsent iR iM eR eM
        { preparedRow with orphaned := owner } = ok unsent := by
      rw [conn.Conn.unsent_eq] at remaining ⊢
      exact remaining
    have keep (r : conn.Conn B E) (unsent : U64) :
        closeMarked { r with orphaned := owner } unsent =
          { closeMarked r unsent with orphaned := owner } := by
      unfold closeMarked
      split <;> rfl
    have installed : CloseRun iR iM eR eM { row with orphaned := owner }
        (.Ok (), closeMarked { preparedRow with orphaned := owner } unsent) :=
      .closed (refusal _ decision) (prepare _ prepared) remaining'
    rw [keep] at installed
    exact (close_effect iR iM eR eM _ _).mpr installed

/-- Record the loss of ownership after the ordinary CLOSE and arm FIN-WAIT-2 if reached. -/
def releasedRow (closed : conn.Conn B E) : conn.Conn B E :=
  let orphan := { closed with orphaned := true }
  if finWait2State orphan.incarnation.state then armedFinWait2 orphan else orphan

theorem release_application_eq (row : conn.Conn B E) (now : U64) :
    user.Conn.release_application iR iM eR eM row now =
      (if row.orphaned then ok row else do
        let clock ← if now > row.now then ok now else ok row.now
        let (_, closed) ← user.Conn.close iR iM eR eM { row with now := clock }
        ok (releasedRow closed)) := by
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
      simp [releasedRow, finWait2State, arm_fin_wait_2_eq, state]
    all_goals rw [← state]

theorem release_application_of_close {row closed : conn.Conn B E} {now : U64} {answer}
    (owned : row.orphaned = false)
    (call : user.Conn.close iR iM eR eM
      { row with now := if now > row.now then now else row.now } = ok (answer, closed)) :
    user.Conn.release_application iR iM eR eM row now = ok (releasedRow closed) := by
  rw [release_application_eq, owned]
  by_cases later : now > row.now
  all_goals simp [later, owned] at call
  all_goals simp [later, call]

end TcpEffect
