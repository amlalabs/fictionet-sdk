import FictionetLayerTcp
import Library
import TcpLayer.Effect.User.TextHeld

/-! A close returns the refusal or prepares the connection to send its FIN. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

def finQueued (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation.send.fin := .Queued, owes := true }

def closePrepared (row : conn.Conn B E) : Result (conn.Conn B E) :=
  match row.incarnation.state with
  | .Listen => arrive.Conn.close_row bufferRef bufferMut runsRef runsMut row
  | .SynSent => do
    let held ← ring.Ring.clear bufferRef bufferMut row.send_buffer
    let reports := if row.send_buffer.len > 0#usize then
      { row.reports with close := .Closing, pending := true } else row.reports
    arrive.Conn.close_row bufferRef bufferMut runsRef runsMut
      { row with reports, send_buffer := held }
  | .SynReceived | .Established => do
    let next := finQueued (match row.incarnation.state with
      | .Established => { row with incarnation.state := .FinWait1 }
      | _ => row)
    let idle ← alive.Conn.idle_on bufferRef bufferMut runsRef runsMut next
    if idle then alive.Conn.arm_idle bufferRef bufferMut runsRef runsMut next else ok next
  | _ => ok (rearmedIf (takesOver (finQueued row)) (finQueued row))

def closeMarked (row : conn.Conn B E) (unsent : U64) : conn.Conn B E :=
  if unsent = 0#u64 then
    { row with incarnation.cold_mask := row.incarnation.cold_mask &&& (~~~ conn.COLD_IW), changed := true }
  else { row with changed := true }

def closeFinish (row : conn.Conn B E) (remaining : U64) :
    Result (core.result.Result Unit user.CallError × conn.Conn B E) := do
  if remaining = 0#u64 then
    let mask ← lift (~~~ conn.COLD_IW)
    let cold ← lift (row.incarnation.cold_mask &&& mask)
    ok (.Ok (), { row with incarnation.cold_mask := cold, changed := true })
  else ok (.Ok (), { row with changed := true })

theorem close_finish_eq (row : conn.Conn B E) (remaining : U64) :
    closeFinish row remaining = ok (.Ok (), closeMarked row remaining) := by
  unfold closeFinish closeMarked
  split <;> simp only [lift, bind_ok]

inductive CloseRun (row : conn.Conn B E) :
    core.result.Result Unit user.CallError × conn.Conn B E → Prop where
  | refused {error : user.CallError}
      (refusal : user.Conn.close_refusal row = ok (some error)) :
      CloseRun row (.Err error, row)
  | closed {next : conn.Conn B E} {unsent : U64}
      (refusal : user.Conn.close_refusal row = ok none)
      (prepared : closePrepared bufferRef bufferMut runsRef runsMut row = ok next)
      (remaining : conn.Conn.unsent bufferRef bufferMut runsRef runsMut next = ok unsent) :
      CloseRun row (.Ok (), closeMarked next unsent)

theorem close_eq (row : conn.Conn B E) :
  user.Conn.close bufferRef bufferMut runsRef runsMut row =
      (do
        let refusal ← user.Conn.close_refusal row
        match refusal with
        | some error => ok (.Err error, row)
        | none =>
          let prepared ← closePrepared bufferRef bufferMut runsRef runsMut row
          let remaining ← conn.Conn.unsent bufferRef bufferMut runsRef runsMut prepared
          closeFinish prepared remaining) := by
    unfold user.Conn.close closeFinish
    congr 1
    funext refusal
    cases refusal with
    | some => rfl
    | none =>
      by_cases queued : row.send_buffer.len > 0#usize <;>
        cases state : row.incarnation.state <;>
        simp [state, queued, closePrepared, finQueued, text_held_eq, takesOver, probing, TcpLayerIdleOn.idleOn, waitsWith, finUnsent]

theorem close_effect (row : conn.Conn B E) (answer : core.result.Result Unit user.CallError × conn.Conn B E) :
    user.Conn.close bufferRef bufferMut runsRef runsMut row = ok answer ↔
      CloseRun bufferRef bufferMut runsRef runsMut row answer := by
  rw [close_eq]
  constructor
  · intro run
    obtain ⟨refusal, decision, next⟩ := Library.bind_ok_inv run
    cases refusal with
    | some error =>
      cases Library.ok_inj next
      exact .refused decision
    | none =>
      obtain ⟨_, prepared, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, remaining, next⟩ := Library.bind_ok_inv next
      rw [close_finish_eq] at next
      cases Library.ok_inj next
      exact .closed decision prepared remaining
  · intro run
    cases run with
    | refused decision => simp only [decision, bind_ok]
    | closed decision prepared remaining => simp only [decision, prepared, remaining, bind_ok, close_finish_eq]

end TcpEffect
