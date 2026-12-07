import FictionetLayerTcp
import Library

/-! A SEND writes text to the send queue or reports why it was refused. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

inductive SendRun (row : conn.Conn B E) (text : Slice U8) :
    core.result.Result Usize user.CallError × conn.Conn B E → Prop where
  | refused {error : user.CallError}
      (refusal : user.Conn.send_refusal row = ok (some error)) :
      SendRun row text (.Err error, row)
  | pastLimit (refusal : user.Conn.send_refusal row = ok none)
      (limit : user.Conn.send_past_limit bufferRef bufferMut runsRef runsMut row = ok true) :
      SendRun row text (.Err .InsufficientResources, row)
  | sent {count : Usize} {held : ring.Ring B}
      (refusal : user.Conn.send_refusal row = ok none)
      (limit : user.Conn.send_past_limit bufferRef bufferMut runsRef runsMut row = ok false)
      (write : ring.Ring.write bufferRef bufferMut row.send_buffer text = ok (count, held)) :
      SendRun row text (.Ok count, { row with owes := row.owes || (count > 0#usize), send_buffer := held })

theorem send_effect (row : conn.Conn B E) (text : Slice U8)
    (answer : core.result.Result Usize user.CallError × conn.Conn B E) :
    user.Conn.send bufferRef bufferMut runsRef runsMut row text = ok answer ↔
      SendRun bufferRef bufferMut runsRef runsMut row text answer := by
  unfold user.Conn.send
  constructor
  · intro run
    obtain ⟨refusal, decision, next⟩ := Library.bind_ok_inv run
    cases refusal with
    | some error =>
      cases Library.ok_inj next
      exact .refused decision
    | none =>
      obtain ⟨pastLimit, limit, next⟩ := Library.bind_ok_inv next
      cases pastLimit with
      | true =>
        cases Library.ok_inj next
        exact .pastLimit decision limit
      | false =>
        obtain ⟨_, _, write, next⟩ := Library.bind_pair_ok_inv next
        cases Library.ok_inj next
        exact .sent decision limit write
  · intro run
    cases run with
    | refused decision => simp only [decision, bind_ok]
    | pastLimit decision limit => simp only [decision, limit, bind_ok, ↓reduceIte]
    | sent decision limit write =>
      simp only [decision, limit, write, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]

end TcpEffect
