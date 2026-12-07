import FictionetLayerTcp
import Library

/-! An abort closes the row, clears the buffers, and owes a reset in the states that send one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

def abortSendsReset : conn.State → Bool
  | .SynReceived | .Established | .FinWait1 | .FinWait2 | .CloseWait => true
  | _ => false

def abortPayload (row : conn.Conn B E) : Result (conn.Agreed × conn.Sending × conn.Settings × conn.Reset) := do
  if abortSendsReset row.incarnation.state then
    let tos ← lift (row.settings.tos &&& 252#u8)
    let (stamps, present) ← match row.incarnation.agreed.stamps with
      | .Off => ok (conn.Stamps.Off, false)
      | .On => ok (conn.Stamps.On, true)
    let ts ← if present then
      conn.Conn.tx_tsval bufferRef bufferMut runsRef runsMut
        { row with incarnation.agreed.stamps := stamps }
      else ok 0#u32
    let sequence ← if row.incarnation.send.max > row.incarnation.send.iss then
      seq.wire row.incarnation.send.max else ok 0#u32
    ok ({ row.incarnation.agreed with stamps }, row.incarnation.send, row.settings,
      .Owed row.incarnation.ends sequence tos row.settings.hop_limit present ts 0#u32)
  else ok (row.incarnation.agreed, row.incarnation.send, row.settings, row.reset)

def abortPrepared (row : conn.Conn B E) (agreed : conn.Agreed) (send : conn.Sending)
    (settings : conn.Settings) (reset : conn.Reset) : conn.Conn B E :=
  { row with incarnation := { row.incarnation with agreed, send }, settings, reset }

inductive AbortRun (row : conn.Conn B E) :
    core.result.Result Unit user.CallError × conn.Conn B E → Prop where
  | refused {error : user.CallError}
      (refusal : user.Conn.abort_refusal row = ok (some error)) :
      AbortRun row (.Err error, row)
  | aborted {agreed : conn.Agreed} {send : conn.Sending} {settings : conn.Settings} {reset : conn.Reset}
      {closed : conn.Conn B E} {sendBuffer recvBuffer : ring.Ring B} {early : assemble.Runs E}
      (refusal : user.Conn.abort_refusal row = ok none)
      (payload : abortPayload bufferRef bufferMut runsRef runsMut row = ok (agreed, send, settings, reset))
      (close : arrive.Conn.close_row bufferRef bufferMut runsRef runsMut
        (abortPrepared row agreed send settings reset) = ok closed)
      (clearSend : ring.Ring.clear bufferRef bufferMut closed.send_buffer = ok sendBuffer)
      (clearReceive : ring.Ring.clear bufferRef bufferMut closed.recv_buffer = ok recvBuffer)
      (clearEarly : assemble.Runs.clear runsRef runsMut closed.early = ok early) :
      AbortRun row (.Ok (), { closed with send_buffer := sendBuffer, recv_buffer := recvBuffer, early })

theorem abort_eq (row : conn.Conn B E) :
  user.Conn.abort bufferRef bufferMut runsRef runsMut row =
      (do
        let refusal ← user.Conn.abort_refusal row
        match refusal with
        | some error => ok (.Err error, row)
        | none =>
          let (agreed, send, settings, reset) ← abortPayload bufferRef bufferMut runsRef runsMut row
          let closed ← arrive.Conn.close_row bufferRef bufferMut runsRef runsMut
            (abortPrepared row agreed send settings reset)
          let sendBuffer ← ring.Ring.clear bufferRef bufferMut closed.send_buffer
          let recvBuffer ← ring.Ring.clear bufferRef bufferMut closed.recv_buffer
          let early ← assemble.Runs.clear runsRef runsMut closed.early
          ok (.Ok (), { closed with send_buffer := sendBuffer, recv_buffer := recvBuffer, early })) := by
    unfold user.Conn.abort abortPayload abortPrepared
    congr 1
    funext refusal
    cases refusal with
    | some => rfl
    | none =>
      cases row.incarnation.state <;>
        simp only [abortSendsReset, lift, bind_ok, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem abort_effect (row : conn.Conn B E) (answer : core.result.Result Unit user.CallError × conn.Conn B E) :
    user.Conn.abort bufferRef bufferMut runsRef runsMut row = ok answer ↔
      AbortRun bufferRef bufferMut runsRef runsMut row answer := by
  rw [abort_eq]
  constructor
  · intro run
    obtain ⟨refusal, decision, next⟩ := Library.bind_ok_inv run
    cases refusal with
    | some error =>
      cases Library.ok_inj next
      exact .refused decision
    | none =>
      obtain ⟨⟨_, _, _, _⟩, payload, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, close, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, clearSend, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, clearReceive, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, clearEarly, next⟩ := Library.bind_ok_inv next
      cases Library.ok_inj next
      exact .aborted decision payload close clearSend clearReceive clearEarly
  · intro run
    cases run with
    | refused decision => simp only [decision, bind_ok]
    | aborted decision payload close clearSend clearReceive clearEarly =>
      simp only [decision, payload, close, clearSend, clearReceive, clearEarly, bind_ok, uncurry_apply_pair]

end TcpEffect
