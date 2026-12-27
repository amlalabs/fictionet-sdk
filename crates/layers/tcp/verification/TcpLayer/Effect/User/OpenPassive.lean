import FictionetLayerTcp
import Library

/-! A passive open resets the settings and enters LISTEN on `port`, keeping the
port in `listener_port`, or returns the refusal. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (bufferRef : core.convert.AsRef B (Slice U8)) (bufferMut : core.convert.AsMut B (Slice U8))
  (runsRef : core.convert.AsRef E (Slice assemble.Run)) (runsMut : core.convert.AsMut E (Slice assemble.Run))

def passiveInitialState (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation.idle := .Off, incarnation.soft_error := none, incarnation.wait_v6 := 0#u128 }

def passiveRow (row : conn.Conn B E) (port : U16) (bound : conn.Bound) (generation : U64) :
    conn.Conn B E :=
  { row with
    incarnation := { row.incarnation with
      ends := { row.incarnation.ends with local_port := port, remote_port := 0#u16 }
      opened := .Passive }
    recovery_exit := none
    bound
    listener_port := some port
    generation }

inductive OpenPassiveRun (row : conn.Conn B E) (port : U16) (bound : conn.Bound) (generation : U64) :
    core.result.Result Unit user.CallError × conn.Conn B E → Prop where
  | refused {error : user.CallError}
      (refusal : user.Conn.open_passive_refusal row = ok (some error)) :
      OpenPassiveRun row port bound generation (.Err error, row)
  | listening {reset refreshed next : conn.Conn B E}
      (refusal : user.Conn.open_passive_refusal row = ok none)
      (resetSettings : user.Conn.reset_settings bufferRef bufferMut runsRef runsMut { row with orphaned := false } = ok reset)
      (refreshColdMask : conn.Conn.refresh_cold_mask bufferRef bufferMut runsRef runsMut
        (passiveInitialState reset) = ok refreshed)
      (listenAgain : arrive.Conn.listen_again bufferRef bufferMut runsRef runsMut
        (passiveRow refreshed port bound generation) = ok next) :
      OpenPassiveRun row port bound generation (.Ok (), next)

theorem open_passive_eq (row : conn.Conn B E) (port : U16) (bound : conn.Bound) (generation : U64) :
    user.Conn.open_passive bufferRef bufferMut runsRef runsMut row port bound generation =
      (do
        let refusal ← user.Conn.open_passive_refusal row
        match refusal with
        | some error => ok (.Err error, row)
        | none =>
          let reset ← user.Conn.reset_settings bufferRef bufferMut runsRef runsMut { row with orphaned := false }
          let refreshed ← conn.Conn.refresh_cold_mask bufferRef bufferMut runsRef runsMut
            (passiveInitialState reset)
          let next ← arrive.Conn.listen_again bufferRef bufferMut runsRef runsMut
            (passiveRow refreshed port bound generation)
          ok (.Ok (), next)) := by
  unfold user.Conn.open_passive
  congr 1
  funext refusal
  cases refusal <;> rfl

theorem open_passive_effect (row : conn.Conn B E) (port : U16) (bound : conn.Bound) (generation : U64)
    (answer : core.result.Result Unit user.CallError × conn.Conn B E) :
    user.Conn.open_passive bufferRef bufferMut runsRef runsMut row port bound generation = ok answer ↔
      OpenPassiveRun bufferRef bufferMut runsRef runsMut row port bound generation answer := by
  rw [open_passive_eq]
  constructor
  · intro run
    obtain ⟨refusal, decision, next⟩ := Library.bind_ok_inv run
    cases refusal with
    | some error =>
      cases Library.ok_inj next
      exact .refused decision
    | none =>
      obtain ⟨_, resetSettings, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, refreshColdMask, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, listenAgain, next⟩ := Library.bind_ok_inv next
      cases Library.ok_inj next
      exact .listening decision resetSettings refreshColdMask listenAgain
  · intro run
    cases run with
    | refused decision => simp only [decision, bind_ok]
    | listening decision resetSettings refreshColdMask listenAgain =>
      simp only [decision, resetSettings, refreshColdMask, listenAgain, bind_ok]

end TcpEffect
