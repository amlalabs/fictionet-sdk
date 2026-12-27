import FictionetEngineDhcp.Groups.Client_elapsed
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_emit_selected
import FictionetEngineDhcp.Groups.Client_message

/-! # `Client::emit_selected`, the one place proofs read it

Form: Run + iff (`EmitSelectedRun`, `emit_selected_effect`), one outcome.
`emit_selected` queues the message of `kind` (`Client.message`) with the
'xid' the client selected for it (`Client.push`), as DHCPDECLINE and
DHCPRELEASE carry (RFC 2131 Table 5). `emit_selected_effect` is the only
proof that unfolds `Client.emit_selected`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::emit_selected`. -/
inductive EmitSelectedRun (c : Client B M V D W S OFFERS OUT) (kind : Kind) (xid : U32) :
    Client B M V D W S OFFERS OUT → Prop
  | run {send : Send} {c₁ : Client B M V D W S OFFERS OUT}
      (message : Client.message asRef cl inst c kind = ok send)
      (push : Client.push asRef cl inst c (.Send { send with xid := xid }) = ok c₁) :
      EmitSelectedRun c kind xid c₁

/-- The effect lemma of `Client::emit_selected`. -/
theorem emit_selected_effect (c : Client B M V D W S OFFERS OUT) (kind : Kind) (xid : U32)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.emit_selected asRef cl inst c kind xid = ok c' ↔
      EmitSelectedRun asRef cl inst c kind xid c' := by
  unfold Client.emit_selected
  constructor
  · intro h
    obtain ⟨send, hs, h⟩ := bind_eq_ok.mp h
    exact .run hs h
  · intro run
    cases run with
    | run hs h => exact bind_eq_ok.mpr ⟨_, hs, h⟩

end DhcpEffect
