import FictionetEngineDhcp.Groups.Client_elapsed
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_emit
import FictionetEngineDhcp.Groups.Client_message

/-! # `Client::emit`, the one place proofs read it

Form: iff (`emit_effect`), one outcome, stated as the message and the push it makes.

`emit` queues the message of `kind` (`Client.message`, `Client.push`); a
DHCPDISCOVER also marks one sent (`emitted`). `emit_effect` is the only
proof that unfolds `Client.emit`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The client `emit` queues on: a DHCPDISCOVER marks one sent. -/
def emitted (c : Client B M V D W S OFFERS OUT) (kind : Kind) : Client B M V D W S OFFERS OUT :=
  match kind with
  | .Discover => { c with discover_sent := true }
  | _ => c

/-- The effect lemma of `Client::emit`. -/
theorem emit_effect (c : Client B M V D W S OFFERS OUT) (kind : Kind)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.emit asRef cl inst c kind = ok c' ↔
      ∃ send, Client.message asRef cl inst c kind = ok send ∧
        Client.push asRef cl inst (emitted c kind) (.Send send) = ok c' := by
  unfold Client.emit
  constructor
  · intro h
    obtain ⟨send, hs, h⟩ := bind_eq_ok.mp h
    obtain ⟨c₁, h1, h⟩ := bind_eq_ok.mp h
    have e : c₁ = emitted c kind := by cases kind <;> exact (ok_inj h1).symm
    subst e
    exact ⟨send, hs, h⟩
  · rintro ⟨send, hs, h⟩
    exact bind_eq_ok.mpr ⟨send, hs, bind_eq_ok.mpr ⟨emitted c kind, by cases kind <;> rfl, h⟩⟩

end DhcpEffect
