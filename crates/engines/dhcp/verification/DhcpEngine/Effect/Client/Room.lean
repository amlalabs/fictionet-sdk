import FictionetEngineDhcp.Groups.Client_output_room
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_room

/-! # `Client::room`, the one place proofs read it

Form: Run + iff (`RoomRun`, `room_effect`).

`room` asks for room to queue outputs (`Client.output_room`) and, in
SELECTING, for a free offer row (`offerRoom`). `room_effect` states a run as
`RoomRun`. It is the only proof that unfolds `Client.room`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- Whether the client has a free offer row where it needs one: in
SELECTING only. -/
def offerRoom (c : Client B M V D W S OFFERS OUT) : Bool :=
  match c.phase with
  | .Selecting => decide (c.offer_count < OFFERS)
  | _ => true

/-- A run of `Client::room`: one constructor per outcome. -/
inductive RoomRun (c : Client B M V D W S OFFERS OUT) : Bool → Prop
  | full (output : Client.output_room asRef cl inst c = ok false) : RoomRun c false
  | room (output : Client.output_room asRef cl inst c = ok true) : RoomRun c (offerRoom c)

/-- The effect lemma of `Client::room`. -/
theorem room_effect (c : Client B M V D W S OFFERS OUT) (b : Bool) :
    Client.room asRef cl inst c = ok b ↔ RoomRun asRef cl inst c b := by
  unfold Client.room
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    cases o with
    | false => rw [← ok_inj h]; exact .full ho
    | true =>
      have e : offerRoom c = b := by
        unfold offerRoom
        cases hp : c.phase <;> rw [hp] at h <;> exact ok_inj h
      rw [← e]
      exact .room ho
  · intro run
    cases run with
    | full ho => exact bind_eq_ok.mpr ⟨_, ho, rfl⟩
    | room ho =>
      refine bind_eq_ok.mpr ⟨_, ho, ?_⟩
      unfold offerRoom
      cases c.phase <;> rfl

/-- `Client::room` answers true only with room to queue and an offer row
where one is needed. -/
theorem room_true {c : Client B M V D W S OFFERS OUT} (h : Client.room asRef cl inst c = ok true) :
    Client.output_room asRef cl inst c = ok true ∧ offerRoom c = true := by
  have key : ∀ b, RoomRun asRef cl inst c b → b = true →
      Client.output_room asRef cl inst c = ok true ∧ offerRoom c = true := by
    intro b run hb
    cases run with
    | full _ => cases hb
    | room ho => exact ⟨ho, hb⟩
  exact key true ((room_effect asRef cl inst c true).mp h) rfl

end DhcpEffect
