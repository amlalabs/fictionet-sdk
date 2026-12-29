import FictionetEngineDhcp.Groups.Client_output_room
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_room

/-! # `Client::room`, the one place proofs read it

Form: Run + iff (`RoomRun`, `room_effect`).

`room` asks for room to queue outputs (`Client.output_room`) and, in
SELECTING, for a free offer row. `room_effect` states a run as
`RoomRun`. It is the only proof that unfolds `Client.room`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- A run of `Client::room`: one constructor per outcome. -/
inductive RoomRun (c : Client B M O Q V W S) : Bool → Prop
  | full (output : Client.output_room asRef cl inst c = ok false) : RoomRun c false
  /-- Outside SELECTING no offer row is needed. -/
  | room (output : Client.output_room asRef cl inst c = ok true) (phase : c.phase ≠ .Selecting) :
      RoomRun c true
  /-- In SELECTING a row has to be free. -/
  | offer {rows : Slice (Option (Offer B))}
      (output : Client.output_room asRef cl inst c = ok true) (phase : c.phase = .Selecting)
      (view : inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst.as_ref c.offers = ok rows) :
      RoomRun c (decide (c.offer_count < Slice.len rows))

/-- The effect lemma of `Client::room`. -/
theorem room_effect (c : Client B M O Q V W S) (b : Bool) :
    Client.room asRef cl inst c = ok b ↔ RoomRun asRef cl inst c b := by
  unfold Client.room
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    cases o with
    | false => rw [← ok_inj h]; exact .full ho
    | true =>
      cases hp : c.phase <;> simp only [hp, ↓reduceIte] at h
      case Selecting =>
        obtain ⟨rows, view, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .offer ho hp view
      all_goals rw [← ok_inj h]; exact .room ho (by simp [hp])
  · intro run
    cases run with
    | full ho => exact bind_eq_ok.mpr ⟨_, ho, rfl⟩
    | room ho hp =>
      refine bind_eq_ok.mpr ⟨_, ho, ?_⟩
      cases h : c.phase <;> first | rfl | exact absurd h hp
    | offer ho hp view => simp [ho, hp, view]

/-- `Client::room` answers true only with room to queue. -/
theorem room_true {c : Client B M O Q V W S} (h : Client.room asRef cl inst c = ok true) :
    Client.output_room asRef cl inst c = ok true := by
  obtain ⟨b, hb⟩ : ∃ b, b = true := ⟨_, rfl⟩
  rw [← hb] at h
  cases (room_effect asRef cl inst c b).mp h with
  | full _ => cases hb
  | room output _ => exact output
  | offer output _ _ => exact output

/-- In SELECTING `Client::room` answers true only with a free offer row. -/
theorem room_offer {c : Client B M O Q V W S} (h : Client.room asRef cl inst c = ok true)
    (hp : c.phase = .Selecting) {rows : Slice (Option (Offer B))}
    (view : inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst.as_ref c.offers = ok rows) :
    c.offer_count.val < rows.val.length := by
  obtain ⟨b, hb⟩ : ∃ b, b = true := ⟨_, rfl⟩
  rw [← hb] at h
  cases (room_effect asRef cl inst c b).mp h with
  | full _ => cases hb
  | room _ other => exact absurd hp other
  | offer _ _ view' =>
    cases ok_inj (view'.symm.trans view)
    simpa using hb

end DhcpEffect
