import LinkLayer.Effect.OweUp
import LinkLayer.Lemmas.PlaceBounds

/-! # A notice queued changes no number of places -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory} {s s' : lm.State} {item : OwedUp} {told : Bool}

theorem queue_up_places {limit : Usize} (run : Link.queue_up lm.mem s item limit = ok (told, s')) :
    tablePlaces s' = tablePlaces s := by
  cases (LinkEffect.queue_up_effect lm.mem s item limit told s').mp run with
  | full => rfl
  | queued _ _ _ read write =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_owed_up_mut _).symm.trans read)
    obtain ⟨-, set⟩ := slice_update_bounds write
    have size := (congrArg List.length set).trans List.length_set
    rw [up_slice_val] at size
    exact tablePlaces_eq.mpr ⟨rfl, rfl, (congrArg List.length (s.owed_up.back_val _ size)).trans size⟩

theorem owe_up_places (run : Link.owe_up lm.mem s item = ok (told, s')) : tablePlaces s' = tablePlaces s :=
  queue_up_places ((LinkEffect.owe_up_run lm.mem).mp run)

end LinkLayerState
