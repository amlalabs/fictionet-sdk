import LinkLayer.Lemmas.NoHangs.Held
import LinkLayer.Step.Told

/-! # What `prepare` leaves of the rows

`prepare` runs the timers of the link and may ask for an address again. It learns none: each row in date after it has
the addresses of one that the link had, in date at the clock `prepare` moves to. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect LinkNoHangs

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s s_ : lm.State} {now : U64}

private theorem prepare_advanced (s : lm.State) (now : U64) :
    lm.layer.prepare (advancedLink s now) now = lm.layer.prepare s now := by
  have twice : advancedLink (advancedLink s now) now = advancedLink s now := by
    rw [advancedLink, advancedLink, advancedNow_twice]
  dsimp only [_root_.Link.Calls.LinkMemory.layer, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [advance_eq, advance_eq, twice]

/-- **A row in date after `prepare` was one before it**, in date at the clock of the call. -/
theorem prepare_row {config : memory.Config} {defers : Prop} (called : LinkCalled config defers s) {answer} (ran : lm.layer.prepare s now = ok (answer, s_)) {row : Neighbour}
    (member : row ∈ LinkLearn.rows s_) (live : LinkLearn.Live row s_.now) :
    ∃ old ∈ LinkLearn.rows s, LinkLearn.Live old (advancedNow s.now now) ∧ old.address = row.address ∧ old.link = row.link := by
  classical
  have start := called.advance (advance_eq lm.mem s now)
  obtain ⟨_, history⟩ := start.told
  obtain ⟨old, there, same⟩ := List.mem_map.mp (other_told
    (told := ((LinkLearn.rows s).filter (LinkLearn.Live · (advancedNow s.now now))).map fun n => (n.address.val, n.link.val))
    start (fun n member live => ⟨(history.rows n member live).1,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨member, decide_eq_true live⟩)⟩)
    (.prepare ((prepare_advanced s now).trans ran)) row member live).2
  obtain ⟨there, was⟩ := List.mem_filter.mp there
  obtain ⟨address, link⟩ := Prod.mk.inj same
  exact ⟨old, there, of_decide_eq_true was, UScalar.eq_of_val_eq address, Std.Array.ext _ _ link⟩

end LinkLayerTop
