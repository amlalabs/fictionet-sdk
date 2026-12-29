import LayerRfc.Restrict
import LinkLayer.Effect.Entry.Deferred
import LinkLayer.Effect.HeaderFrame
import LinkLayer.Effect.Refused
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.PlacesKeeper

/-! # Every call keeps the number of places of the tables -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerState Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

theorem places_keep (R : lm.State → Prop) (places : Nat × Nat × Nat) :
    Keeps lm.takes linkApi R (fun s => tablePlaces s = places) where
  arrive _ old ran := arrive_preserves (placesKeeper places) old ran
  refused {s _ now why} _ old ran := Library.ok_inj ((refused_eq lm.mem s now why).symm.trans ran) ▸ old
  call _ old ran := call_preserves (placesKeeper places) old ran
  pull _ old ran := pull_preserves (placesKeeper places) old ran
  header _ old ran := by rw [header_frame lm.mem ran]; exact old
  wrap _ old ran := wrap_preserves (placesKeeper places).sending old ran
  want _ old ran := want_preserves (placesKeeper places).sending old ran
  prepare _ old ran := prepare_preserves (placesKeeper places).sending old ran
  emit _ old ran := emit_preserves (placesKeeper places).sending old ran
  unsent {_ _ _ why} _ old ran := unsent_preserves (why := why) (placesKeeper places).sending old ran
  deferred _ old ran := deferred_preserves (placesKeeper places) old ran
  unblocked _ old ran := unblocked_preserves (placesKeeper places) old ran
  release old ran := Library.ok_inj ran ▸ old

end LinkNoHangs
