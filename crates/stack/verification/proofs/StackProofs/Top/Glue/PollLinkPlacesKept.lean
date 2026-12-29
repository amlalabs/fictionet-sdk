import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Inv.State.NewTick.Places
import LinkLayer.Top.Broadcasts
import StackProofs.Top.Glue.PollReturnsNeighbour

/-! # No public call changes how many places Link's tables have

The network has them from the memory it was made with. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory} {p : PublicProfile} {before after : p.State}

/-- The number of places of each table is a fact that every call keeps. -/
private theorem places_kept (places : Nat × Nat × Nat) : LinkKeepsAll (lm := lm) fun s => tablePlaces s = places where
  want old ran := want_preserves (placesKeeper places).sending old ran
  send_to old ran := by rw [header_frame lm.mem (header_of_send_to lm.mem _ _ _ _ ran).choose_spec]; exact old
  wrap_resolved old ran := wrap_resolved_preserves (placesKeeper places).sending old ran
  advance old ran := (placesKeeper places).advanced old ran
  prepare old ran := prepare_preserves (placesKeeper places).sending old ran
  emit old ran := emit_preserves (placesKeeper places).sending old ran
  want_retry old ran := want_preserves (placesKeeper places).sending old (want_of_want_retry lm.mem ran)
  header old ran := by rw [header_frame lm.mem ran]; exact old
  wrap old ran := wrap_preserves (placesKeeper places).sending old ran
  pull old ran := pull_preserves (placesKeeper places) old ran
  arrive old ran := arrive_preserves (placesKeeper places) old ran
  learn old ran := (learn_places ran).trans old
  address4 old ran := (placesKeeper places).step old (address4_step_kept ran) id
  request old ran := (placesKeeper places).step old (request_step_kept ran)
  set_ipv4_broadcasts old ran := Eq.trans (tablePlaces_eq.mpr ⟨set_ipv4_broadcasts_places ran,
    by rw [set_ipv4_broadcasts_frame ran], by rw [set_ipv4_broadcasts_frame ran]⟩) old
  set_hardware_addr old ran := by
    rw [LinkHardware.set_hardware_addr_spec] at ran
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    repeat' split
    all_goals exact old
  set_receive_limit old ran := Library.ok_inj ((LinkLayerTop.set_receive_limit_eq lm.mem _ _).symm.trans ran) ▸ old

/-- A new network has the places of its memory. -/
theorem PublicNetStart.link_places {state : p.State} (start : PublicNetStart p state) :
    tablePlaces state.ifaceState.stack.link =
      (start.linkArenas.neighbours.val.length, start.linkArenas.neighbours6.val.length, start.linkArenas.owed_up.val.length) :=
  (StackStep.set_receive_limit start.stackLimited).keeps_link (places_kept _) <|
    iface_new_keeps_link (places_kept _) (fun ran =>
      have made := new_places ran
      by rw [tablePlaces, made.neighbours, made.neighbours6, made.notices]) start.ifaceNew

/-- No public call changes them. -/
theorem PublicCall.link_places (call : PublicCall p before after) :
    tablePlaces after.ifaceState.stack.link = tablePlaces before.ifaceState.stack.link :=
  call.keeps_link (places_kept _) rfl

#print axioms PublicNetStart.link_places
#print axioms PublicCall.link_places

end StackGlue.Poll
