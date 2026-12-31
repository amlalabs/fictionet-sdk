import LinkLayer.Effect.Arp
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.Entry
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Learn
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.WriteRequest
import LinkLayer.Lemmas.Arp.ForgetFailure
import LinkLayer.Lemmas.KeptPlaces

/-! # No step changes the number of places of a table -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory} {a b : lm.State}

/-- A row written keeps the places. -/
theorem row_written_places {at_ : Usize} {row : Neighbour} {put : Neighbour → Slice Neighbour}
    (write : a.neighbours.to_slice.index_mut_usize at_ = ok (row, put)) (new : Neighbour) :
    tablePlaces { a with neighbours := a.neighbours.back (put new) } = tablePlaces a :=
  tablePlaces_eq.mpr
    ⟨(congrArg List.length ((nb_index_mut_bounds _ _ _ _ write).2.2 new)).trans List.length_set, rfl, rfl⟩

theorem merge_places {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert} {announced : Announced}
    {merged : Bool} (run : Link.merge lm.mem a address mac now insert announced = ok (merged, b)) :
    tablePlaces b = tablePlaces a := by
  cases (merge_effect lm.mem _ _ _ _ _ _ _ _).mp run with
  | group | refused | locked => rfl
  | full _ _ _ _ _ forget =>
    have forgotten := FailureForgotten.of_run forget
    exact tablePlaces_eq.mpr ⟨forgotten.size, by rw [forgotten.rest], by rw [forgotten.rest]⟩
  | merged _ _ _ _ _ _ _ asMut write remember =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
    rw [((remember_neighbour_effect lm.mem _ _ _).mp remember).frame]
    exact row_written_places write _
  | added _ _ _ _ _ forget _ _ _ _ asMut write remember =>
    have forgotten := FailureForgotten.of_run forget
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
    rw [((remember_neighbour_effect lm.mem _ _ _).mp remember).frame]
    exact (row_written_places write _).trans
      (tablePlaces_eq.mpr ⟨forgotten.size, by rw [forgotten.rest], by rw [forgotten.rest]⟩)

theorem learn_places {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert} {announced : Announced}
    {merged : Bool} (run : Link.learn lm.mem a address mac now insert announced = ok (merged, b)) :
    tablePlaces b = tablePlaces a :=
  merge_places (merge_of_learn run)

theorem fail_due_arp_places {now : U64} (run : Link.fail_due_arp lm.mem a now = ok b) :
    tablePlaces b = tablePlaces a :=
  fail_due_arp_preserves (P := fun s => tablePlaces s = tablePlaces a) (fun old queued => (queue_up_places queued).trans old)
    (fun old _ _ write => (row_written_places write _).trans old) rfl run

theorem resolve4_places {now : U64} {address : U32} (run : Link.resolve4 lm.mem a now address = ok b) :
    tablePlaces b = tablePlaces a := by
  have hdue : ∀ {s1}, Resolve4Due lm.mem a now s1 → tablePlaces s1 = tablePlaces a := fun due => by
    cases due with
    | skip => rfl
    | fail _ r => exact fail_due_arp_places r
  cases (resolve4_effect lm.mem _ _ _ _).mp run with
  | group => rfl
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact hdue due
  | full _ _ _ _ _ _ _ _ _ ask due =>
    have h1 := hdue due
    exact (ask_at_step_kept ask).places.trans h1
  | taken _ _ _ _ _ _ tail due =>
    have h1 := hdue due
    cases tail with
    | noCredit => exact h1
    | write _ _ _ _ forget asMut write _ ask =>
      obtain rfl := Library.ok_inj ((forget_neighbour_hint_eq _ _ _).symm.trans forget)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
      exact ((ask_at_step_kept ask).places.trans (row_written_places write _)).trans h1

theorem write_request_places {out out' : Slice U8} (run : Link.write_request lm.mem a out = ok (b, out')) :
    tablePlaces b = tablePlaces a := by
  obtain ⟨at_, count, _, _, none_, some_⟩ := write_request_effect lm.mem run
  by_cases same : at_ = count
  · rw [none_ same]
  · obtain ⟨_, _, asMut, _, _, _, write, rows⟩ := (some_ same).rows
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
    have keep := (some_ same).keeps
    exact tablePlaces_eq.mpr ⟨by rw [rows]; exact (tablePlaces_eq.mp (row_written_places write _)).1,
      by rw [keep.nd], by rw [keep.owed_up]⟩

theorem arp_places {now : U64} {p : Slice U8} (run : Link.arp lm.mem a now p = ok b) :
    tablePlaces b = tablePlaces a := by
  cases (arp_effect lm.mem _ _ _ _).mp run with
  | undecoded | refused | unaddressed | badSender | groupSender | groupTarget => rfl
  | elsewhere _ _ _ _ _ _ merge _ => exact merge_places merge
  | @toUs _ _ _ _ _ _ _ _ s₂ _ _ _ _ _ _ _ merge _ add answer =>
    have added : tablePlaces s₂ = tablePlaces a := by
      cases add with
      | merged => exact merge_places merge
      | added more => exact (merge_places more).trans (merge_places merge)
    cases answer with
    | other => exact added
    | request _ owe => exact (owe_step_kept owe).places.trans added

theorem request_header_places {answer} (run : Link.request_header lm.mem a = ok (answer, b)) :
    tablePlaces b = tablePlaces a := by
  cases (request_header_effect lm.mem _ _ _).mp run with
  | early => rfl
  | scanned _ fail scan => rw [scan.frame]; exact (fail_due_arp_places fail :)

/-- Every step keeps the number of places of each table. -/
theorem placesKeeper (places : Nat × Nat × Nat) : Keeper fun s : lm.State => tablePlaces s = places where
  advance _ old := old
  unch old _ step := step.places.trans old
  dfs old run := by rw [destination_for_send_frame run]; exact old
  resolve4 old _ run := (resolve4_places run).trans old
  requestHeader old run := (request_header_places run).trans old
  writeRequest old run := (write_request_places run).trans old
  failDueArp old _ run := (fail_due_arp_places run).trans old
  arp _ old run := (arp_places run).trans old
  notice _ _ old := old

end LinkLayerArp
