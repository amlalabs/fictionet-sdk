import StackProofs.Top.Accept.CarriedRules

/-! # The packets Link took in a call are each in a frame it handed down in that call

`carried_of_kept`: Link's rules are kept before a call and after it (`Kept`, for the rules with
their settings). Then each packet among the events the call added is in a frame of its own among
the frames those events handed down, in order: `CallShows.carried` of the whole-stack statement, for the events alone.
The rules say it of their own events (`log_carries`); `Kept` says that the packets the rules took
are the packets taken, read, and that the frames handed down stand for the frames the rules made.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

/-- The octets of a unit handed down. -/
def unitOctets : Item fictionet_interface_frames.Device fictionet_interface_frames.Device → Option (List U8)
  | .unit _ octets => some octets
  | _ => none

/-- The frame that went. -/
def wentOf : Passed → Option (List U8)
  | .went frame => some frame
  | .came _ => none

/-- An octet as Link's rules write it is that octet. -/
theorem ofWire_injective : Function.Injective _root_.Link.ofWire := by
  intro a b h
  unfold _root_.Link.ofWire at h
  have hb : a.bv = b.bv := by
    have := congrArg UInt8.toBitVec h
    simpa using this
  cases a; cases b; simp_all

private theorem prefix_of_map {α β : Type} {g : α → β} (inj : Function.Injective g) {a b : List α}
    (pre : a.map g <+: b.map g) : a <+: b := by
  rw [List.prefix_iff_eq_take] at pre ⊢
  rw [List.length_map, ← List.map_take] at pre
  exact List.map_injective_iff.mpr inj pre

/-- Read through a map that loses nothing, the packets are in the frames as before. -/
theorem InFrames.of_map {α β : Type} {g : α → β} (inj : Function.Injective g) {header : Nat}
    {packets frames : List (List α)}
    (held : InFrames header (packets.map (·.map g)) (frames.map (·.map g))) : InFrames header packets frames := by
  obtain ⟨carriers, sub, each⟩ := held
  obtain ⟨found, sub', rfl⟩ := List.sublist_map_iff.mp sub
  refine ⟨found, sub', ?_⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at each
  refine List.Forall₂.imp (fun packet frame pre => ?_) each
  have pre' : packet.map g <+: (frame.map g).drop header := pre
  rw [← List.map_drop] at pre'
  exact prefix_of_map inj pre'

/-- The frames handed down, read, are the frames the rules made. -/
theorem written_read {items : List (Item fictionet_interface_frames.Device fictionet_interface_frames.Device)}
    {made : List _root_.Link.Calls.Down} (read : List.Forall₂ _root_.Link.Calls.linkReading.down items made) :
    (items.filterMap unitOctets).map (·.map _root_.Link.ofWire) = made.filterMap frameMade := by
  induction read with
  | nil => rfl
  | @cons item out _ _ one _ ih =>
    cases item with
    | unit request octets =>
      obtain rfl : out = .frame (octets.map _root_.Link.ofWire) := one
      simp only [List.filterMap_cons, List.map_cons, ih, frameMade, unitOctets]
    | refusal why => exact one.elim
    | request asks =>
      obtain rfl : out = .deviceRequest := one
      simp only [List.filterMap_cons, ih, frameMade, unitOctets]

/-- The packets taken, read, are the packets the rules took. -/
theorem taken_read (done events : List LinkEv) :
    (packetsTaken events).map (·.map _root_.Link.ofWire) =
      (tookAbove _root_.Link.Calls.linkReading done events).filterMap packetTook := by
  induction events generalizing done with
  | nil => rfl
  | cons event rest ih =>
    have tail := ih (done ++ [event])
    simp only [tookAbove, List.filterMap_append, ← tail]
    cases event with
    | above item =>
      cases item with
      | call query => rcases query with (_ | _) | (_ | _) | _ | _ | _ <;> rfl
      | _ => rfl
    | _ => rfl

/-- The frames that went, of the frames that passed, are the units handed down. -/
theorem went_frames (events : List LinkEv) :
    (framesPassed events).filterMap wentOf = (downs events).filterMap unitOctets := by
  unfold framesPassed downs
  rw [List.filterMap_filterMap, List.filterMap_filterMap]
  congr 1
  funext event
  cases event with
  | down d => cases d <;> rfl
  | _ => rfl

private theorem went_of_came (frames : List (List U8)) : (frames.map Passed.came).filterMap wentOf = [] := by
  induction frames with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.filterMap_cons]; exact ih

private theorem went_of_went (frames : List (List U8)) : (frames.map Passed.went).filterMap wentOf = frames := by
  induction frames with
  | nil => rfl
  | cons frame _ ih => rw [List.map_cons, List.filterMap_cons]; exact congrArg (frame :: ·) ih

/-- With `CallShows.frames`, the units handed down are the frames the step wrote. -/
theorem wrote_of_frames {events : List LinkEv} {came wrote : List (List U8)}
    (frames : framesPassed events = came.map .came ++ wrote.map .went) :
    (downs events).filterMap unitOctets = wrote := by
  rw [← went_frames, frames, List.filterMap_append, went_of_came, went_of_went, List.nil_append]

private theorem forall₂_rest {α β : Type} {R : α → β → Prop} {a a' : List α} {b b' : List β}
    (first : List.Forall₂ R a b) (both : List.Forall₂ R (a ++ a') (b ++ b')) : List.Forall₂ R a' b' := by
  induction first with
  | nil => exact both
  | cons _ _ ih =>
    simp only [List.cons_append, List.forall₂_cons] at both
    exact ih both.2

/-- The frames handed down in a call stand for the frames the rules made in it. -/
theorem made_of_kept {cfg : _root_.Link.Calls.Config} {log more : List LinkConfigEv} {events seen : List LinkEv}
    (before : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading log events)
    (after : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading (log ++ more) (events ++ seen)) :
    List.Forall₂ _root_.Link.Calls.linkReading.down (downs seen) ((linkConfigRfc cfg).madeDown more) := by
  have both := after.down
  unfold Machines.Rfc.madeDown at both ⊢
  rw [downs_append, List.flatMap_append] at both
  exact forall₂_rest before.down both

/-- **The packets of a call are in its frames.** `log`, `events` are Link's log and what crossed
before the call; `more`, `seen` what the call added; `wrote` the frames the call handed down. -/
theorem carried_of_kept {cfg : _root_.Link.Calls.Config} {medium : fictionet_layer_link.Medium}
    (bare : cfg.bareIp = (match medium with | .Ethernet => false | .Ip => true))
    {log more : List LinkConfigEv} {events seen : List LinkEv}
    (before : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading log events)
    (after : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading (log ++ more) (events ++ seen))
    {wrote : List (List U8)} (written : (downs seen).filterMap unitOctets = wrote) :
    ∃ carriers, List.Sublist carriers wrote ∧
      List.Forall₂ (fun packet frame => packet <+: packetIn medium frame) (packetsTaken seen) carriers := by
  have rules := log_carries bare after.allowed
  have took : more.flatMap (linkConfigRfc cfg).above =
      tookAbove _root_.Link.Calls.linkReading events seen := by
    have both := after.above
    rw [List.flatMap_append, tookAbove_append, List.nil_append, before.above] at both
    exact List.append_cancel_left both
  rw [took, ← taken_read events seen, ← written_read (made_of_kept before after), written] at rules
  exact InFrames.of_map ofWire_injective rules

#print axioms carried_of_kept

end StackAccept
