import IpLayer.Lemmas.Queue.Frames

/-! # A message gets another next hop, or none, and so do the frames it leaves in

A check of the queue chooses the next hop of a message once. Every fragment of the message goes the same way, so the
frames owed are checked as one by one. -/

open IpLayerWire

set_option autoImplicit false

namespace IpLayerQueue.OwedMessage

/-- What is read alike in a message and in its next fragment is read alike in every frame it leaves in. -/
theorem frames_same {α : Type} {read : StackBoundary.Frame → α}
    (same : ∀ m : OwedMessage, m.Fragmented → read m.fragment = read m.toFrame) {m : OwedMessage} (sound : m.Sound) :
    ∀ f ∈ m.frames, read f = read m.toFrame := by
  intro f there
  obtain ⟨now, sound, message, -, rfl⟩ := sound.frame f there
  rw [← message]
  unfold first
  replace sound := sound.way
  split at sound
  · rw [ite_eq_left ‹_›]
  · rw [ite_eq_right ‹_›]
    exact same now sound

/-- A check that decides a message and its fragments alike leaves the frames of the messages it leaves. -/
theorem frames_filter {keep : StackBoundary.Frame → Bool}
    (same : ∀ m : OwedMessage, m.Fragmented → keep m.fragment = keep m.toFrame) {held : List OwedMessage}
    (sound : ∀ m ∈ held, m.Sound) :
    (held.flatMap frames).filter keep = (held.filter fun m => keep m.toFrame).flatMap frames := by
  induction held with
  | nil => rfl
  | cons m held ih =>
    have alike := frames_same same (sound m (by simp))
    rw [List.flatMap_cons, List.filter_append, ih fun m there => sound m (by simp [there]), List.filter_cons]
    cases kept : keep m.toFrame
    · rw [List.filter_eq_nil_iff.mpr fun f there => by simp [alike f there, kept]]
      rfl
    · rw [List.filter_eq_self.mpr fun f there => by rw [alike f there, kept]]
      rfl

/-- A message sent another way leaves in the same frames, sent that way. -/
theorem frames_nextHop {m : OwedMessage} (hop : List UInt8) (family : m.piece ≠ 0 → hop.length = m.nextHop.length) :
    ({ m with nextHop := hop } : OwedMessage).frames = m.frames.map ({ · with nextHop := hop }) := by
  by_cases whole : m.piece = 0
  · rw [frames_whole whole, frames_whole (m := { m with nextHop := hop }) whole]
    rfl
  · have same := family whole
    rw [frames_fragmented whole, frames_fragmented (m := { m with nextHop := hop }) whole]
    have left : ({ m with nextHop := hop } : OwedMessage).left = m.left := by simp only [OwedMessage.left, header, same]
    have fragment : ({ m with nextHop := hop } : OwedMessage).fragment = { m.fragment with nextHop := hop } := by
      simp only [OwedMessage.fragment, left, same]
    rw [left, fragment, List.map_cons]
    by_cases last : m.left ≤ m.piece
    · simp only [last, ↓reduceIte, List.map_nil]
    · simp only [last, ↓reduceIte]
      exact congrArg _ (frames_nextHop (m := m.rest) hop family)
termination_by m.left
decreasing_by rw [rest_left]; omega

/-- The message goes the way `pick` chooses for it, if it chooses one. -/
def rehop (pick : StackBoundary.Frame → Option (List UInt8)) (m : OwedMessage) : Option OwedMessage :=
  (pick m.toFrame).map fun hop => { m with nextHop := hop }

/-- `pick` chooses the same way for a message and for its fragments, and one of the same family. -/
structure OneWay (pick : StackBoundary.Frame → Option (List UInt8)) : Prop where
  fragment : ∀ m : OwedMessage, m.Fragmented → pick m.fragment = pick m.toFrame
  family : ∀ m : OwedMessage, m.Fragmented → ∀ hop, pick m.toFrame = some hop → hop.length = m.nextHop.length

variable {pick : StackBoundary.Frame → Option (List UInt8)} (way : OneWay pick)
include way

theorem OneWay.sound {m : OwedMessage} (sound : m.Sound) {next : OwedMessage}
    (chosen : m.rehop pick = some next) : next.Sound := by
  obtain ⟨hop, picked, rfl⟩ := Option.map_eq_some_iff.mp chosen
  refine ⟨?_, sound.service, sound.own⟩
  replace sound := sound.way
  split at sound
  · rw [ite_eq_left ‹_›]
    exact sound
  · have same := way.family m sound hop picked
    rw [ite_eq_right ‹_›]
    exact { sound with
      waiting := by simpa only [header, same] using sound.waiting
      two := by simpa only [header, same] using sound.two
      large := by simpa only [same] using sound.large
      undelivered := by simpa only [same] using sound.undelivered
      most := by simpa only [longest, same] using sound.most
      datagram := by simpa only [same] using sound.datagram }

theorem OneWay.frames {m : OwedMessage} (sound : m.Sound) :
    m.frames.filterMap (fun f => (pick f).map ({ f with nextHop := · })) =
        (m.rehop pick).toList.flatMap OwedMessage.frames := by
  have alike := frames_same way.fragment sound
  rw [List.filterMap_congr fun f there => by rw [alike f there], rehop]
  cases picked : pick m.toFrame with
  | none => simp
  | some hop =>
    replace sound := sound.way
    simp [frames_nextHop hop fun cut => way.family m (by simpa [cut] using sound) hop picked]

/-- The frames owed go the ways chosen for them when the messages do. -/
theorem OneWay.owed {held : List OwedMessage} (sound : ∀ m ∈ held, m.Sound) :
    (held.flatMap OwedMessage.frames).filterMap (fun f => (pick f).map ({ f with nextHop := · })) =
      (held.filterMap (rehop pick)).flatMap OwedMessage.frames := by
  induction held with
  | nil => rfl
  | cons m held ih =>
    rw [List.flatMap_cons, List.filterMap_append,
        way.frames (sound m (by simp)), ih fun m there => sound m (by simp [there]),
      List.filterMap_cons]
    cases m.rehop pick <;> simp

end IpLayerQueue.OwedMessage
