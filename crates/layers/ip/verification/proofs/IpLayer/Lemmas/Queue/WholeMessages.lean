import IpLayer.Inv.Row
import IpLayer.Lemmas.Queue.Begun

/-! # Messages that go whole

When every frame owed is a whole message, the frames have the octets of the messages (`octets_whole`). -/

open FictionetSpec.Ip.Host.Whole (wholeMessage)

set_option autoImplicit false

namespace IpLayerQueue

theorem OwedMessage.Sound.whole {m : OwedMessage} (sound : m.Sound) (whole : wholeMessage m.first = true) : m.piece = 0 := by
  by_contra cut
  have way := sound.way
  rw [ite_eq_right cut] at way
  obtain ⟨last, start⟩ := Bool.and_eq_true_iff.mp whole
  rw [Bool.not_eq_true', sound.first_later, decide_eq_false_iff_not, not_not] at start
  rw [first, ite_eq_right cut, way.ends, decide_eq_true_eq, left] at last
  have := way.two
  omega

theorem octets_whole : ∀ {held : List OwedMessage}, (∀ m ∈ held, m.Sound) →
    (∀ f ∈ held.flatMap OwedMessage.frames, wholeMessage f = true) →
    ((held.flatMap OwedMessage.frames).map (·.bytes.length)).sum = octets held
  | [], _, _ => rfl
  | m :: held, sound, whole => by
    have ⟨first, rest⟩ := List.forall_mem_cons.mp sound
    rw [List.flatMap_cons, List.forall_mem_append] at whole
    have one := m.frames_whole (first.whole (whole.1 _ (by simp [m.frames_cons])))
    simp [one, octets_whole rest whole.2]

end IpLayerQueue
