import IpLayer.Lemmas.Queue.SameWay

/-! # What IP owes once a message is taken out that had not begun to leave -/

open IpLayerQueue
open FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {f : StackBoundary.Frame} {owed left : List StackBoundary.Frame}

/-- `left` is owed when the message `f` is taken out of the messages that `owed` is what is left of. None of `f` had left. -/
def OwedWithout (f : StackBoundary.Frame) (owed left : List StackBoundary.Frame) : Prop :=
  ∃ older m newer, m.toFrame = f ∧ m.gone = 0 ∧ (∀ n ∈ older ++ m :: newer, n.Sound) ∧
    (∀ n ∈ (older ++ m :: newer).tail, n.gone = 0) ∧ owed = (older ++ m :: newer).flatMap OwedMessage.frames ∧
      left = (older ++ newer).flatMap OwedMessage.frames

theorem OwedWithout.subset (without : OwedWithout f owed left) : left ⊆ owed := by
  obtain ⟨older, m, newer, -, -, -, -, rfl, rfl⟩ := without
  intro g there
  obtain ⟨n, held, inside⟩ := List.mem_flatMap.mp there
  exact List.mem_flatMap.mpr ⟨n, ((List.sublist_cons_self m newer).append_left older).subset held, inside⟩

theorem OwedWithout.fewer (without : OwedWithout f owed left) : left.length < owed.length := by
  obtain ⟨_, m, _, -, -, -, -, rfl, rfl⟩ := without
  simp [OwedMessage.frames_cons m]

/-- The rest of a begun datagram in front stays. -/
theorem OwedWithout.front (without : OwedWithout f owed left) : left.takeWhile laterFragment = owed.takeWhile laterFragment := by
  obtain ⟨_, _, _, -, start, sound, begun, rfl, rfl⟩ := without
  exact OwedMessage.front_without sound begun start

theorem OwedWithout.behind (without : OwedWithout f owed left) : left.dropWhile laterFragment ⊆ owed.dropWhile laterFragment := by
  obtain ⟨_, _, _, -, start, sound, -, rfl, rfl⟩ := without
  exact OwedMessage.behind_without sound start

end IpLayerTop
