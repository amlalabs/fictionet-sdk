import IpLayer.Lemmas.Queue.Begun
import IpLayer.Lemmas.Queue.SameWay
import IpLayer.Top.Inside.Sender
import IpLayer.Top.OwedWithout
import RfcFormIpHostOwedFirst

/-! # The messages owed that are not for the host itself

`owedAway`: of the messages owed, those that have begun to leave and those that are not for the host itself. They stay as they are,
in their order, while the host takes in what it sent itself. -/

open fictionet_layer_ip IpLayerHost IpLayerQueue
open FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {t : Nat}

open Classical in
/-- `f` is not for the host itself. -/
noncomputable def goesAway (c₀ : Config) (st : IpEvolvedState) (t : Nat) (f : StackBoundary.Frame) : Bool :=
  decide (¬ st.ToSelf c₀ t (frameKey f).destination)

noncomputable def owedAway (c₀ : Config) (st : IpEvolvedState) (t : Nat) : List StackBoundary.Frame :=
  st.q.owed.takeWhile laterFragment ++ (st.q.owed.dropWhile laterFragment).filter (goesAway c₀ st t)

theorem goesAway_iff {f : StackBoundary.Frame} : goesAway c₀ st t f = true ↔ ¬ st.ToSelf c₀ t (frameKey f).destination := by
  simp [goesAway]

private theorem goesAway_same (same : ∀ {address}, st'.ToSelf c₀ t address ↔ st.ToSelf c₀ t address) :
    goesAway c₀ st' t = goesAway c₀ st t :=
  funext fun _ => decide_eq_decide.mpr (not_congr same)

private theorem goesAway_none {new : List StackBoundary.Frame} (self : ∀ f ∈ new, st.ToSelf c₀ t (frameKey f).destination) :
    new.filter (goesAway c₀ st t) = [] :=
  List.filter_eq_nil_iff.mpr fun f there => by simpa [goesAway] using self f there

theorem owedAway_same (same : ∀ {address}, st'.ToSelf c₀ t address ↔ st.ToSelf c₀ t address) (owed : st'.q.owed = st.q.owed) :
    owedAway c₀ st' t = owedAway c₀ st t := by
  simp only [owedAway, owed, goesAway_same same]

theorem front_append {owed new : List StackBoundary.Frame} (first : FirstWhole new) :
    (owed ++ new).takeWhile laterFragment = owed.takeWhile laterFragment ∧
      (owed ++ new).dropWhile laterFragment = owed.dropWhile laterFragment ++ new := by
  have ⟨none_, all⟩ : new.takeWhile laterFragment = [] ∧ new.dropWhile laterFragment = new := by
    cases new with
    | nil => exact ⟨rfl, rfl⟩
    | cons f _ => simp [first f rfl]
  simp only [List.takeWhile_append, List.dropWhile_append, none_, all, List.append_nil]
  constructor
  · split
    · exact ((List.takeWhile_sublist _).eq_of_length ‹_›).symm
    · rfl
  · split
    · rename_i empty
      rw [List.isEmpty_iff.mp empty, List.nil_append]
    · rfl

/-- A new message for the host itself changes nothing in them. -/
theorem owedAway_grows (same : ∀ {address}, st'.ToSelf c₀ t address ↔ st.ToSelf c₀ t address) {new : List StackBoundary.Frame}
    (first : FirstWhole new) (owed : st'.q.owed = st.q.owed ++ new) (self : ∀ f ∈ new, st.ToSelf c₀ t (aimOf f.bytes)) :
    owedAway c₀ st' t = owedAway c₀ st t := by
  simp only [owedAway, owed, goesAway_same same, front_append first, List.filter_append, goesAway_none self, List.append_nil]

/-- Nor does a message for the host itself that it takes in. -/
theorem owedAway_taken (same : ∀ {address}, st'.ToSelf c₀ t address ↔ st.ToSelf c₀ t address) {f : StackBoundary.Frame}
    (without : OwedWithout f st.q.owed st'.q.owed) (self : st.ToSelf c₀ t (frameKey f).destination) :
    owedAway c₀ st' t = owedAway c₀ st t := by
  obtain ⟨_, m, _, rfl, start, sound, begun, before, after⟩ := without
  have mine : m.frames.filter (goesAway c₀ st t) = [] :=
    goesAway_none fun f there => (sound m (by simp)).frame_key f there ▸ self
  simp only [owedAway, before, after, goesAway_same same, OwedMessage.front_without sound begun start,
    OwedMessage.behind_split sound begun start, List.filter_append, mine, List.nil_append]

/-- They are all the messages owed when none is for the host itself. -/
theorem owedAway_all (away : ∀ f ∈ st.q.owed.dropWhile laterFragment, ¬ st.ToSelf c₀ t (frameKey f).destination) :
    owedAway c₀ st t = st.q.owed := by
  rw [owedAway, List.filter_eq_self.mpr fun f there => goesAway_iff.mpr (away f there), List.takeWhile_append_dropWhile]

/-- From `st` to `st'` the host took in what it sent itself: what it owes others stays, and a message that came has its place in the
ring. -/
structure OwedInside (c₀ : Config) (st st' : IpEvolvedState) (t : Nat) : Prop where
  away : owedAway c₀ st' t = owedAway c₀ st t
  free : st'.q.owed = st.q.owed ∨ st'.q.messages ≤ st'.q.ring

theorem OwedInside.after {st'' : IpEvolvedState} (then_ : OwedInside c₀ st' st'' t)
    (same : ∀ {address}, st'.ToSelf c₀ t address ↔ st.ToSelf c₀ t address) (owed : st'.q.owed = st.q.owed) :
    OwedInside c₀ st st'' t :=
  ⟨then_.away.trans (owedAway_same same owed), then_.free.imp_left (·.trans owed)⟩

end IpLayerTop
