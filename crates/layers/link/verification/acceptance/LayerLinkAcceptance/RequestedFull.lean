import LayerLinkAcceptance.ReachedCalled
import LayerLinkAcceptance.RequestedWrong
import LinkLayer.Top.CalledTables
import LinkLayer.Top.Install

/-! # A link that forgets what waits for IP, which `RequestRule` refuses

`forgets` is the link that ships, but a request that meets a full queue empties it. An anycast address installed and
withdrawn again and again fills the queue, since an anycast address is assigned and reported at once. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open Link.Calls Link.Nd Link.Nd.Host

set_option autoImplicit false

namespace LinkRequested

/-- The link that ships, but for a full queue. -/
def forgets : Request := fun s t asked =>
  if s.owed_up_len.val < s.upward_notices.val then discovery.Link.request LinkMemory.owned.mem s t asked
  else ok { s with owed_up_len := 0#usize }

/-- A link with no address and `count` reports waiting, and with room for more if there are none. -/
structure Waiting (s : LinkMemory.owned.State) (count : Nat) : Prop where
  reached : Reached s
  called : LinkLayerTop.LinkCalled .DEFAULT True s
  mtu : 1280 ≤ s.device_mtu.val
  none_ : ownRows s = []
  owed : (reportsOwed s).length = count
  room : count = 0 → s.owed_up_len.val < s.upward_notices.val

/-- With a full queue and a report in it the request is refused. -/
theorem full_refuted (rule : RequestRule forgets) {s : LinkMemory.owned.State} (reached : Reached s) (some_ : reportsOwed s ≠ []) :
    s.owed_up_len.val < s.upward_notices.val := by
  by_contra full
  obtain ⟨s', ran, ⟨carried, _⟩⟩ := rule s 0#u64 (.Withdraw unique) reached
  obtain ⟨_, _, owed⟩ := carried trivial
  rw [forgets, ite_eq_right full] at ran
  cases Result.ok_injective ran
  rw [ite_eq_right full] at owed
  exact some_ (owed.symm.trans (by simp [reportsOwed]))

/-- An anycast address installed and withdrawn again leaves one report more. -/
theorem one_more (rule : RequestRule forgets) {s : LinkMemory.owned.State} {count : Nat} (waiting : Waiting s count) :
    ∃ s', Waiting s' (count + 1) := by
  have some_of {s : LinkMemory.owned.State} {count : Nat} (owed : (reportsOwed s).length = count) (more : count ≠ 0) :
      reportsOwed s ≠ [] := fun empty => more (by rw [← owed, empty]; rfl)
  have room : s.owed_up_len.val < s.upward_notices.val := by
    by_cases first : count = 0
    · exact waiting.room first
    · exact full_refuted rule waiting.reached (some_of waiting.owed first)
  have four : s.nd.own.val.length = 4 := s.nd.own.property
  -- The address comes.
  obtain ⟨s1, ran1, ⟨carried1, _⟩⟩ := rule s 0#u64 (.Install unique true none none) waiting.reached
  have carries : Carries s (.Install unique true none none) :=
    ⟨by simpa [minLinkMtu] using waiting.mtu, rfl, rfl, by rw [waiting.none_, four]; decide⟩
  obtain ⟨reports, allowed, owed1⟩ := carried1 carries
  rw [ite_eq_left room] at owed1
  rw [forgets, ite_eq_left room] at ran1
  have reached1 : Reached s1 := .request waiting.reached ran1
  obtain ⟨_, ran1', left1⟩ := waiting.called.requested 0#u64 (.Install unique true none none)
  obtain rfl := Library.ok_inj (ran1.symm.trans ran1')
  have told : reports.length = 1 := by
    rcases allowed with ⟨_, _, _, _, _, done⟩ | ⟨no, _⟩
    · simp only [NeedsDad] at done
      simp at done
      rw [done.2]; rfl
    · exact absurd ⟨ip6Of unique, by decide⟩ no
  have more1 : (reportsOwed s1).length = count + 1 := by rw [owed1, List.length_append, waiting.owed, told]
  -- And goes.
  have room1 := full_refuted rule reached1 (some_of more1 (by omega))
  obtain ⟨s2, ran2, ⟨carried2, _⟩⟩ := rule s1 0#u64 (.Withdraw unique) reached1
  obtain ⟨reports2, allowed2, owed2⟩ := carried2 trivial
  rw [ite_eq_left room1] at owed2
  rw [forgets, ite_eq_left room1] at ran2
  obtain ⟨_, ran2', left2⟩ := (waiting.called.request ran1).requested 0#u64 (.Withdraw unique)
  obtain rfl := Library.ok_inj (ran2.symm.trans ran2')
  have quiet : reports2 = [] := by rcases allowed2 with ⟨_, _, _, none_⟩ | ⟨_, _, none_⟩ <;> exact none_
  refine ⟨s2, .request reached1 ran2, (waiting.called.request ran1).request ran2, by rw [left2.device_mtu, left1.device_mtu]; exact waiting.mtu, ?_,
    by rw [owed2, quiet, List.append_nil, more1], fun none_ => absurd none_ (by omega)⟩
  refine left2.rows.trans ?_
  have before : s.nd.own.val.take s.nd.own_len.val = [] := waiting.none_
  rcases left1.rows with ⟨_, _, row, new, rows⟩ | ⟨_, rows⟩
  · rw [rows, before]
    simp [new.1]
  · rw [rows, before]
    rfl

/-- Sixteen reports fill the queue of a link as it is made. -/
theorem forgets_refuted : ¬ RequestRule forgets := by
  intro rule
  obtain ⟨s, made, start⟩ := LinkLayerAcceptance.started
  have first : Waiting s 0 :=
    { reached := .new made
      called := .new made
      mtu := by rw [start.device_mtu]; simp [MTU]
      none_ := by simp [ownRows, start.own_len]
      owed := by simp [reportsOwed, start.owed_up_len]
      room := fun _ => by rw [start.owed_up_len, start.upward_notices]; simp [memory.Config.DEFAULT, OWED_UP] }
  have all : ∀ count, ∃ s, Waiting s count := by
    intro count
    induction count with
    | zero => exact ⟨s, first⟩
    | succ _ ih => exact one_more rule ih.choose_spec
  obtain ⟨s', waiting⟩ := all 17
  have room := full_refuted rule waiting.reached fun empty => by have := waiting.owed; rw [empty] at this; cases this
  have fewer : (reportsOwed s').length ≤ s'.owed_up_len.val :=
    (List.length_filterMap_le _ _).trans (by rw [List.length_range])
  rw [waiting.owed] at fewer
  rw [waiting.called.notices_val] at room
  omega

end LinkRequested

#print axioms LinkRequested.forgets_refuted
