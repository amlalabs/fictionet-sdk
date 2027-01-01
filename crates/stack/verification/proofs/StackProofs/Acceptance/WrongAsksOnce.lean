import StackProofs.Acceptance.ArpLate
import StackProofs.Acceptance.WrongForgetful

/-! # A host that asks once, or for ever

Two hosts at 10.0.0.1/24 with a packet for 10.0.0.9, where no station answers. The first asks once and waits. Link's rules take its
record, and by `LinkWaits` the packet has an excuse in every poll after (`once_excused`). The second asks each second and tells
IP of no failure. `ArpLate` refuses both (`once_late`, `forever_late`), and only from the second after the last request
on (`once_in_time`). All is said of the records alone: no theorem carries it to a whole run of the stack. -/

set_option autoImplicit false

namespace StackAccept.Forgetful

noncomputable section

variable {s : Settings} {now : Nat}

theorem once_excused : LinkWaits (here s) asked nine := by
  obtain ⟨_, runs⟩ := link_asked s
  exact ⟨_, runs, .inl (by show 0 < 1; decide)⟩

theorem once_late (second : 1000 ≤ now) : LinkNow (here s) asked fun q => ArpLate q.state now := by
  obtain ⟨_, runs⟩ := link_asked s
  exact ⟨_, runs, List.cons_ne_nil _ _, nine, rfl, List.cons_ne_nil (nine, 0) [],
    .inr (List.forall_mem_singleton.mpr second)⟩

theorem once_in_time (soon : now < 1000) : LinkNow (here s) asked fun q => ¬ ArpLate q.state now := by
  obtain ⟨_, runs⟩ := link_asked s
  refine ⟨_, runs, ?_⟩
  rintro ⟨-, hop, -, open_, many | old⟩
  · exact absurd (Nat.lt_of_lt_of_le many (List.length_filter_le ..)) (by simp [linkAt])
  · obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil _ open_
    obtain rfl := List.mem_singleton.mp (List.mem_filter.mp mem).1
    exact absurd (old _ mem) (by omega)

/-- The request of the second host at `t`. -/
def asksAt (t : Nat) : LinkEvent := .rule (.station (.request t nine question questionFrame (_root_.Link.Model.frame questionFrame)))

/-- Link may ask again a second after the last time, with no word of a failure. -/
theorem asks_again {log : List LinkEvent} {times : List Nat} {last t : Nat} (ran : Ran s log ⟨[], [], times.map (nine, ·), last, times.map (nine, ·)⟩)
    (later : last ≤ t) (spaced : _root_.Link.Arp.RequestSpacing (times ++ [t])) :
    Ran s (log ++ [asksAt t]) ⟨[], [], (times ++ [t]).map (nine, ·), t, (times ++ [t]).map (nine, ·)⟩ := by
  obtain ⟨m, runs⟩ := ran
  obtain ⟨m', step⟩ := took s (m := m) (arp := ⟨[], [], times.map (nine, ·), last, times.map (nine, ·)⟩)
    (arp' := ⟨[], [], (times ++ [t]).map (nine, ·), t, (times ++ [t]).map (nine, ·)⟩)
    (e := .request t nine question questionFrame (_root_.Link.Model.frame questionFrame))
    ⟨later, by decide, (by rintro ⟨a, b, c, d, is, no⟩; cases is; revert no; decide), .inl question_encodes,
      by simpa [List.filter_map, Function.comp_def] using spaced, by simp⟩ nofun
  exact ⟨m', .snoc runs step⟩

theorem asked_thrice : Ran s ([0, 1000, 2000].map asksAt)
    ⟨[], [], [0, 1000, 2000].map (nine, ·), 2000, [0, 1000, 2000].map (nine, ·)⟩ :=
  asks_again (asks_again (asks_again (log := []) (times := []) (last := 0) ⟨false, .nil rfl⟩ (t := 0) (by decide)
    (by simp [_root_.Link.Arp.RequestSpacing])) (t := 1000) (by decide) (by simp [_root_.Link.Arp.RequestSpacing]))
    (t := 2000) (by decide) (by simp [_root_.Link.Arp.RequestSpacing])

theorem forever_late : LinkNow (here s) { linkLog := [0, 1000, 2000, 3000].map asksAt } fun q => ArpLate q.state 3000 := by
  obtain ⟨_, runs⟩ := asks_again (asked_thrice (s := s)) (t := 3000) (by decide) (by simp [_root_.Link.Arp.RequestSpacing])
  exact ⟨_, runs, List.cons_ne_nil _ _, nine, rfl, List.cons_ne_nil (nine, 0) _, .inl (by show 3 < 4; decide)⟩

/-- A lookup that failed is no excuse: its requests stay on the record, and none of them counts any more. -/
theorem failed_excuses_nothing : LinkNow (here s)
    { linkLog := [0, 1000, 2000].map asksAt ++ [.rule (.tick 3000)] ++ [.rule (.arpResolutionFailed nine)] }
    fun q => (nine, 2000) ∈ q.state.arp.unanswered ∧ ¬ Resolving q.state nine := by
  obtain ⟨m, runs⟩ := asked_thrice (s := s)
  obtain ⟨m', missed⟩ := _root_.Link.Calls.exists_missedAt ((linkAt s _ m).settings (here s).link) (linkAt s _ m).state.nd 3000
  have waited := runs.snoc (show LinkStep _ _ (.rule (.tick 3000)) _ from
    ⟨rfl, _, ⟨by show 2000 ≤ 3000; decide, m', missed, rfl⟩, rfl⟩)
  refine ⟨_, waited.snoc (show LinkStep _ _ (.rule (.arpResolutionFailed nine)) _ from
    ⟨rfl, _, ⟨rfl, rfl, by decide, by decide, ?cool, ?three, ?none_, ?room, rfl⟩, rfl⟩), ?there, ?gone⟩
  case cool => rintro ⟨_, no, -⟩; cases no
  case three => exact ⟨by show 3 ≤ 3; decide, 2000, rfl, by show 2000 + 1000 ≤ 3000; decide⟩
  case none_ => rintro ⟨_, no, -⟩; cases no
  case room => simp [linkAt, _root_.Link.Calls.Config.resolutionOwedUp, LinkHost.settings, here, linkSettings,
    LinkHost.first, _root_.Link.Calls.State.initial]
  case there => simp [linkAt, _root_.Link.Calls.State.at]
  case gone =>
    rintro (counted | ⟨_, _, _, no, -⟩)
    · simp [tries, requests4, linkAt, _root_.Link.Calls.State.at, LinkHost.settings, here, linkSettings] at counted
    · cases no

end

end StackAccept.Forgetful
