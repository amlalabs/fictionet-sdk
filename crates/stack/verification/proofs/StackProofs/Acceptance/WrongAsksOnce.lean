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
  exact ⟨_, runs, .inl ⟨0, List.mem_cons_self⟩⟩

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

theorem forever_late : LinkNow (here s) { linkLog := [0, 1000, 2000, 3000].map asksAt } fun q => ArpLate q.state 3000 := by
  have spaced : ∀ n ∈ [1, 2, 3, 4], _root_.Link.Arp.RequestSpacing ([0, 1000, 2000, 3000].take n) := by
    simp [_root_.Link.Arp.RequestSpacing]
  obtain ⟨_, runs⟩ := asks_again (asks_again (asks_again (asks_again (s := s) (log := []) (times := []) (last := 0) ⟨false, .nil rfl⟩
    (t := 0) (by decide) (spaced 1 (by decide))) (t := 1000) (by decide) (spaced 2 (by decide))) (t := 2000) (by decide)
    (spaced 3 (by decide))) (t := 3000) (by decide) (spaced 4 (by decide))
  exact ⟨_, runs, List.cons_ne_nil _ _, nine, rfl, List.cons_ne_nil (nine, 0) _, .inl (by show 3 < 4; decide)⟩

end

end StackAccept.Forgetful
