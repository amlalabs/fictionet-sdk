import Link.Spec.ArpTable

/-! # `learned` is RFC 826's reception of a packet from the pair -/

namespace Link
namespace Arp

/-- A station that is the target of an ARP reply from the pair of `e` has the table `learned` afterwards
(`receiveWithLock`), whatever its addresses are. -/
theorem receive_learned (lockMs now : Nat) (tbl : TimedTable) (e : Entry) (hw own : Bytes) (other : own ≠ e.spa) :
    (receiveWithLock lockMs now ⟨hrdEthernet, hw, [(e.pro, own)]⟩ ⟨false, false, true⟩ tbl
      ⟨hrdEthernet, e.pro, opReply, e.sha, e.spa, hw, own⟩).1 = learned lockMs now tbl e := by
  have quiet : (e.spa == own) = false := by simpa using fun same => other same.symm
  have whole : ∀ x : Entry × Nat, SamePair e x → ({ x.1 with sha := e.sha } : Entry) = e := by
    rintro ⟨⟨_, _, _⟩, _⟩ ⟨rfl, rfl⟩
    rfl
  have mine : ∀ x : Entry × Nat, (x.1.pro == e.pro && x.1.spa == e.spa) = decide (SamePair e x) := by
    intro x
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp [SamePair]
  have reply : ¬ opReply = opRequest := by decide
  have map : ∀ x : Entry × Nat,
      (if (x.1.pro == e.pro && x.1.spa == e.spa) = true then
        if mergeOverrides lockMs now x.2 x.1.sha ⟨hrdEthernet, e.pro, opReply, e.sha, e.spa, hw, own⟩ = true then
          (({ x.1 with sha := e.sha } : Entry), now) else x
        else x) =
      if SamePair e x ∧ (x.1.sha = e.sha ∨ x.2 + lockMs ≤ now) then (e, now) else x := by
    intro x
    rw [mine]
    by_cases same : SamePair e x
    · simp [same, whole x same, mergeOverrides, isGratuitous, quiet]
    · simp [same]
  unfold receiveWithLock learned
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, false_and, List.find?_cons, beq_self_eq_true,
    List.contains_cons, Bool.true_or, Bool.not_true, Bool.or_false, reply, not_false_eq_true]
  by_cases held : ∃ x ∈ tbl, SamePair e x
  · have any : (tbl.any fun x => x.1.pro == e.pro && x.1.spa == e.spa) = true := by
      rw [List.any_eq_true]
      obtain ⟨x, mem, same⟩ := held
      exact ⟨x, mem, by rw [mine]; exact decide_eq_true same⟩
    rw [any]
    simp only [↓reduceIte, held]
    exact List.map_congr_left fun x _ => map x
  · have any : (tbl.any fun x => x.1.pro == e.pro && x.1.spa == e.spa) = false := by
      rw [List.any_eq_false]
      intro x mem
      rw [mine]
      exact fun same => held ⟨x, mem, of_decide_eq_true same⟩
    rw [any]
    simp only [Bool.false_eq_true, ↓reduceIte, held]
    congr 1
    conv_rhs => rw [← List.map_id tbl]
    refine List.map_congr_left fun x mem => ?_
    rw [map]
    simp [show ¬ SamePair e x from fun same => held ⟨x, mem, same⟩]

end Arp
end Link
