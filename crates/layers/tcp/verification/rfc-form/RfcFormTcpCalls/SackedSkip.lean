import RfcFormTcpCalls

/-! # A log that sends no reported text again, event by event

`SackedSkipOk` of a longer log: only the segments that carry text have anything to show. -/

set_option autoImplicit false

namespace TcpProtoSpec

variable {Message : Type} {places : Nat} {a : Agreed} {tr : List (Entry Message)}

/-- The entry sends a segment that carries text. -/
def Entry.sendsText : Entry Message → Bool
  | .sent x _ => !x.seg.data.isEmpty
  | _ => false

theorem SackedSkipAtSend.of_no_text {x : Tx} (none_ : x.seg.data = []) : SackedSkipAtSend places a tr x := by
  intro run _ y inside
  simp [none_, inRange32] at inside

theorem SackedSkipOk.nil : SackedSkipOk places a ([] : List (Entry Message)) := fun _ _ _ member => by
  cases member

theorem sackedSkipOk_snoc {e : Entry Message} : SackedSkipOk places a (tr ++ [e]) ↔
    SackedSkipOk places a tr ∧ ∀ x m, e = .sent x m → SackedSkipAtSend places a tr x := by
  unfold SackedSkipOk
  rw [prefixes_append_singleton]
  constructor
  · exact fun skips => ⟨fun pre x m member => skips pre x m (List.mem_append_left _ member),
      fun x m same => skips tr x m (by rw [← same]; exact List.mem_append_right _ (List.mem_singleton_self _))⟩
  · intro ⟨old, last⟩ pre x m member
    rcases List.mem_append.mp member with before | new
    · exact old pre x m before
    · obtain ⟨rfl, same⟩ := Prod.mk.inj (List.mem_singleton.mp new)
      exact last x m same.symm

/-- `SackedSkipOk` asks each segment of the log for `SackedSkipAtSend`. -/
theorem sackedSkipOk_iff : SackedSkipOk places a tr ↔
    ∀ pre x m post, tr = pre ++ .sent x m :: post → SackedSkipAtSend places a pre x := by
  induction tr using List.reverseRecOn with
  | nil => exact ⟨fun _ pre x m post same => by simp at same, fun _ => .nil⟩
  | append_singleton tr e ih =>
    rw [sackedSkipOk_snoc, ih]
    constructor
    · intro ⟨old, last⟩ pre x m post same
      rcases List.eq_nil_or_concat post with rfl | ⟨post, z, rfl⟩
      · obtain ⟨rfl, sent⟩ := List.append_inj' same rfl
        exact last x m (List.singleton_inj.mp sent)
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at same
        exact old pre x m post (List.append_inj' same rfl).1
    · exact fun skips => ⟨fun pre x m post same => skips pre x m (post ++ [e]) (by rw [same]; simp),
        fun x m same => skips tr x m [] (by rw [same])⟩

/-- The log grows by entries that send no text. -/
theorem SackedSkipOk.append_quiet {es : List (Entry Message)} (skips : SackedSkipOk places a tr)
    (quiet : es.any Entry.sendsText = false := by rfl) : SackedSkipOk places a (tr ++ es) := by
  induction es using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton es e ih =>
    rw [List.any_append, Bool.or_eq_false_iff] at quiet
    rw [← List.append_assoc, sackedSkipOk_snoc]
    refine ⟨ih quiet.1, fun x m same => .of_no_text ?_⟩
    simpa [same, Entry.sendsText] using quiet.2

end TcpProtoSpec
