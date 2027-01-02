import RfcFormTcpCalls.ArrivalEvents
import RfcFormTcpHeldEveryReading

/-! # The end of a connection on its record -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

/-- TCP logged the end of the connection. -/
def Closes {Message : Type} : TcpProtoSpec.Ev Message → Prop
  | .entry (.wire (.closed ..)) => True
  | _ => False

variable {Message : Type}

/-- An entry of a log is that of one event of it. -/
theorem entries_split {l : List (TcpProtoSpec.Ev Message)} {pre post : List (Entry Message)} {e : Entry Message}
    (split : entries l = pre ++ e :: post) :
    ∃ a v b, l = a ++ v :: b ∧ entries a = pre ∧ e ∈ entries [v] := by
  induction l generalizing pre with
  | nil => cases pre <;> cases split
  | cons v l ih =>
    rw [← List.singleton_append, Uniq.entries_append] at split
    rcases List.append_eq_append_iff.mp split with ⟨more, rfl, rest⟩ | ⟨more, one, rest⟩
    · obtain ⟨a, w, b, rfl, rfl, inside⟩ := ih rest
      exact ⟨v :: a, w, b, rfl, by rw [← List.singleton_append, Uniq.entries_append], inside⟩
    · cases more with
      | nil =>
        obtain ⟨a, w, b, rfl, none_, inside⟩ := ih (pre := []) rest.symm
        rw [List.append_nil] at one
        exact ⟨v :: a, w, b, rfl, by rw [← List.singleton_append, Uniq.entries_append, none_, one, List.append_nil],
          inside⟩
      | cons x more =>
        obtain ⟨rfl, -⟩ := List.cons.inj rest
        have : pre = [] := by cases v <;> cases pre <;> simp_all [entries]
        exact ⟨[], v, l, rfl, this.symm, by rw [one]; simp⟩

theorem Closes.closed {ev : TcpProtoSpec.Ev Message} (closes : Closes ev) :
    ∃ t cause, ev = .entry (.wire (.closed t cause)) := by
  unfold Closes at closes
  split at closes
  · exact ⟨_, _, rfl⟩
  · exact closes.elim

theorem ended_of_closed {l : List (TcpProtoSpec.Ev Message)} {t : Nat} {cause : CloseCause}
    (there : .entry (.wire (.closed t cause)) ∈ l) : ended (proj (entries l)) = true := by
  obtain ⟨before, after, split⟩ := List.append_of_mem
    (List.mem_filterMap.mpr ⟨_, mem_entries (.inl rfl) there, rfl⟩ : Event.closed t cause ∈ proj (entries l))
  rw [show proj (entries l) = _ from split]
  exact List.any_eq_true.mpr ⟨(before, .closed t cause), Uniq.mem_withPrefix_split _ _ _, rfl⟩

end TcpTop
