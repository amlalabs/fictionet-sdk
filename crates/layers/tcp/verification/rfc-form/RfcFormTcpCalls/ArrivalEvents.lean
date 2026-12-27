import RfcFormTcpHost

/-! # The event of a host's log in which a segment arrived -/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message : Type}

/-- The segment `x` arrives in the event `e`. -/
def Arrives (e : Ev Message) (x : Rx) : Prop :=
  ∃ entry : Entry Message, (e = .entry entry ∨ e = .rebuilt entry) ∧ entry.event? = some (.received x)

/-- An arrival among a record's events came in one of them. -/
theorem arrival_event {x : Rx} : ∀ {es : List (Ev Message)},
    Event.received x ∈ proj (entries es) → ∃ e ∈ es, Arrives e x
  | [], inside => nomatch inside
  | e :: rest, inside => by
    obtain ⟨entry, listed, is⟩ := List.mem_filterMap.mp inside
    have later (listed : entry ∈ entries rest) : ∃ z ∈ e :: rest, Arrives z x := by
      obtain ⟨z, at_, arrives⟩ := arrival_event (List.mem_filterMap.mpr ⟨entry, listed, is⟩)
      exact ⟨z, List.mem_cons_of_mem _ at_, arrives⟩
    cases e with
    | entry first =>
      rcases List.mem_cons.mp listed with rfl | listed
      · exact ⟨_, List.mem_cons_self, _, .inl rfl, is⟩
      · exact later listed
    | rebuilt first =>
      rcases List.mem_cons.mp listed with rfl | listed
      · exact ⟨_, List.mem_cons_self, _, .inr rfl, is⟩
      · exact later listed
    | dropped _ _ _ => exact later listed
    | reset _ _ _ =>
      rcases List.mem_cons.mp listed with rfl | listed
      · cases is
      · exact later listed

theorem mem_entries {entry : Entry Message} {e : Ev Message}
    (shape : e = .entry entry ∨ e = .rebuilt entry) {es : List (Ev Message)} (member : e ∈ es) :
    entry ∈ entries es := by
  induction es with
  | nil => cases member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · rcases shape with rfl | rfl <;> exact List.mem_cons_self
    · cases first with
      | dropped _ _ _ => exact ih later
      | _ => exact List.mem_cons_of_mem _ (ih later)

theorem mem_of_mem_subLog {nm : Nat} {x : Tagged Message} :
    ∀ {l : List (HostEv Message)}, x ∈ subLog nm l → .conn nm x ∈ l
  | [], member => nomatch member
  | e :: rest, member => by
    cases e with
    | conn n y =>
      by_cases same : n = nm
      · subst same
        simp only [subLog, ↓reduceIte, List.mem_cons] at member
        rcases member with rfl | member
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_mem_subLog member)
      · simp only [subLog, same, ↓reduceIte] at member
        exact List.mem_cons_of_mem _ (mem_of_mem_subLog member)
    | _ => exact List.mem_cons_of_mem _ (mem_of_mem_subLog (l := rest) member)

end TcpProtoSpec.HostCalls
