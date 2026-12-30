import RfcFormTcpCalls

/-! # Which queued reply `takeOldestTo` takes -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

/-- It takes the first reply on `way` and leaves the others in their order. -/
theorem takeOldestTo_eq_some {way : AddressesRoutes.Address × AddressesRoutes.Address × Nat} {queue left : List QueuedReply}
    {taken : QueuedReply} :
    takeOldestTo way queue = some (taken, left) ↔
      ∃ earlier later, queue = earlier ++ taken :: later ∧ left = earlier ++ later ∧
        taken.way = way ∧ ∀ reply ∈ earlier, reply.way ≠ way := by
  induction queue generalizing taken left with
  | nil => simp [takeOldestTo]
  | cons first rest ih =>
    unfold takeOldestTo
    split
    · rename_i same
      constructor
      · rintro ⟨⟩
        exact ⟨[], rest, rfl, rfl, same, by simp⟩
      · rintro ⟨_ | ⟨_, earlier⟩, later, whole, rfl, -, others⟩
        · cases whole; rfl
        · cases whole; exact absurd same (others _ List.mem_cons_self)
    · rename_i other
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq, ih]
      constructor
      · rintro ⟨_, _, ⟨earlier, later, rfl, rfl, same, others⟩, rfl, rfl⟩
        exact ⟨first :: earlier, later, rfl, rfl, same, List.forall_mem_cons.mpr ⟨other, others⟩⟩
      · rintro ⟨_ | ⟨_, earlier⟩, later, whole, rfl, same, others⟩
        · cases whole; exact absurd same other
        · cases whole
          exact ⟨_, _, ⟨earlier, later, rfl, rfl, same, (List.forall_mem_cons.mp others).2⟩, rfl, rfl⟩

/-- What it takes and what it leaves were queued. -/
theorem mem_of_takeOldestTo {way : AddressesRoutes.Address × AddressesRoutes.Address × Nat} {queue left : List QueuedReply}
    {taken : QueuedReply}
    (took : takeOldestTo way queue = some (taken, left)) : taken ∈ queue ∧ left ⊆ queue := by
  obtain ⟨earlier, later, rfl, rfl, -⟩ := takeOldestTo_eq_some.mp took
  simp

/-- The first reply on its own way is the one it takes. -/
theorem takeOldestTo_of_first {queue : List QueuedReply} {k : Nat} {taken : QueuedReply}
    (at_ : queue[k]? = some taken)
    (first : ∀ j < k, ∀ other, queue[j]? = some other → other.way ≠ taken.way) :
    takeOldestTo taken.way queue = some (taken, queue.eraseIdx k) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  refine takeOldestTo_eq_some.mpr ⟨queue.take k, queue.drop (k + 1), ?_,
    List.eraseIdx_eq_take_drop_succ _ _, rfl, fun other among => ?_⟩
  · rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  · obtain ⟨j, lt, rfl⟩ := List.mem_take_iff_getElem.mp among
    exact first j (by omega) _ (List.getElem?_eq_getElem _)

end TcpProtoSpec.HostCalls
