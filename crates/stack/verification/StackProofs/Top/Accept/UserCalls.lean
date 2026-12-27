import StackProofs.Acceptance.ProgramCall

/-! # The user's calls that a record of TCP holds

`userCalls` reads a call together with the answer right behind it. So it is a list of its own for each
of two pieces of a record only when the first piece ends with no call that waits for its answer
(`userCalls_append_answered`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace StackAccept

/-- A call on record is a call of the user. -/
theorem userCalls_ne_nil {events : List TcpLayerTopJoin.LayerEvSettle} {call data}
    (here : .above (.call (.inl (call, data))) ∈ events) : userCalls events ≠ [] := by
  fun_induction userCalls events with
  | case1 | case2 => exact List.cons_ne_nil _ _
  | case3 _ _ _ noCall ih =>
    rcases List.mem_cons.mp here with is | later
    · exact (noCall _ _ is.symm).elim
    · exact ih later
  | case4 => cases here

/-- A user call on record is a call among the events, with an answer among them or with none. -/
theorem mem_userCalls {events : List TcpLayerTopJoin.LayerEvSettle} {c : UserCall} (here : c ∈ userCalls events) :
    ∃ call data, .above (.call (.inl (call, data))) ∈ events ∧ (c = .unanswered call ∨
      ∃ answer out, .up (.answer (.inl (answer, out))) ∈ events ∧ c = userCallOf call data answer out) := by
  fun_induction userCalls events <;> grind

/-- An OPEN on record has its name among the answers. -/
theorem named_of_opened {events : List TcpLayerTopJoin.LayerEvSettle} {call : TcpHostCall} {nm : TcpName}
    (opened : .opened call nm ∈ userCalls events) : ∃ out, .up (.answer (.inl (.Named nm, out))) ∈ events := by
  obtain ⟨_, _, -, is | ⟨answer, out, there, is⟩⟩ := mem_userCalls opened
  · cases is
  · obtain rfl : answer = .Named nm := by unfold userCallOf at is; grind
    exact ⟨out, there⟩

/-- The user's calls of two pieces of a record, when every call of the first has its answer there. -/
theorem userCalls_append_answered (a b : List TcpLayerTopJoin.LayerEvSettle)
    (answered : ∀ q, UserCall.unanswered q ∉ userCalls a) :
    userCalls (a ++ b) = userCalls a ++ userCalls b := by
  fun_induction userCalls a with
  | case1 call data answer out rest ih =>
    simp only [List.cons_append, userCalls]
    rw [ih fun q mem => answered q (List.mem_cons_of_mem _ mem)]
  | case2 call data rest other ih => exact (answered call List.mem_cons_self).elim
  | case3 e rest noPair noCall ih =>
    rw [← ih answered, List.cons_append]
    rw [userCalls]
    · intro call data answer out rest' eq
      exact (noCall call data eq).elim
    · exact noCall
  | case4 => rfl

/-- The user calls of two lists of events joined, where the second does not begin with the answer of a call. -/
theorem userCalls_append_of_start {b : List TcpLayerTopJoin.LayerEvSettle}
    (starts : ∀ a, b.head? ≠ some (.up (.answer (.inl a))))
    (a : List TcpLayerTopJoin.LayerEvSettle) : userCalls (a ++ b) = userCalls a ++ userCalls b := by
  induction a using userCalls.induct with
  | case1 call data answer out rest ih => simp only [List.cons_append, userCalls, ih]
  | case2 call data rest none_ ih =>
    have still : ∀ answer out more, rest ++ b = .up (.answer (.inl (answer, out))) :: more → False := by
      intro answer out more is
      cases rest with
      | nil => exact starts (answer, out) (by rw [← List.nil_append b, is]; rfl)
      | cons y ys => obtain ⟨rfl, -⟩ := List.cons.inj is; exact none_ _ _ _ rfl
    rw [List.cons_append, userCalls.eq_2 _ _ _ still, userCalls.eq_2 _ _ _ none_, ih, List.cons_append]
  | case3 event rest _ none_ ih =>
    rw [List.cons_append, userCalls.eq_3 _ _ (by simp_all) (by simp_all), userCalls.eq_3 _ _ (by simp_all) none_, ih]
  | case4 => rfl

/-- A call of the user on record stays there. -/
theorem userCalls_mono {call : fictionet_interface_streams.tcp.TcpHostCall} {nm : TcpName}
    (more : List TcpLayerTopJoin.LayerEvSettle) : ∀ (events : List TcpLayerTopJoin.LayerEvSettle),
      .opened call nm ∈ userCalls events → .opened call nm ∈ userCalls (events ++ more) := by
  intro events
  fun_induction userCalls events with
  | case1 call' data answer out rest ih =>
    intro here
    simp only [List.cons_append, userCalls, List.mem_cons] at here ⊢
    exact here.imp_right ih
  | case2 call' data rest other ih =>
    intro here
    rcases List.mem_cons.mp here with bad | here
    · cases bad
    · cases rest with
      | nil => cases here
      | cons e rest =>
        have go := ih here
        rw [List.cons_append, List.cons_append, userCalls]
        · exact List.mem_cons_of_mem _ (by simpa using go)
        · intro answer out rest' same
          simp only [List.cons.injEq] at same
          exact other answer out rest (by rw [same.1])
  | case3 e rest none_ other ih =>
    intro here
    have go := ih here
    rw [List.cons_append, userCalls.eq_def]
    split
    · rename_i same
      exact (other _ _ (List.cons.inj same).1).elim
    · rename_i same
      exact (other _ _ (List.cons.inj same).1).elim
    · rename_i same
      exact (List.cons.inj same).2 ▸ go
    · rename_i same; cases same
  | case4 => intro here; cases here

/-- One event more before a list of events takes no call of the user from it. -/
theorem userCalls_cons {x : UserCall} (e : TcpLayerTopJoin.LayerEvSettle) {l : List TcpLayerTopJoin.LayerEvSettle}
    (here : x ∈ userCalls l) : x ∈ userCalls (e :: l) := by
  rw [userCalls.eq_def]
  split
  · rename_i same
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    simp only [userCalls] at here
    exact List.mem_cons_of_mem _ here
  · rename_i same
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact List.mem_cons_of_mem _ here
  · rename_i same
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact here
  · rename_i same; cases same

/-- An OPEN that came on record in a call is on the whole record. -/
theorem userCalls_of_more {x : UserCall} {more : List TcpLayerTopJoin.LayerEvSettle} (here : x ∈ userCalls more)
    (events : List TcpLayerTopJoin.LayerEvSettle) : x ∈ userCalls (events ++ more) := by
  induction events with
  | nil => exact here
  | cons e _ ih => exact userCalls_cons e ih

end StackAccept
