import StackProofs.Acceptance.WholeStack

/-! # The octets a connection was given, read off TCP's record

`sentOn nm events` are the octets of the SENDs on `nm` that TCP took, since the last OPEN that was
answered with that name. `Program.gave` starts anew at an OPEN too, so the two can be compared with no
fact about how TCP chooses its names.

`userCalls` reads a call together with the answer right behind it. So it is a list of its own for each
of two pieces of a record only when the first piece ends with no call that waits for its answer
(`userCalls_append_answered`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The call opened nothing and gave no octets, and it has its answer. -/
def UserCall.Quiet : UserCall → Prop
  | .opened .. | .sent .. | .unanswered _ => False
  | _ => True

theorem AroundOpen.quiet {old new : Option TcpName} {c : UserCall} (around : AroundOpen old new c) : c.Quiet := by
  cases c <;> trivial

theorem Refusals.quiet {calls : List UserCall} (refused : Refusals calls) : ∀ c ∈ calls, c.Quiet := by
  intro c mem
  obtain ⟨_, _, rfl⟩ := refused c mem
  trivial

theorem ReceivesOf.quiet {calls : List UserCall} {nm : TcpName} {octets : List U8}
    (receives : ReceivesOf calls nm octets) : ∀ c ∈ calls, c.Quiet := by
  obtain ⟨parts, rfl, _⟩ := receives
  intro c mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  trivial

theorem Ends.quiet {o : Offsets} {s : Settings} {r : Records} {calls : List UserCall} {nm : Option TcpName}
    {ends : TcpName → UserCall} (ended_ : Ends o s r calls nm ends) (quiet : ∀ n, (ends n).Quiet) :
    ∀ c ∈ calls, c.Quiet := by
  cases nm with
  | none => exact Refusals.quiet ended_
  | some n =>
    rcases ended_ with rfl | ⟨refused, _⟩
    · intro c mem
      obtain rfl := List.mem_singleton.mp mem
      exact quiet n
    · exact refused.quiet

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

open Classical in
/-- What the connection `nm` was given by now, after one more call. -/
noncomputable def givenBy (nm : TcpName) (now : List U8) : UserCall → List U8
  | .opened _ n => if n = nm then [] else now
  | .sent n octets => if n = nm then now ++ octets else now
  | _ => now

/-- The octets the user gave the connection `nm` since the last OPEN that named it, in order. -/
noncomputable def sentOn (nm : TcpName) (events : List TcpLayerTopJoin.LayerEvSettle) : List U8 :=
  (userCalls events).foldl (givenBy nm) []

theorem sentOn_append (nm : TcpName) (a b : List TcpLayerTopJoin.LayerEvSettle)
    (answered : ∀ q, UserCall.unanswered q ∉ userCalls a) :
    sentOn nm (a ++ b) = (userCalls b).foldl (givenBy nm) (sentOn nm a) := by
  unfold sentOn
  rw [userCalls_append_answered a b answered, List.foldl_append]

theorem given_quiet (nm : TcpName) {calls : List UserCall} (quiet : ∀ c ∈ calls, c.Quiet) (now : List U8) :
    calls.foldl (givenBy nm) now = now := by
  induction calls with
  | nil => rfl
  | cons c rest ih =>
    have first : givenBy nm now c = now := by
      have := quiet c List.mem_cons_self
      cases c <;> first | rfl | exact this.elim
    rw [List.foldl_cons, first]
    exact ih fun x mem => quiet x (List.mem_cons_of_mem _ mem)

theorem given_opens {calls : List UserCall} {old : Option TcpName} {call : TcpHostCall} {nm : TcpName}
    (opens : OpensOnce calls old call nm) (now : List U8) : calls.foldl (givenBy nm) now = [] := by
  obtain ⟨before, after, rfl, around⟩ := opens
  rw [List.foldl_append, List.foldl_cons,
    given_quiet nm fun c mem => (around c (List.mem_append_right _ mem)).quiet]
  simp [givenBy]

theorem given_opens_other {calls : List UserCall} {old : Option TcpName} {call : TcpHostCall} {nm other : TcpName}
    (opens : OpensOnce calls old call nm) (ne : nm ≠ other) (now : List U8) :
    calls.foldl (givenBy other) now = now := by
  obtain ⟨before, after, rfl, around⟩ := opens
  rw [List.foldl_append, List.foldl_cons,
    given_quiet other fun c mem => (around c (List.mem_append_right _ mem)).quiet,
    given_quiet other fun c mem => (around c (List.mem_append_left _ mem)).quiet]
  simp [givenBy, ne]

theorem given_sends {calls : List UserCall} {nm : TcpName} {octets : List U8} (sends : SendsOf calls nm octets)
    (now : List U8) : calls.foldl (givenBy nm) now = now ++ octets := by
  obtain ⟨parts, rfl, rfl⟩ := sends
  induction parts generalizing now with
  | nil => simp
  | cons part rest ih => rw [List.map_cons, List.foldl_cons, ih]; simp [givenBy]

theorem given_sends_other {calls : List UserCall} {nm other : TcpName} {octets : List U8}
    (sends : SendsOf calls nm octets) (ne : nm ≠ other) (now : List U8) :
    calls.foldl (givenBy other) now = now := by
  obtain ⟨parts, rfl, -⟩ := sends
  induction parts generalizing now with
  | nil => rfl
  | cons part rest ih => rw [List.map_cons, List.foldl_cons, ih]; simp [givenBy, ne]

theorem OpensOnce.answered {calls : List UserCall} {old : Option TcpName} {call : TcpHostCall} {nm : TcpName}
    (opens : OpensOnce calls old call nm) (q : TcpHostCall) : UserCall.unanswered q ∉ calls := by
  obtain ⟨before, after, rfl, around⟩ := opens
  intro mem
  rcases List.mem_append.mp mem with mem | mem
  · exact (around _ (List.mem_append_left _ mem)).quiet
  · rcases List.mem_cons.mp mem with eq | mem
    · cases eq
    · exact (around _ (List.mem_append_right _ mem)).quiet

theorem SendsOf.answered {calls : List UserCall} {nm : TcpName} {octets : List U8} (sends : SendsOf calls nm octets)
    (q : TcpHostCall) : UserCall.unanswered q ∉ calls := by
  obtain ⟨parts, rfl, _⟩ := sends
  intro mem
  obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
  cases eq

end StackAccept
