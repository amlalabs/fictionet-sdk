import StackProofs.Top.Glue.PollNativeIpRingUnique
import StackProofs.Top.Glue.PollNativeIpOwedReason
import StackProofs.Top.Glue.PollNativeIpAdmissionCalls

/-! # Over a run of calls: who made each owed message, and what made it leave

One call says it of its own steps. Here a list of calls says it of the whole book: every message
that is new was appended by the literal run of its writer in one of these calls, and every message
that left, left by one of them, with the reason that call was given. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `call` made the message of `entry`: its writer ran in that call, at the clock the entry has,
and the ring the literal run returned is the ring before and then this message. The run leaves room
for no other: whatever message its ring is read to end with is this one. -/
def IpOwedEntry.MadeBy (entry : IpOwedEntry) (call : IpCallAt R MB) : Prop :=
  ∃ (writing : IpOwedWriting R MB) (host after : StackDifftest.StackHost R MB) (owed : List StackBoundary.Frame),
    entry.writer = writing.writer ∧ entry.madeAt = host.now ∧ writing.Of call host ∧ writing.Ran host after ∧
    Owes (ipMem R MB) host.icmp owed ∧ Owes (ipMem R MB) after.icmp (owed ++ [entry.made]) ∧
    ∀ {after' owed' frame}, writing.Ran host after' → Owes (ipMem R MB) host.icmp owed' →
      Owes (ipMem R MB) after'.icmp (owed' ++ [frame]) → frame = entry.made

/-- Every message made so far, those that left first. -/
def IpOwedBook.entries (book : IpOwedBook) : List IpOwedEntry := book.left.map (·.entry) ++ book.pending

/-- The same message, perhaps checked again or sent another way since. -/
private def Same (one two : IpOwedEntry) : Prop :=
  one.id = two.id ∧ one.writer = two.writer ∧ one.madeAt = two.madeAt ∧ one.made = two.made

private theorem Same.refl (entry : IpOwedEntry) : Same entry entry := ⟨rfl, rfl, rfl, rfl⟩

private theorem Same.madeBy {one two : IpOwedEntry} (same : Same one two) {call : IpCallAt R MB} (made : one.MadeBy call) :
    two.MadeBy call := by
  obtain ⟨_, writer, at_, frame⟩ := same
  unfold IpOwedEntry.MadeBy at *
  rwa [← writer, ← at_, ← frame]

variable {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB} {book next : IpOwedBook}

/-- Each message after is one from before, or new and made by this call. -/
private def Made (call : IpCallAt R MB) (book next : IpOwedBook) : Prop :=
  book.births ≤ next.births ∧ ∀ entry ∈ next.entries,
    (∃ old ∈ book.entries, Same old entry) ∨ (book.births ≤ entry.id ∧ entry.MadeBy call)

private theorem made_of_old (births : next.births = book.births)
    (old : ∀ entry ∈ next.entries, ∃ was ∈ book.entries, Same was entry) : Made call book next :=
  ⟨births.ge, fun entry here => .inl (old entry here)⟩

private theorem recheck_same {view : IpAdmissionView} {family : reasm.Version} {clock : U64} {entry kept : IpOwedEntry}
    (checked : entry.recheck view family clock = some kept) : Same entry kept := by
  unfold IpOwedEntry.recheck at checked
  split at checked
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp checked
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases checked; exact .refl _

private theorem redirect_same {view : IpAdmissionView} {clock : U64} {gives : IpOwedEntry → Option (List UInt8)}
    (entry : IpOwedEntry) : Same entry (entry.redirect view clock gives) := by
  unfold IpOwedEntry.redirect
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem IpOwedStep.made_by (step : IpOwedStep call host book after next) : Made call book next := by
  have kept {left : List IpOwedLeft} {pending : List IpOwedEntry} {births : Nat} {entry : IpOwedEntry}
      (here : entry ∈ (IpOwedBook.mk births left pending).entries) : (∃ gone ∈ left, gone.entry = entry) ∨ entry ∈ pending :=
    (List.mem_append.mp here).imp List.mem_map.mp id
  have inLeft {gone : IpOwedLeft} (here : gone ∈ book.left) : gone.entry ∈ book.entries :=
    List.mem_append_left _ (List.mem_map.mpr ⟨gone, here, rfl⟩)
  have inPending {entry : IpOwedEntry} (here : entry ∈ book.pending) : entry ∈ book.entries := List.mem_append_right _ here
  cases step with
  | quiet => exact made_of_old rfl fun entry here => ⟨entry, here, .refl _⟩
  | @made _ _ writing frame of ran held appended settings passes =>
    refine ⟨Nat.le_succ _, fun entry here => ?_⟩
    rcases kept here with ⟨gone, at_, rfl⟩ | here
    · exact .inl ⟨_, inLeft at_, .refl _⟩
    rcases List.mem_append.mp here with here | here
    · exact .inl ⟨_, inPending here, .refl _⟩
    · obtain rfl := List.mem_singleton.mp here
      exact .inr ⟨le_rfl, writing, host, after, _, rfl, rfl, of, ran, held, appended, fun again held' appended' =>
        (ran.appends_one again held held' appended appended').2.symm⟩
  | rechecked =>
    refine made_of_old rfl fun entry here => ?_
    rcases kept here with ⟨gone, at_, rfl⟩ | here
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact ⟨_, inLeft at_, .refl _⟩
      · obtain ⟨old, was, rfl⟩ := List.mem_map.mp at_
        exact ⟨old, inPending (List.mem_filter.mp was).1, .refl _⟩
    · obtain ⟨old, at_, checked⟩ := List.mem_filterMap.mp here
      exact ⟨old, inPending at_, recheck_same checked⟩
  | redirected =>
    refine made_of_old rfl fun entry here => ?_
    rcases kept here with ⟨gone, at_, rfl⟩ | here
    · exact ⟨_, inLeft at_, .refl _⟩
    · obtain ⟨old, at_, rfl⟩ := List.mem_map.mp here
      exact ⟨old, inPending at_, redirect_same old⟩
  | sent oldest | unsent _ oldest =>
    refine made_of_old rfl fun entry here => ?_
    rcases kept here with ⟨gone, at_, rfl⟩ | here
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact ⟨_, inLeft at_, .refl _⟩
      · obtain rfl := List.mem_singleton.mp at_
        exact ⟨_, inPending (by rw [oldest]; exact List.mem_cons_self ..), .refl _⟩
    · exact ⟨_, inPending (by rw [oldest]; exact List.mem_cons_of_mem _ here), .refl _⟩
  | outgrown _ _ lost rest pending =>
    refine made_of_old rfl fun entry here => ?_
    rcases kept here with ⟨gone, at_, rfl⟩ | here
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact ⟨_, inLeft at_, .refl _⟩
      · obtain ⟨old, was, rfl⟩ := List.mem_map.mp at_
        exact ⟨old, inPending (by rw [pending]; exact List.mem_append_left _ was), .refl _⟩
    · exact ⟨_, inPending (by rw [pending]; exact List.mem_append_right _ here), .refl _⟩
  | unreachable =>
    refine made_of_old rfl fun entry here => ?_
    rcases kept here with ⟨gone, at_, rfl⟩ | here
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact ⟨_, inLeft at_, .refl _⟩
      · obtain ⟨old, was, rfl⟩ := List.mem_map.mp at_
        exact ⟨old, inPending (List.mem_filter.mp was).1, .refl _⟩
    · exact ⟨_, inPending (List.mem_filter.mp here).1, .refl _⟩

private theorem IpOwedRun.made_by (run : IpOwedRun call host book after next) : Made call book next := by
  induction run with
  | refl => exact made_of_old rfl fun entry here => ⟨entry, here, .refl _⟩
  | step first _ _ ih =>
    obtain ⟨births, one⟩ := first.made_by
    obtain ⟨births', two⟩ := ih
    refine ⟨births.trans births', fun entry here => ?_⟩
    rcases two entry here with ⟨old, at_, same⟩ | ⟨new, made⟩
    · rcases one old at_ with ⟨older, at_, was⟩ | ⟨new, made⟩
      · exact .inl ⟨older, at_, was.1.trans same.1, was.2.1.trans same.2.1, was.2.2.1.trans same.2.2.1,
          was.2.2.2.trans same.2.2.2⟩
      · exact .inr ⟨same.1 ▸ new, same.madeBy made⟩
    · exact .inr ⟨births.trans new, made⟩

variable {calls : List (IpCallAt R MB)} {ip last : StackEffect.StackIp R MB}

/-- **Every new message was made by one of the calls.** New is one numbered from `births` on. -/
theorem IpOwedCalls.made_by (run : IpOwedCalls calls ip book last next) (here : book.At ip.host) :
    ∀ entry ∈ next.entries, book.births ≤ entry.id → ∃ call ∈ calls, entry.MadeBy call := by
  have whole : book.births ≤ next.births ∧ ∀ entry ∈ next.entries, (∃ old ∈ book.entries, Same old entry) ∨
      ∃ call ∈ calls, entry.MadeBy call := by
    clear here
    induction run with
    | none => exact ⟨le_rfl, fun entry here => .inl ⟨entry, here, .refl _⟩⟩
    | call first _ ih =>
      obtain ⟨births, one⟩ := first.run.made_by
      obtain ⟨births', two⟩ := ih
      refine ⟨births.trans births', fun entry here => ?_⟩
      rcases two entry here with ⟨old, at_, same⟩ | ⟨later, at_, made⟩
      · rcases one old at_ with ⟨older, at_, was⟩ | ⟨_, made⟩
        · exact .inl ⟨older, at_, was.1.trans same.1, was.2.1.trans same.2.1, was.2.2.1.trans same.2.2.1,
            was.2.2.2.trans same.2.2.2⟩
        · exact .inr ⟨_, List.mem_cons_self .., same.madeBy made⟩
      · exact .inr ⟨later, List.mem_cons_of_mem _ at_, made⟩
  intro entry at_ new
  rcases whole.2 entry at_ with ⟨old, at_, same⟩ | made
  · have named : old.id ∈ book.left.map (·.entry.id) ++ book.pending.map (·.id) := by
      rcases List.mem_append.mp at_ with at_ | at_
      · obtain ⟨gone, was, rfl⟩ := List.mem_map.mp at_
        exact List.mem_append_left _ (List.mem_map.mpr ⟨gone, was, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨old, at_, rfl⟩)
    have below := List.mem_range.mp (here.names.mem_iff.mp named)
    rw [same.1] at below
    omega
  · exact made

/-- **Every message that left, left by one of the calls**, with its reason: `unsent` with the one
that call was given, and sent only by an `emit`. -/
theorem IpOwedCalls.left_by (run : IpOwedCalls calls ip book last next) :
    ∃ more, next.left = book.left ++ more ∧ ∀ gone ∈ more, ∃ call ∈ calls, gone.By call := by
  induction run with
  | none => exact ⟨[], (List.append_nil _).symm, fun _ here => nomatch here⟩
  | call first _ ih =>
    obtain ⟨one, left, each⟩ := first.run.left_by
    obtain ⟨two, left', every⟩ := ih
    refine ⟨one ++ two, by rw [left', left, List.append_assoc], fun gone here => ?_⟩
    rcases List.mem_append.mp here with here | here
    · exact ⟨_, List.mem_cons_self .., each gone here⟩
    · obtain ⟨call, at_, by_⟩ := every gone here
      exact ⟨call, List.mem_cons_of_mem _ at_, by_⟩

#print axioms IpOwedCalls.made_by
#print axioms IpOwedCalls.left_by

end StackGlue.Poll
