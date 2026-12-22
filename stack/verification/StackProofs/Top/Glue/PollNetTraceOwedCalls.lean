import StackProofs.Top.Glue.PollNativeIpRingUnique
import StackProofs.Top.Glue.PollNativeIpOwedReason
import StackProofs.Top.Glue.PollNativeIpAdmissionCalls

/-! # Over a run of calls: who made each owed message, and what made it leave

A run of calls has one row for each call, with the book before and after it. A message that is
new was appended by the literal run of its writer within one of them, and the message's number says
which: only that row takes the count of births past it. A message that left has its place in the
book's list, and only one row takes the length of that list past it. So two equal calls are not
mixed up: each has its own index, and its own reached host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerQueue
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- One step of a run that makes the checks `checks`, with the run before it and the run after it. -/
structure IpOwedPart (call : IpCallAt R MB) (checks : List IpOwedCheck) (start finish : StackDifftest.StackHost R MB)
    (book next : IpOwedBook) (host after : StackDifftest.StackHost R MB) (here there : IpOwedBook) : Prop where
  parts : ∃ earlier now later, checks = earlier ++ (now ++ later) ∧ IpOwedRun call start book host here earlier ∧
    IpOwedStep call host here after there now ∧ IpOwedRun call after there finish next later

/-- One step of the run of `call`, with the run before it and the run after it. The whole run makes
every check and Redirect of the call, in the native order, and no other. -/
def IpOwedWithin (call : IpCallAt R MB) (start finish : StackDifftest.StackHost R MB) (book next : IpOwedBook)
    (host after : StackDifftest.StackHost R MB) (here there : IpOwedBook) : Prop :=
  ∃ checks, call.Checks checks ∧ IpOwedPart call checks start finish book next host after here there

/-- That step made the message of `entry`, and gave it its number. Its writer ran on the host the
call had then, at the clock the entry has, and the ring the literal run returned is the ring before
and then this message. The run leaves room for no other: whatever message its ring is read to end
with is this one. -/
def IpOwedEntry.MadeAt (entry : IpOwedEntry) (call : IpCallAt R MB) (host after : StackDifftest.StackHost R MB)
    (here there : IpOwedBook) : Prop :=
  entry.id = here.births ∧ there.births = here.births + 1 ∧ ∃ writing : IpOwedWriting R MB,
    entry.writer = writing.writer ∧ entry.madeAt = host.now ∧ writing.Of call host ∧ writing.Ran host after ∧
    Owes (ipMem R MB) host.icmp (here.pending.map (·.frame)) ∧
    Owes (ipMem R MB) after.icmp (here.pending.map (·.frame) ++ [entry.made]) ∧
    ∀ {after' owed' frame}, writing.Ran host after' → Owes (ipMem R MB) host.icmp owed' →
      Owes (ipMem R MB) after'.icmp (owed' ++ [frame]) → frame = entry.made

/-- Every message made so far, those that left first. -/
def IpOwedBook.entries (book : IpOwedBook) : List IpOwedEntry := book.left.map (·.entry) ++ book.pending

/-- The same message, perhaps checked again or sent another way since. -/
private def Same (one two : IpOwedEntry) : Prop :=
  one.id = two.id ∧ one.writer = two.writer ∧ one.madeAt = two.madeAt ∧ one.made = two.made

private theorem Same.trans {one two three : IpOwedEntry} (first : Same one two) (next : Same two three) : Same one three :=
  ⟨first.1.trans next.1, first.2.1.trans next.2.1, first.2.2.1.trans next.2.2.1, first.2.2.2.trans next.2.2.2⟩

private theorem Same.refl (entry : IpOwedEntry) : Same entry entry := ⟨rfl, rfl, rfl, rfl⟩

private theorem Same.madeAt {one two : IpOwedEntry} (same : Same one two) {call : IpCallAt R MB}
    {host after : StackDifftest.StackHost R MB} {here there : IpOwedBook} (made : one.MadeAt call host after here there) :
    two.MadeAt call host after here there := by
  obtain ⟨id, writer, at_, frame⟩ := same
  unfold IpOwedEntry.MadeAt at *
  rwa [← id, ← writer, ← at_, ← frame]

variable {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB} {book next : IpOwedBook}
  {checks : List IpOwedCheck}

/-- Each message after a step is one from before, or new and made by it. -/
private def Made (call : IpCallAt R MB) (host after : StackDifftest.StackHost R MB) (book next : IpOwedBook) : Prop :=
  book.births ≤ next.births ∧ ∀ entry ∈ next.entries,
    (∃ old ∈ book.entries, Same old entry) ∨ entry.MadeAt call host after book next

private theorem made_of_old (births : next.births = book.births)
    (old : ∀ entry ∈ next.entries, ∃ was ∈ book.entries, Same was entry) : Made call host after book next :=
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

private theorem IpOwedStep.births_made (step : IpOwedStep call host book after next checks) : Made call host after book next := by
  have kept {left : List IpOwedLeft} {pending : List IpOwedEntry} {births : Nat} {entry : IpOwedEntry}
      (here : entry ∈ (IpOwedBook.mk births left pending).entries) : (∃ gone ∈ left, gone.entry = entry) ∨ entry ∈ pending :=
    (List.mem_append.mp here).imp List.mem_map.mp id
  have inLeft {gone : IpOwedLeft} (here : gone ∈ book.left) : gone.entry ∈ book.entries :=
    List.mem_append_left _ (List.mem_map.mpr ⟨gone, here, rfl⟩)
  have inPending {entry : IpOwedEntry} (here : entry ∈ book.pending) : entry ∈ book.entries := List.mem_append_right _ here
  cases step with
  | quiet | ignored => exact made_of_old rfl fun entry here => ⟨entry, here, .refl _⟩
  | @made _ _ writing frame of ran held appended settings passes =>
    refine ⟨Nat.le_succ _, fun entry here => ?_⟩
    rcases kept here with ⟨gone, at_, rfl⟩ | here
    · exact .inl ⟨_, inLeft at_, .refl _⟩
    rcases List.mem_append.mp here with here | here
    · exact .inl ⟨_, inPending here, .refl _⟩
    · obtain rfl := List.mem_singleton.mp here
      exact .inr ⟨rfl, rfl, writing, rfl, rfl, of, ran, held, appended, fun again held' appended' =>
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
  | sent oldest | unsent _ _ oldest =>
    refine made_of_old rfl fun entry here => ?_
    rcases kept here with ⟨gone, at_, rfl⟩ | here
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact ⟨_, inLeft at_, .refl _⟩
      · obtain rfl := List.mem_singleton.mp at_
        exact ⟨_, inPending (by rw [oldest]; exact List.mem_cons_self ..), .refl _⟩
    · exact ⟨_, inPending (by rw [oldest]; exact List.mem_cons_of_mem _ here), .refl _⟩
  | outgrown _ _ _ lost rest pending =>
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

/-- A part of the rest of a run is a part of the run. -/
private theorem IpOwedPart.behind {middle host' after' : StackDifftest.StackHost R MB} {between here there : IpOwedBook}
    {more : List IpOwedCheck} (part : IpOwedPart call more middle after between next host' after' here there)
    (first : IpOwedStep call host book middle between checks)
    (ring : Owes (ipMem R MB) middle.icmp (between.pending.map (·.frame))) :
    IpOwedPart call (checks ++ more) host after book next host' after' here there := by
  obtain ⟨earlier, now, later, rfl, before, step, rest⟩ := part
  exact ⟨checks ++ earlier, now, later, by rw [List.append_assoc], .step first ring before, step, rest⟩

/-- A run of one call: each message after it is one from before, or one step within it made it. -/
private theorem IpOwedRun.made (run : IpOwedRun call host book after next checks) : book.births ≤ next.births ∧
    ∀ entry ∈ next.entries, (∃ old ∈ book.entries, Same old entry) ∨ ∃ at_ to_ here there,
      IpOwedPart call checks host after book next at_ to_ here there ∧ entry.MadeAt call at_ to_ here there := by
  induction run with
  | refl => exact ⟨le_rfl, fun entry here => .inl ⟨entry, here, .refl _⟩⟩
  | step first ring rest ih =>
    obtain ⟨births, one⟩ := first.births_made
    obtain ⟨births', two⟩ := ih
    refine ⟨births.trans births', fun entry here => ?_⟩
    rcases two entry here with ⟨old, at_, same⟩ | ⟨_, _, _, _, within, made⟩
    · rcases one old at_ with ⟨older, at_, was⟩ | made
      · exact .inl ⟨older, at_, was.trans same⟩
      · exact .inr ⟨_, _, _, _, ⟨[], _, _, rfl, .refl _ _, first, rest⟩, same.madeAt made⟩
    · exact .inr ⟨_, _, _, _, within.behind first ring, made⟩

/-- A run of one call: each message that left stands in the book at the place where one step within
the call put it, and left by that call. -/
private theorem IpOwedRun.left_at (run : IpOwedRun call host book after next checks) :
    book.left.length ≤ next.left.length ∧ (∀ (k : Nat) (gone : IpOwedLeft), book.left[k]? = some gone → next.left[k]? = some gone) ∧
    ∀ (k : Nat) (gone : IpOwedLeft), next.left[k]? = some gone → book.left.length ≤ k → ∃ at_ to_ here there,
      IpOwedPart call checks host after book next at_ to_ here there ∧
        here.left.length ≤ k ∧ there.left[k]? = some gone ∧ gone.By call := by
  induction run with
  | refl host book =>
    exact ⟨le_rfl, fun _ _ => id, fun k gone here past => by
      rw [List.getElem?_eq_none past] at here; cases here⟩
  | @step _ _ _ book middle _ _ _ first ring rest ih =>
    obtain ⟨more, is_, each⟩ := first.left_by
    obtain ⟨longer, keeps, all⟩ := ih
    have length : book.left.length ≤ middle.left.length := by rw [is_, List.length_append]; omega
    have kept : ∀ (k : Nat) (gone : IpOwedLeft), book.left[k]? = some gone → middle.left[k]? = some gone := by
      intro k gone here
      rw [is_, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]; exact here
    refine ⟨length.trans longer, fun k gone here => keeps k gone (kept k gone here), fun k gone here past => ?_⟩
    by_cases inside : k < middle.left.length
    · obtain ⟨gone', was⟩ : ∃ gone', middle.left[k]? = some gone' := ⟨_, List.getElem?_eq_getElem inside⟩
      obtain rfl := Option.some.inj ((keeps k gone' was).symm.trans here)
      refine ⟨_, _, _, _, ⟨[], _, _, rfl, .refl _ _, first, rest⟩, past, was, each _ ?_⟩
      rw [is_, List.getElem?_append_right past] at was
      exact List.mem_of_getElem? was
    · obtain ⟨_, _, _, _, within, begin_, there, by_⟩ := all k gone here (not_lt.mp inside)
      exact ⟨_, _, _, _, within.behind first ring, begin_, there, by_⟩

private theorem IpCallAt.Goes.made (goes : call.Goes book next) : book.births ≤ next.births ∧
    ∀ entry ∈ next.entries, (∃ old ∈ book.entries, Same old entry) ∨ ∃ at_ to_ here there,
      IpOwedWithin call call.before.host call.after.host book next at_ to_ here there ∧
        entry.MadeAt call at_ to_ here there := by
  obtain ⟨checks, all, run⟩ := goes
  exact ⟨run.made.1, fun entry here => (run.made.2 entry here).imp id fun ⟨a, b, c, d, part, made⟩ =>
    ⟨a, b, c, d, ⟨checks, all, part⟩, made⟩⟩

private theorem IpCallAt.Goes.left_at (goes : call.Goes book next) :
    book.left.length ≤ next.left.length ∧
      (∀ (k : Nat) (gone : IpOwedLeft), book.left[k]? = some gone → next.left[k]? = some gone) ∧
      ∀ (k : Nat) (gone : IpOwedLeft), next.left[k]? = some gone → book.left.length ≤ k → ∃ at_ to_ here there,
        IpOwedWithin call call.before.host call.after.host book next at_ to_ here there ∧
          here.left.length ≤ k ∧ there.left[k]? = some gone ∧ gone.By call := by
  obtain ⟨checks, all, run⟩ := goes
  exact ⟨run.left_at.1, run.left_at.2.1, fun k gone here past =>
    let ⟨a, b, c, d, part, rest⟩ := run.left_at.2.2 k gone here past
    ⟨a, b, c, d, ⟨checks, all, part⟩, rest⟩⟩

/-- One call of a run, with the book before it and the book after it. -/
structure IpOwedRow (R MB : Usize) where
  call : IpCallAt R MB
  book : IpOwedBook
  next : IpOwedBook

/-- `IpOwedCalls` with its books written down: one row for each call. -/
inductive IpOwedRows : List (IpOwedRow R MB) → StackEffect.StackIp R MB → IpOwedBook →
    StackEffect.StackIp R MB → IpOwedBook → Prop
  | none (ip : StackEffect.StackIp R MB) (book : IpOwedBook) : IpOwedRows [] ip book ip book
  | call {call : IpCallAt R MB} {rows : List (IpOwedRow R MB)} {after : StackEffect.StackIp R MB}
      {book next last : IpOwedBook} (first : IpOwedCall call book next)
      (rest : IpOwedRows rows call.after next after last) : IpOwedRows (⟨call, book, next⟩ :: rows) call.before book after last

variable {calls : List (IpCallAt R MB)} {ip last : StackEffect.StackIp R MB}

theorem IpOwedCalls.with_rows (run : IpOwedCalls calls ip book last next) :
    ∃ rows, IpOwedRows rows ip book last next ∧ rows.map (·.call) = calls := by
  induction run with
  | none => exact ⟨[], .none _ _, rfl⟩
  | call first _ ih =>
    obtain ⟨rows, run, named⟩ := ih
    exact ⟨_, .call first run, by rw [List.map_cons, named]⟩

variable {rows : List (IpOwedRow R MB)}

/-- The row `index`, and no other, took the measure `f` of the book past `n`. -/
def IpOwedRows.Passes (rows : List (IpOwedRow R MB)) (f : IpOwedBook → Nat) (n index : Nat) (row : IpOwedRow R MB) : Prop :=
  rows[index]? = some row ∧ f row.book ≤ n ∧ n < f row.next ∧
    ∀ (j : Nat) (other : IpOwedRow R MB), rows[j]? = some other → f other.book ≤ n → n < f other.next → j = index

/-- A measure that no call lowers: one row passes each value. -/
private theorem IpOwedRows.one {f : IpOwedBook → Nat} (grows : ∀ {call : IpCallAt R MB} {book next},
      IpOwedCall call book next → f book ≤ f next) (run : IpOwedRows rows ip book last next) :
    f book ≤ f next ∧ (∀ (j : Nat) (other : IpOwedRow R MB), rows[j]? = some other → f book ≤ f other.book) ∧
      ∀ (n i j : Nat) (one two : IpOwedRow R MB), rows[i]? = some one → rows[j]? = some two →
        f one.book ≤ n → n < f one.next → f two.book ≤ n → n < f two.next → i = j := by
  induction run with
  | none => exact ⟨le_rfl, fun _ _ no => (nomatch no), fun _ _ _ _ _ no => (nomatch no)⟩
  | call first _ ih =>
    obtain ⟨more, after, single⟩ := ih
    have step := grows first
    refine ⟨step.trans more, fun j other here => ?_, fun n i j one two hi hj a b c d => ?_⟩
    · cases j with
      | zero => cases Option.some.inj here; exact le_rfl
      | succ j => exact step.trans (after j other here)
    · cases i with
      | zero =>
        cases Option.some.inj hi
        cases j with
        | zero => rfl
        | succ j => have := after j two hj; simp only at b; omega
      | succ i =>
        cases j with
        | zero => cases Option.some.inj hj; have := after i one hi; simp only at d; omega
        | succ j => exact congrArg _ (single n i j one two hi hj a b c d)

/-- **Every message made in the run has one row**: the only one that took the count of births past
its number. One step within that call made it. New is a message numbered from `births` on. -/
theorem IpOwedRows.made (run : IpOwedRows rows ip book last next) (here : book.At ip.host) :
    ∀ entry ∈ next.entries, book.births ≤ entry.id → ∃ index row, IpOwedRows.Passes rows (·.births) entry.id index row ∧
      ∃ host after was is_, IpOwedWithin row.call row.call.before.host row.call.after.host row.book row.next host after was is_ ∧
        entry.MadeAt row.call host after was is_ := by
  have single := (run.one (f := (·.births)) fun first => first.run.made.1).2.2
  have whole : ∀ entry ∈ next.entries, (∃ old ∈ book.entries, Same old entry) ∨
      ∃ (index : Nat) (row : IpOwedRow R MB), rows[index]? = some row ∧
      ∃ host after was is_, IpOwedWithin row.call row.call.before.host row.call.after.host row.book row.next host after was is_ ∧
        entry.MadeAt row.call host after was is_ := by
    clear here single
    induction run with
    | none => exact fun entry here => .inl ⟨entry, here, .refl _⟩
    | call first _ ih =>
      intro entry here
      rcases ih entry here with ⟨old, at_, same⟩ | ⟨index, row, at_, found⟩
      · rcases first.run.made.2 old at_ with ⟨older, at_, was⟩ | ⟨_, _, _, _, within, made⟩
        · exact .inl ⟨older, at_, was.trans same⟩
        · exact .inr ⟨0, _, rfl, _, _, _, _, within, same.madeAt made⟩
      · exact .inr ⟨index + 1, row, at_, found⟩
  intro entry at_ new
  rcases whole entry at_ with ⟨old, at_, same⟩ | ⟨index, row, read, host, after, was, is_, within, made⟩
  · have named : old.id ∈ book.left.map (·.entry.id) ++ book.pending.map (·.id) := by
      rcases List.mem_append.mp at_ with at_ | at_
      · obtain ⟨gone, was, rfl⟩ := List.mem_map.mp at_
        exact List.mem_append_left _ (List.mem_map.mpr ⟨gone, was, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨old, at_, rfl⟩)
    have below := List.mem_range.mp (here.names.mem_iff.mp named)
    rw [same.1] at below
    omega
  · obtain ⟨_, _, _, _, _, _, before, _, rest⟩ := id within
    have low := before.made.1
    have high := rest.made.1
    have id := made.1
    have one := made.2.1
    refine ⟨index, row, ⟨read, by simp only; omega, by simp only; omega, fun j other there a b =>
      single _ _ _ _ _ there read a b (by omega) (by omega)⟩, host, after, was, is_, within, made⟩

/-- **Every message that left in the run has one row**: the only one that took the list of those
that left past its place. One step within that call put it there, with the call's own reason. -/
theorem IpOwedRows.left (run : IpOwedRows rows ip book last next) :
    ∀ (k : Nat) (gone : IpOwedLeft), next.left[k]? = some gone → book.left.length ≤ k →
      ∃ index row, IpOwedRows.Passes rows (·.left.length) k index row ∧
      ∃ host after was is_, IpOwedWithin row.call row.call.before.host row.call.after.host row.book row.next host after was is_ ∧
        was.left.length ≤ k ∧ is_.left[k]? = some gone ∧ gone.By row.call := by
  have single := (run.one (f := (·.left.length)) fun first => first.run.left_at.1).2.2
  have whole : (∀ (k : Nat) (gone : IpOwedLeft), book.left[k]? = some gone → next.left[k]? = some gone) ∧
      ∀ (k : Nat) (gone : IpOwedLeft), next.left[k]? = some gone → book.left.length ≤ k →
      ∃ (index : Nat) (row : IpOwedRow R MB), rows[index]? = some row ∧
      ∃ host after was is_, IpOwedWithin row.call row.call.before.host row.call.after.host row.book row.next host after was is_ ∧
        was.left.length ≤ k ∧ is_.left[k]? = some gone ∧ gone.By row.call := by
    clear single
    induction run with
    | none => exact ⟨fun _ _ => id, fun k gone here past => by
        rw [List.getElem?_eq_none past] at here; cases here⟩
    | @call _ _ _ book middle _ first _ ih =>
      obtain ⟨keeps, all⟩ := ih
      obtain ⟨_, kept, each⟩ := first.run.left_at
      refine ⟨fun k gone here => keeps k gone (kept k gone here), fun k gone here past => ?_⟩
      by_cases inside : k < middle.left.length
      · obtain ⟨gone', was⟩ : ∃ gone', middle.left[k]? = some gone' := ⟨_, List.getElem?_eq_getElem inside⟩
        obtain rfl := Option.some.inj ((keeps k gone' was).symm.trans here)
        exact ⟨0, _, rfl, each k _ was past⟩
      · obtain ⟨index, row, at_, found⟩ := all k gone here (not_lt.mp inside)
        exact ⟨index + 1, row, at_, found⟩
  intro k gone here past
  obtain ⟨index, row, read, host, after, was, is_, within, begin_, there, by_⟩ := whole.2 k gone here past
  obtain ⟨_, _, _, _, _, _, before, _, rest⟩ := id within
  have low := before.left_at.1
  have high := rest.left_at.1
  have inside := (List.getElem?_eq_some_iff.mp there).1
  exact ⟨index, row, ⟨read, by simp only; omega, by simp only; omega, fun j other at_ a b =>
    single _ _ _ _ _ at_ read a b (by omega) (by omega)⟩, host, after, was, is_, within, begin_, there, by_⟩

#print axioms IpOwedCalls.with_rows
#print axioms IpOwedRows.made
#print axioms IpOwedRows.left

end StackGlue.Poll
