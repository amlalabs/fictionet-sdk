import StackProofs.Top.Accept.MessagesWalk
import StackProofs.Top.Accept.OwedTurns

/-! # The answers of several polls

`MessagesAnswered` is about all polls since IP owed nothing. `AnsweredSince` says of them which answers went and which IP still owes.
A poll more keeps it (`AnsweredSince.poll`), and it says what `MessagesAnswered` asks (`AnsweredSince.shown`). -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open FictionetSpec.Ip (toWire)
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

/-- What `MessagesAnswered` supposes: over bare IPv4 the polls read a few plain packets, and no fragment ever came. `came` are the
frames among which the errors are counted. -/
structure PlainPolls (s : Settings) (g : Program) (held : List (Nat × Nat)) (came : List (List U8)) (polls : List Step) : Prop where
  bare : s.medium = .Ip
  groups : g.groups = []
  six : g.addrs true = []
  whole : ∀ f ∈ g.got, word f.2 6 % 16384 = 0
  few : (polls.flatMap (·.read)).length ≤ 4
  plain : ∀ f ∈ polls.flatMap (·.read), PlainEcho held (min g.limit.val s.mtu.val) f ∨
    ((NoReceiver g held (min g.limit.val s.mtu.val) f ∨ NoProtocol held (min g.limit.val s.mtu.val) f) ∧
      (came.filter notEcho).length ≤ 10)

/-- It held before the program knew more of its sockets and before more frames came. -/
theorem PlainPolls.before {s : Settings} {g later : Program} {held : List (Nat × Nat)} {came came' : List (List U8)}
    {polls more : List Step} (plain : PlainPolls s later held came' (polls ++ more)) (limit : later.limit = g.limit)
    (groups : later.groups = g.groups) (addrs : later.addrs = g.addrs) (got : g.got.Sublist later.got) (came_ : came.Sublist came')
    (udps : ∀ h ∈ g.udps, ∀ at_, g.port h = some at_ → h ∈ later.udps ∧ later.port h = some at_) :
    PlainPolls s g held came polls where
  bare := plain.bare
  groups := groups ▸ plain.groups
  six := addrs ▸ plain.six
  whole f here := plain.whole f (got.subset here)
  few := by have := plain.few; rw [List.flatMap_append, List.length_append] at this; omega
  plain f here := by
    have := plain.plain f (by rw [List.flatMap_append]; exact List.mem_append_left _ here)
    rw [limit] at this
    exact this.imp_right fun ⟨kind, few⟩ => ⟨kind.imp_left fun ⟨packet, udp, long, length, sum, none_⟩ =>
      ⟨packet, udp, long, length, sum, fun h mine slot port at_ => have ⟨mine, at_⟩ := udps h mine _ at_; none_ h mine slot port at_⟩,
      ((came_.filter _).length_le).trans few⟩

/-- `p` answers the frame `f` on the wire. -/
theorem OwedFor.wire {f : List U8} {a : StackBoundary.Frame} (owed : OwedFor f a) : Answers4 f (toWire a.bytes) :=
  owed.1 _ (ipWire_toWire _).symm

open Classical in
/-- Of the packets that `polls` read those in `asked` are answered: the answers `gone` went, in order, and IP owes `left` at `clock`.
While it owes any, the frames of TCP and UDP took turns with the others; `own` is whether the last frame was one of the others. -/
structure AnsweredSince (g : Program) (held : List (Nat × Nat)) (clock : Int) (polls : List Step) (asked : List (List (List U8)))
    (gone left : List StackBoundary.Frame) (own : Bool) : Prop where
  each : List.Forall₂ (fun poll asked =>
    (poll.read.filter fun p => ∀ t, poll.now ≤ t → t ≤ clock → HasHop g held t p).Sublist asked ∧
    asked.Sublist (poll.read.filter fun p => MayHaveHop g held poll.now p)) polls asked
  answers : List.Forall₂ OwedFor asked.flatten (gone ++ left)
  sent : (polls.flatMap (·.wrote)).filter isIcmp4 = gone.map fun f => toWire f.bytes
  turns : ∀ earlier poll later, polls = earlier ++ poll :: later →
    gone.length < (asked.take (earlier.length + 1)).flatten.length → InTurns own ((poll :: later).flatMap (·.wrote))

namespace AnsweredSince

variable {g later : Program} {held : List (Nat × Nat)} {clock clock' : Int} {polls : List Step} {step : Step}
  {asked : List (List (List U8))} {asks : List (List U8)} {gone sent owed more left : List StackBoundary.Frame} {own own' : Bool}

/-- The packets that are answered are among those that the polls read. -/
theorem read (since : AnsweredSince g held clock polls asked gone left own) : asked.flatten.Sublist (polls.flatMap (·.read)) := by
  have each := since.each
  clear since
  induction each with
  | nil => exact .slnil
  | cons one _ ih => simpa using (one.2.trans List.filter_sublist).append ih

theorem start : AnsweredSince g held clock [] [] [] [] own :=
  ⟨.nil, .nil, rfl, fun _ _ _ none_ => by simp at none_⟩

/-- It stays when more frames came, and as time passes. -/
theorem mono (since : AnsweredSince g held clock polls asked gone left own) (got : g.got.Sublist later.got)
    (routes : later.routes = g.routes) (time : clock ≤ clock') : AnsweredSince later held clock' polls asked gone left own := by
  classical
  have redirected {dst : Nat} : Redirected g dst → Redirected later dst := fun ⟨f, here, to_⟩ => ⟨f, got.subset here, to_⟩
  refine { since with each := since.each.imp fun poll asked ⟨all, sole⟩ =>
    ⟨(List.monotone_filter_right _ fun p has => ?_).trans all, sole.trans (List.monotone_filter_right _ fun p may => ?_)⟩ }
  · simp only [decide_eq_true_eq] at has ⊢
    intro t from_ to_
    have := has t from_ (to_.trans time)
    unfold HasHop at this ⊢
    rw [routes] at this
    exact this.imp_right (And.imp_left (mt redirected))
  · simp only [decide_eq_true_eq] at may ⊢
    unfold MayHaveHop at may ⊢
    rw [routes]
    exact may.imp_right (Or.imp_left redirected)

/-- **A poll more**: it read packets with the answers `more`, and of all that was owed `sent` went. -/
theorem poll (since : AnsweredSince g held clock polls asked gone owed own) (time : clock ≤ step.now)
    (answers : AnswersTo g held step.now step.read asks more) (all : owed ++ more = sent ++ left)
    (wrote : step.wrote.filter isIcmp4 = sent.map fun f => toWire f.bytes)
    (turns : left = [] ∨ ∀ past, InTurns own past → InTurns own' (past ++ step.wrote)) :
    AnsweredSince g held step.now (polls ++ [step]) (asked ++ [asks]) (gone ++ sent) left own' := by
  classical
  have since := since.mono (.refl _) rfl time
  have whole : List.Forall₂ OwedFor (asked ++ [asks]).flatten ((gone ++ sent) ++ left) := by
    rw [List.append_assoc, ← all, ← List.append_assoc, List.flatten_append, List.flatten_singleton]
    exact List.rel_append since.answers answers.answers
  refine ⟨List.rel_append since.each (.cons ⟨?_, answers.sole⟩ .nil), whole, ?_, fun earlier one later split short => ?_⟩
  · exact (List.monotone_filter_right _ fun p has => by
      simp only [decide_eq_true_eq] at has ⊢; exact has _ le_rfl le_rfl).trans answers.all
  · rw [List.flatMap_append, List.filter_append, since.sent, List.flatMap_singleton, wrote, List.map_append]
  · have turns := turns.resolve_left fun none_ => by
      have := whole.length_eq
      have := ((List.take_sublist (earlier.length + 1) (asked ++ [asks])).flatten).length_le
      subst none_
      simp only [List.length_append, List.length_nil] at *
      omega
    rcases List.eq_nil_or_concat later with rfl | ⟨later, last, rfl⟩
    · obtain ⟨rfl, same⟩ := List.append_inj' split rfl
      cases same
      simpa using turns [] (by cases own <;> simp [InTurns])
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at split
      obtain ⟨rfl, same⟩ := List.append_inj' split rfl
      cases same
      rw [List.concat_eq_append, ← List.cons_append, List.flatMap_append, List.flatMap_singleton]
      refine turns _ (since.turns earlier one later rfl ?_)
      have length := since.each.length_eq
      rw [List.take_append_of_le_length (by simp [← length])] at short
      rw [List.length_append] at short
      omega

/-- **What `MessagesAnswered` asks.** -/
theorem shown {refused : Nat → Prop} {behind : Prop} [Decidable behind]
    (since : AnsweredSince g held clock polls asked gone left own)
    (why : left = [] ∨ behind ∨ ∃ f, left.head? = some f ∧ refused f.bytes.length) :
    let sent := (polls.flatMap (·.wrote)).filter isIcmp4
    Replies refused (decide behind) asked.flatten sent ∧ TakeTurns polls asked sent := by
  dsimp only
  rw [since.sent]
  refine ⟨.of_sent (left := left.map fun f => toWire f.bytes) ?_ ?_, fun earlier one later split short => ?_⟩
  · rw [← List.map_append, List.forall₂_map_right_iff]
    exact since.answers.imp fun _ _ => OwedFor.wire
  · refine why.imp (fun none_ => by rw [none_]; rfl) (Or.imp decide_eq_true fun ⟨f, first, here⟩ => ⟨_, by rw [List.head?_map, first]; rfl, ?_⟩)
    rwa [← ipWire_length, ipWire_toWire]
  · have := since.turns earlier one later split (by simpa using short)
    unfold InTurns at this
    exact (Nat.le_add_right ..).trans this

end AnsweredSince

end StackAccept
