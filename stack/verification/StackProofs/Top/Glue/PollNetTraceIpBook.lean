import StackProofs.Top.Glue.PollNetTraceIpStill
import StackProofs.Top.Glue.PollNetTraceIpPartsRan
import StackProofs.Top.Glue.PollPublicPollJoinIpCalls
import StackProofs.Top.Glue.PollNativeIpAdmissionBoth
import StackProofs.Top.Glue.PollNativeIpOwedReason

/-! # The book of the owed messages goes on by the very calls of a step

From the calls as they ran, where each fits: the book of IP before them goes on, call by call, to
the book of IP after them, and it has sent what those calls sent. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {T : Type}

/-- One step, and the calls of it. -/
theorem ipCallsOf_one {R MB : Usize} {T : Type} (kind : IpStepKind T) (calls : List (IpCallAt R MB)) :
    ipCallsOf [⟨kind, calls⟩] = calls := by
  simp only [ipCallsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem IpCallAt.book {call : IpCallAt R MB} (ran : call.Ran) (fits : call.Fits) {book : IpOwedBook}
    (here : book.At call.before.host) :
    ∃ next, IpOwedCall call book next ∧ next.sent = book.sent ++ ipCallsSent [call] := by
  obtain ⟨op, now, ip, after⟩ := call
  have quiet (keeps : IpCallKeeps op now ip after) (none_ : ipCallsSent [⟨op, now, ip, after⟩] = []) :
      ∃ next, IpOwedCall ⟨op, now, ip, after⟩ book next ∧ next.sent = book.sent ++ ipCallsSent [⟨op, now, ip, after⟩] := by
    obtain ⟨next, run, there, _, sent⟩ := keeps book here (.inr (.inl rfl))
    exact ⟨next, ⟨ran, run, there⟩, by rw [none_, List.append_nil]; exact sent⟩
  change IpNativeCall op now ip after at ran
  cases ran with
  | arrive run => exact quiet (.arrive_of (fun _ _ packet => fits ⟨_, packet⟩) run) rfl
  | refused run => exact quiet (.refused run) rfl
  | release run => exact quiet (.release run) rfl
  | header run => exact quiet (.header run) rfl
  | wrap run => exact quiet (.wrap fits run) rfl
  | want run => exact quiet (.want run) rfl
  | prepare run => exact quiet (.prepare run) rfl
  | unsent run => exact quiet (.unsent run) rfl
  | deferredFor run => exact quiet (.deferredFor run) rfl
  | takeFailed6 run => exact quiet (.takeFailed6 run) rfl
  | lowerProgress run => exact quiet (.lowerProgress run) rfl
  | unblocked run => exact quiet (.unblocked run) rfl
  | pathTooBig run => exact quiet (.pathTooBig run) rfl
  | pathMtuClock run => exact quiet (.pathMtuClock run) rfl
  | acquiring run => exact quiet (.acquiring run) rfl
  | configure run => exact quiet (.configure run) rfl
  | emit front size run =>
    obtain ⟨entry, _, next, _, called, sent, octets, hop, tos⟩ := here.emit front size run
    refine ⟨next, called, sent.trans (congrArg (_ ++ ·) ?_)⟩
    simp only [ipCallsSent, List.filterMap_cons, List.filterMap_nil]
    rw [front]
    have same : entry.frame = ⟨entry.frame.nextHop, entry.frame.bytes, entry.frame.tos⟩ := rfl
    rw [same, ← hop, ← octets, ← tos]
    rfl
  | _ => exact fits.elim

theorem IpCallsRan.book {calls : List (IpCallAt R MB)} {ip after : StackEffect.StackIp R MB} (ran : IpCallsRan calls ip after)
    (fits : ∀ call ∈ calls, call.Fits) {book : IpOwedBook} (here : book.At ip.host) :
    ∃ last, IpOwedCalls calls ip book after last ∧ last.At after.host ∧ last.sent = book.sent ++ ipCallsSent calls := by
  induction ran generalizing book with
  | none ip => exact ⟨book, .none _ _, here, (List.append_nil _).symm⟩
  | @call op now ip middle _ rest one _ ih =>
    obtain ⟨next, called, sent⟩ := IpCallAt.book (call := ⟨op, now, ip, middle⟩) one (fits _ (List.mem_cons_self ..)) here
    obtain ⟨last, then_, there, sent'⟩ := ih (fun call here => fits call (List.mem_cons_of_mem _ here)) called.here
    refine ⟨last, .call called then_, there, ?_⟩
    rw [sent', sent, List.append_assoc, ← ipCallsSent_append]
    rfl

/-- Every call the steps list ran as it is named, each from the very IP layer the one before it
left, the book of the control messages went on by exactly those calls, and what it sent in them
is what those calls sent. -/
structure IpStepsRan (steps : List (IpStepMade R MB T)) (before next : IpOwedPoint R MB) : Prop where
  ran : IpCallsRan (ipCallsOf steps) before.ip next.ip
  book : IpOwedCalls (ipCallsOf steps) before.ip before.book next.ip next.book
  sent : next.book.sent = before.book.sent ++ ipCallsSent (ipCallsOf steps)

theorem IpStepsRan.none (point : IpOwedPoint R MB) : IpStepsRan (T := T) [] point point :=
  ⟨.none _, .none _ _, (List.append_nil _).symm⟩

theorem IpStepsRan.trans {a b : List (IpStepMade R MB T)} {x y z : IpOwedPoint R MB} (first : IpStepsRan a x y)
    (then_ : IpStepsRan b y z) : IpStepsRan (a ++ b) x z where
  ran := first.ran.steps then_.ran
  book := by rw [ipCallsOf_append]; exact first.book.trans then_.book
  sent := by rw [then_.sent, first.sent, ipCallsOf_append, ipCallsSent_append, List.append_assoc]

/-- The configure of a poll asks nothing and sends nothing. -/
theorem RoutesSteps.idle {p : PublicProfile} {timed cfg : p.Iface} {steps : List (IpStepMade p.R p.MB p.UdpTurn)}
    (made : RoutesSteps p timed cfg steps) : ∀ call ∈ ipCallsOf steps, call.Idle := by
  unfold RoutesSteps at made
  split at made
  · obtain ⟨_, _, rfl⟩ := made
    intro call here
    obtain rfl := List.mem_singleton.mp here
    exact IpOp.plain.idle trivial
  · rw [made]; simp [ipCallsOf]

/-- The configure and the pull of a poll are no steps of UDP. -/
theorem RoutesSteps.others {p : PublicProfile} {timed cfg : p.Iface} {steps : List (IpStepMade p.R p.MB p.UdpTurn)}
    (made : RoutesSteps p timed cfg steps) : ∀ step ∈ steps, ∀ turn, step.kind ≠ .udp turn := by
  unfold RoutesSteps at made
  split at made
  · obtain ⟨_, _, rfl⟩ := made; simp
  · rw [made]; simp

theorem PullSteps.others {p : PublicProfile} {s : Stack p.R p.MB} {set : p.Sockets}
    {steps : List (IpStepMade p.R p.MB p.UdpTurn)} (made : PullSteps p s set steps) :
    ∀ step ∈ steps, ∀ turn, step.kind ≠ .udp turn := by
  obtain ⟨_, _, rfl⟩ := made; simp

/-- Only an `emit` sends. -/
theorem IpOwedCall.sent_still {call : IpCallAt R MB} {book next : IpOwedBook} (called : IpOwedCall call book next)
    (quiet : ∀ room written, call.op ≠ .emit room written) : next.sent = book.sent := by
  obtain ⟨more, left, each⟩ := called.run.left_by
  unfold IpOwedBook.sent
  rw [left, List.filterMap_append]
  refine (congrArg (_ ++ ·) (List.filterMap_eq_nil_iff.mpr fun gone here => ?_)).trans (List.append_nil _)
  have by_ := each gone here
  unfold IpOwedLeft.By at by_
  split
  · rename_i how
    rw [how] at by_
    obtain ⟨_, _, same⟩ := by_
    exact (quiet _ _ same).elim
  · rfl

/-- The one call of a setter. -/
theorem IpStepsRan.own {call : IpCallAt R MB} {before next : IpOwedPoint R MB}
    (calls : IpOwedCalls [call] before.ip before.book next.ip next.book)
    (quiet : ∀ room written, call.op ≠ .emit room written) : IpStepsRan (T := T) [⟨.own, [call]⟩] before next := by
  obtain ⟨start, book⟩ := before
  obtain ⟨last, left⟩ := next
  have silent : ipCallsSent [call] = [] := by
    obtain ⟨op, _, _, _⟩ := call
    cases op <;> first | rfl | exact (quiet _ _ rfl).elim
  refine ⟨?_, by rw [ipCallsOf_one]; exact calls, ?_⟩
  · rw [ipCallsOf_one]
    cases calls with
    | call first rest => cases rest; exact .one first.ran
  · rw [ipCallsOf_one, silent, List.append_nil]
    cases calls with
    | call first rest => cases rest; exact first.sent_still quiet

#print axioms IpCallsRan.book

end StackGlue.Poll
