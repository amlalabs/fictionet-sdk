import StackProofs.Top.Glue.PollNativeIpAdmissionCalls

/-! The clause on the owed messages of IP's state, for the laws of a public poll. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The IP layer at one point of the run and its book there. The model carries it: a step of the
run starts from the pair the step before it left. -/
structure IpOwedPoint (R MB : Usize) where
  ip : StackEffect.StackIp R MB
  book : IpOwedBook

/-- Where the run starts: the IP layer the constructor made owes nothing. -/
def IpOwedPoint.start (ip : StackEffect.StackIp R MB) : IpOwedPoint R MB := ⟨ip, .empty⟩

/-- `point` goes on to `next` by native calls in this order. `PublicModel.Follows` takes this, so
that no step can exchange the book for another. -/
def IpOwedPoint.GoesOn (point next : IpOwedPoint R MB) : Prop :=
  ∃ calls, IpOwedCalls calls point.ip point.book next.ip next.book

/-- The clause for the point `next`: it goes on from `before`, its book is that of its own IP
layer, and the messages it sent are `sent`: those that IP's whole log sends (`ipOwedOutputs`), in
order, with the same clock, octets, TOS and next hop. -/
structure IpOwedOutputs (before next : IpOwedPoint R MB) (sent : List (Nat × StackBoundary.Frame)) : Prop where
  follows : before.GoesOn next
  here : next.book.At next.ip.host
  sent : next.book.sent = sent

@[simp] theorem IpOwedPoint.GoesOn.refl (point : IpOwedPoint R MB) : point.GoesOn point := ⟨[], .none _ _⟩

theorem IpOwedPoint.GoesOn.trans {a b c : IpOwedPoint R MB} (first : a.GoesOn b) (next : b.GoesOn c) : a.GoesOn c := by
  obtain ⟨_, one⟩ := first
  obtain ⟨_, two⟩ := next
  exact ⟨_, one.trans two⟩

end StackGlue.Poll
