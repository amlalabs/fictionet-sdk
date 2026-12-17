import StackProofs.Top.Driven.Rel
import StackProofs.Top.Glue.PollNativeIpAdmissionBook

/-! The native calls on the stack's IP layer, each as the literal call, and the book of owed
messages over an ordered list of them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_stack
open StackDriven (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- One native call and what it does to the book, which is the book of the IP layer after it. -/
structure IpOwedCall (call : IpCallAt R MB) (book next : IpOwedBook) : Prop where
  ran : call.Ran
  run : IpOwedRun call call.before.host book call.after.host next
  here : next.At call.after.host

/-- Native calls one after the other: each starts from the very IP layer and the very book the one
before it left. The list names every call, with its operation, so a run says by one equation which
calls these are. -/
inductive IpOwedCalls : List (IpCallAt R MB) → StackEffect.StackIp R MB → IpOwedBook →
    StackEffect.StackIp R MB → IpOwedBook → Prop
  | none (ip : StackEffect.StackIp R MB) (book : IpOwedBook) : IpOwedCalls [] ip book ip book
  | call {call : IpCallAt R MB} {calls : List (IpCallAt R MB)} {after : StackEffect.StackIp R MB}
      {book next last : IpOwedBook} (first : IpOwedCall call book next)
      (rest : IpOwedCalls calls call.after next after last) : IpOwedCalls (call :: calls) call.before book after last

/-- A native call keeps the book: from any IP layer with its book, the book goes on. -/
def IpCallKeeps (op : IpOp) (now : U64) (ip after : StackEffect.StackIp R MB) : Prop :=
  IpOwedKept ⟨op, now, ip, after⟩ ip.host after.host

theorem IpCallKeeps.call {op : IpOp} {now : U64} {ip after : StackEffect.StackIp R MB}
    (keeps : IpCallKeeps op now ip after) (called : IpNativeCall op now ip after) {book : IpOwedBook}
    (here : book.At ip.host) : ∃ next, IpOwedCall ⟨op, now, ip, after⟩ book next := by
  obtain ⟨next, run, there, _⟩ := keeps book here (.inr (.inl rfl))
  exact ⟨next, called, run, there⟩

theorem IpOwedCalls.trans {first second : List (IpCallAt R MB)} {ip middle after : StackEffect.StackIp R MB}
    {book next last : IpOwedBook} (one : IpOwedCalls first ip book middle next)
    (two : IpOwedCalls second middle next after last) : IpOwedCalls (first ++ second) ip book after last := by
  induction one with
  | none => exact two
  | call head _ ih => exact .call head (ih two)

end StackGlue.Poll
