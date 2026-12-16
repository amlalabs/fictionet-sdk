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

/-- `IpNativeCall now ip after`: one native call, given the clock `now`, took the IP layer from
`ip` to `after`. The calls of the stack's own setters have no clock of their own; they act at the
stack's last one. -/
inductive IpNativeCall : U64 → StackEffect.StackIp R MB → StackEffect.StackIp R MB → Prop
  | arrive {now ip after} {below : _} {answer : _}
      (run : (ipTakes R MB).arrive ip now below = ok (answer, after)) : IpNativeCall now ip after
  | refused {now ip after} {why : _} (run : (ipTakes R MB).refused ip now why = ok after) : IpNativeCall now ip after
  | pull {now ip after} {answer : _} (run : (ipTakes R MB).pull ip now = ok (answer, after)) :
      IpNativeCall now ip after
  | release {now ip after} {why : _} (run : (ipTakes R MB).HoldsInst.release ip now why = ok after) :
      IpNativeCall now ip after
  | header {now ip after} {request : _} {answer : _}
      (run : (ipTakes R MB).LayerInst.header ip request = ok (answer, after)) : IpNativeCall now ip after
  | wrap {now ip after} {request : _} {out written : Slice U8}
      (run : (ipTakes R MB).LayerInst.wrap ip now request out = ok (after, written)) : IpNativeCall now ip after
  | want {now ip after} {request : _} (run : (ipTakes R MB).LayerInst.want ip now request = ok after) :
      IpNativeCall now ip after
  | prepare {now ip after} {offered : _} (run : (ipTakes R MB).LayerInst.prepare ip now = ok (offered, after)) :
      IpNativeCall now ip after
  | emit {now ip after} {offered : _} {out written : Slice U8}
      (front : icmp.Icmp.front (StackEffect.Tx.ipMem R MB) ip.host.icmp = ok (some offered))
      (size : out.length = offered.len.val)
      (run : (ipTakes R MB).LayerInst.emit ip now out = ok (after, written)) : IpNativeCall now ip after
  | unsent {now ip after} {why : _} (run : (ipTakes R MB).LayerInst.unsent ip now why = ok after) :
      IpNativeCall now ip after
  | deferred {now ip after} (run : (ipTakes R MB).LayerInst.deferred ip now = ok after) : IpNativeCall now ip after
  | deferredFor {now ip after} {retry : _}
      (run : (ipTakes R MB).LayerInst.deferred_for ip now retry = ok after) : IpNativeCall now ip after
  | takeFailed6 {now ip after} {answer : _}
      (run : (ipTakes R MB).LayerInst.take_failed_v6 ip = ok (answer, after)) : IpNativeCall now ip after
  | lowerProgress {now ip after} (run : (ipTakes R MB).LayerInst.lower_progress ip = ok after) :
      IpNativeCall now ip after
  | unblocked {now ip after} (run : (ipTakes R MB).LayerInst.unblocked ip = ok after) : IpNativeCall now ip after
  | pathTooBig {now ip after} {lesson : _}
      (run : Ip.path_too_big (StackEffect.Tx.ipMem R MB) ip now lesson = ok after) : IpNativeCall now ip after
  /-- The stack's own call, when a drain finds nothing to do. -/
  | pathMtuClock {now : U64} {ip : StackEffect.StackIp R MB} {host : StackDifftest.StackHost R MB}
      (run : Host.path_mtu_clock (StackEffect.Tx.ipMem R MB) ip.host now = ok host) :
      IpNativeCall now ip { ip with host := host }
  | acquiring {now ip after} {enabled : Bool}
      (run : Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip enabled = ok after) : IpNativeCall now ip after
  | configure {before after : Stack R MB} {addresses4 : _} {count4 : Usize} {addresses6 : _} {count6 : Usize}
      {routing : Routing} {accepted : Bool}
      (run : Stack.configure before addresses4 count4 addresses6 count6 routing = ok (accepted, after)) :
      IpNativeCall before.last_now before.ip after.ip
  | setAnyIp {before after : Stack R MB} {on : Bool} (run : Stack.set_any_ip before on = ok after) :
      IpNativeCall before.last_now before.ip after.ip
  | setLoopback {before after : Stack R MB} {on : Bool} (run : Stack.set_loopback before on = ok after) :
      IpNativeCall before.last_now before.ip after.ip
  | setReassembly {before after : Stack R MB} {time : U64}
      (run : Stack.set_reassembly_timeout_ms before time = ok after) : IpNativeCall before.last_now before.ip after.ip
  | join4 {before after : Stack R MB} {group : U32} {joined : Bool}
      (run : Stack.join_group4 before group = ok (joined, after)) : IpNativeCall before.last_now before.ip after.ip
  | leave4 {before after : Stack R MB} {group : U32} {left : Bool}
      (run : Stack.leave_group4 before group = ok (left, after)) : IpNativeCall before.last_now before.ip after.ip
  | join6 {before after : Stack R MB} {group : U128} {joined : Bool}
      (run : Stack.join_group6 before group = ok (joined, after)) : IpNativeCall before.last_now before.ip after.ip
  | leave6 {before after : Stack R MB} {group : U128} {left : Bool}
      (run : Stack.leave_group6 before group = ok (left, after)) : IpNativeCall before.last_now before.ip after.ip

/-- One native call and what it does to the book, which is the book of the IP layer after it. -/
structure IpOwedCall (now : U64) (ip : StackEffect.StackIp R MB) (book : IpOwedBook)
    (after : StackEffect.StackIp R MB) (next : IpOwedBook) : Prop where
  call : IpNativeCall now ip after
  run : IpOwedRun (IpCallClock now ip.host.now) ip.host book after.host next
  here : next.At after.host

/-- One native call of a run: the clock it was given, and the IP layer before and after it. -/
structure IpCallAt (R MB : Usize) where
  now : U64
  before : StackEffect.StackIp R MB
  after : StackEffect.StackIp R MB

/-- Native calls one after the other: each starts from the very IP layer and the very book the one
before it left. The list names every call, so a run says by one equation which calls these are. -/
inductive IpOwedCalls : List (IpCallAt R MB) → StackEffect.StackIp R MB → IpOwedBook → StackEffect.StackIp R MB →
    IpOwedBook → Prop
  | none (ip : StackEffect.StackIp R MB) (book : IpOwedBook) : IpOwedCalls [] ip book ip book
  | call {now : U64} {calls : List (IpCallAt R MB)} {ip middle after : StackEffect.StackIp R MB} {book next last : IpOwedBook}
      (first : IpOwedCall now ip book middle next) (rest : IpOwedCalls calls middle next after last) :
      IpOwedCalls (⟨now, ip, middle⟩ :: calls) ip book after last

/-- A native call keeps the book: from any IP layer with its book, the book goes on. -/
def IpCallKeeps (now : U64) (ip after : StackEffect.StackIp R MB) : Prop :=
  IpOwedKept (IpCallClock now ip.host.now) ip.host after.host

theorem IpCallKeeps.call {now : U64} {ip after : StackEffect.StackIp R MB} (keeps : IpCallKeeps now ip after)
    (called : IpNativeCall now ip after) {book : IpOwedBook} (here : book.At ip.host) :
    ∃ next, IpOwedCall now ip book after next := by
  obtain ⟨next, run, there, _⟩ := keeps book here (.inr (.inl rfl))
  exact ⟨next, called, run, there⟩

theorem IpOwedCalls.trans {first second : List (IpCallAt R MB)} {ip middle after : StackEffect.StackIp R MB}
    {book next last : IpOwedBook} (one : IpOwedCalls first ip book middle next)
    (two : IpOwedCalls second middle next after last) : IpOwedCalls (first ++ second) ip book after last := by
  induction one with
  | none => exact two
  | call head _ ih => exact .call head (ih two)

end StackGlue.Poll
