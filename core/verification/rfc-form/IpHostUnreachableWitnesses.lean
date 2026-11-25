import RfcFormIpHost

/-!
# Witnesses: a next hop the link could not resolve (`Whole.Step.linkUnreachable`)

RFC 4861 7.2.2: "If no Neighbor Advertisement is received after
MAX_MULTICAST_SOLICIT solicitations, address resolution has failed." The ICMP
messages the host owes to that next hop can never leave and are dropped; the
messages owed to other next hops stay owed, in order.
-/

namespace FictionetSpec.Ip.Host.Whole.UnreachableWitnesses

open FictionetSpec.Ip.Host

/-- The next hop whose resolution failed. -/
def gone : List UInt8 := [10, 0, 0, 2]

/-- Another next hop. -/
def other : List UInt8 := [10, 0, 0, 3]

/-- A reply owed to `gone`. -/
def toGone : StackBoundary.Frame := ⟨gone, [69, 0, 0, 20], 0⟩

/-- A reply owed to `other`. -/
def toOther : StackBoundary.Frame := ⟨other, [69, 0, 0, 21], 0⟩

/-- Both owed, the one to `gone` first. -/
def owedBoth : State :=
  { paths := ⟨[], [], [], []⟩, owed := [toGone, toOther], errors6 := [], sent4 := [], sent6 := [],
    sent6Frag := [], reasm := [], slots := 1, ring := 2 }

/-- Positive witness (RFC 4861 7.2.2): the message to `gone` is dropped, the one to `other` kept. -/
theorem unreachable_drops_its_own (cfg : HostConfig) (ch : Choices) :
    Step cfg ch owedBoth (.linkUnreachable gone) { owedBoth with owed := [toOther] } := by
  rfl

/-- Negative witness: the messages to another next hop are not dropped with it. -/
theorem unreachable_keeps_others (cfg : HostConfig) (ch : Choices) :
    ¬ Step cfg ch owedBoth (.linkUnreachable gone) { owedBoth with owed := [] } := by
  intro h
  have := congrArg State.owed h
  revert this
  decide

/-- Negative witness: the message to the unresolved next hop does not stay owed. -/
theorem unreachable_drops_all_to_it (cfg : HostConfig) (ch : Choices) :
    ¬ Step cfg ch owedBoth (.linkUnreachable gone) owedBoth := by
  intro h
  have := congrArg State.owed h
  revert this
  decide

end FictionetSpec.Ip.Host.Whole.UnreachableWitnesses
