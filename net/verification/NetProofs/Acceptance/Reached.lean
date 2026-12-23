import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollNetTraceStart

/-! # A network a program has -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- A program has this network: the constructors made one, and public calls led here. That `Builder::build` makes
such a start is not said here. -/
def Reached {p : PublicProfile} (n : NetOf p) : Prop :=
  ∃ (dev : p.D) (initial : p.State), Nonempty (PublicNetStart p initial) ∧
    Nonempty (PublicTrace p initial (stateOf n dev))

/-- The call may count up the stamp the stack puts on its addresses: a call that sets the addresses or `any_ip`, and each
poll, in which the link may tell IP of an IPv6 address or a router. No other call does, and none more than three times. -/
def stampCall {p : PublicProfile} {before after : p.State} : PublicCall p before after → Nat
  | .setIpAddrs .. | .setAnyIp .. | .poll .. | .pollIngressSingle .. | .pollEgress .. | .pollMaintenance .. => 1
  | _ => 0

/-- How many calls of the trace may have counted the stamp up. -/
def stampCalls {p : PublicProfile} : {before after : p.State} → PublicTrace p before after → Nat
  | _, _, .nil _ => 0
  | _, _, .cons call rest => stampCall call + stampCalls rest

/-- The program has it after fewer than `limit` calls that may count the stamp of its addresses up (`stampCall`). -/
def ReachedInStamps {p : PublicProfile} (n : NetOf p) (limit : Nat) : Prop :=
  ∃ (dev : p.D) (initial : p.State), Nonempty (PublicNetStart p initial) ∧
    ∃ calls : PublicTrace p initial (stateOf n dev), stampCalls calls < limit

theorem ReachedInStamps.reached {p : PublicProfile} {n : NetOf p} {limit : Nat} : ReachedInStamps n limit → Reached n
  | ⟨dev, initial, start, calls, _⟩ => ⟨dev, initial, start, ⟨calls⟩⟩

end NetAccept
