import StackProofs.Acceptance.ResetsFirst
import TcpLayer.Top.Form.SynPasses

/-! # A SYN passes no reset of its pair that goes by the same next hop

`SynsApart o s r`: what a segment passed in TCP's queue between its own two addresses goes by another next hop
(`ByAnotherHop`). It holds of the empty record, and SynsApartStep.lean proves that every call keeps it. -/

open fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace StackAccept

/-- The two addresses of what TCP hands down. -/
def between : Down → Address × Address
  | .reply source destination .. | .conn source destination .. => (source, destination)

/-- What the segment of `e` passed in the queue between its own two addresses goes by another next hop. -/
def PassesApart (o : Offsets) (s : Settings) (r : Records) (done : List TcpSettleEv)
    (e : CallsEv fictionet_interface_datagrams.IcmpMessage) : Prop :=
  SynPasses (fun reply => ∀ d ∈ e.down, between d = (reply.way.1, reply.way.2.1) →
    ByAnotherHop s r (done.flatMap (tcpRules o s).down).length (serviceOf reply)) (project done) e

def SynsApart (o : Offsets) (s : Settings) (r : Records) : Prop :=
  ∀ done e later, r.tcpLog = done ++ .base e :: later → PassesApart o s r done e

theorem SynsApart.start (o : Offsets) (s : Settings) : SynsApart o s {} :=
  fun _ _ _ split => (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) split.symm).elim

variable {s : Settings} {r more : Records}

/-- What is added to the record changes nothing before it. -/
theorem ByAnotherHop.grows {sent service : Nat} (apart : ByAnotherHop s r sent service) :
    ByAnotherHop s (r.and more) sent service := by
  obtain ⟨before, e, after, frame, cut, rest⟩ := apart
  exact ⟨before, e, after ++ more.ipLog, frame, (congrArg (· ++ _) cut).trans (by simp), rest⟩

end StackAccept
