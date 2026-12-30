import IpLayer.Top.Inside.OwedAway
import StackProofs.Top.Glue.InsideSettled

/-! # What stays owed when the host takes in what is for itself

The messages that leave the host stay owed in their order: all of them when none is for the host itself (`OwesStill`), else those
that leave it (`OwesLeaving`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory}

/-- `older` is what IP owes. -/
def OwesOf (older : List StackBoundary.Frame → Prop) (ip : StackDriven.IpState im) : Prop :=
  ∃ frames, IpLayerQueue.Owes (ipMem im) ip.host.icmp frames ∧ older frames

/-- The messages `frames` are owed by `s`, if nothing `s` owes is for the host itself. -/
def OwesStill (s : stackOn! lm im) (frames : List StackBoundary.Frame) : Prop :=
  InsideSettled s → Owes (ipMem im) s.ip.host.icmp frames

/-- `frames` are messages that `s` owes, in their order: at least those that have begun to leave and those that leave the host. -/
def OwesLeaving (s : stackOn! lm im) (frames : List StackBoundary.Frame) : Prop :=
  ∃ owed, Owes (ipMem im) s.ip.host.icmp owed ∧ ∃ stays : StackBoundary.Frame → Bool,
    frames = owed.takeWhile laterFragment ++ (owed.dropWhile laterFragment).filter stays ∧ ∀ f, Leaves s f → stays f = true

theorem OwesLeaving.of_leaves {c₀ : fictionet_layer_ip.Config} {st : IpLayerTop.IpEvolvedState} {t : Nat} {s : stackOn! lm im}
    (owes : Owes (ipMem im) s.ip.host.icmp st.q.owed) (away : ∀ f, Leaves s f → ¬ st.ToSelf c₀ t (frameKey f).destination) :
    OwesLeaving s (IpLayerTop.owedAway c₀ st t) :=
  ⟨_, owes, _, rfl, fun f leaves => IpLayerTop.goesAway_iff.mpr (away f leaves)⟩

theorem OwesLeaving.all {s : stackOn! lm im} {owed : List StackBoundary.Frame} (owes : Owes (ipMem im) s.ip.host.icmp owed) :
    OwesLeaving s owed :=
  ⟨_, owes, fun _ => true, by simp, fun _ _ => rfl⟩

/-- IP of `s` once it has the clock of the stack and the reassemblies whose time is over have ended, or as it was. -/
inductive Aged (s : stackOn! lm im) : StackDriven.IpState im → Prop
  | same : Aged s s.ip
  | ended {host ended} (clock : fictionet_layer_ip.Host.set_now (ipMem im) s.ip.host s.last_now = ok host)
      (ends : fictionet_layer_ip.Ip.expire (ipMem im) { s.ip with host } s.last_now = ok ended) : Aged s ended

/-- What `ip` owes is what `s` owed, but for messages to the host itself, and what the reassemblies that ended brought. -/
def SettleLeaves (s : stackOn! lm im) (ip : StackDriven.IpState im) : Prop :=
  ∃ aged, Aged s aged ∧ OwesOf (OwesLeaving { s with ip := aged }) ip

theorem SettleLeaves.of_same {s : stackOn! lm im} {aged : StackDriven.IpState im} (is : Aged s aged)
    {owed : List StackBoundary.Frame}
    (owes : Owes (ipMem im) aged.host.icmp owed) : SettleLeaves s aged :=
  ⟨aged, is, _, owes, .all (s := { s with ip := aged }) owes⟩

end StackGlue.Poll
