import StackProofs.Acceptance.OnMemory
import CallTime
import LayerJoin.ChainIngress
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import StackProofs.Top.Glue.PollEgressIpClockLeaves

/-! # The end of the reassemblies past their deadline, as a step of a layer relation

Poll ends them itself when the device refuses the link's frame. No unit crosses a layer: the
relation of IP goes on with silent events, and what the layers told each other stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- `Ip.expire` at a clock not before IP's own answers, and keeps `Rel` with events of IP alone. -/
def IpExpireStep {im : IpMemory} {E V : Type}
    (Rel : StackEffect.StackIp im → List E → List V → Prop) : Prop :=
  ∀ {s l h} (now : U64), Rel s l h → s.host.now.val ≤ callTime now →
    ∃ s' es, fictionet_layer_ip.Ip.expire (ipMem im) s now = ok s' ∧ Rel s' (l ++ es) h

theorem IpExpireStep.ended {im : IpMemory} {E V : Type}
    {Rel : StackEffect.StackIp im → List E → List V → Prop} (step : IpExpireStep Rel)
    {s ip : StackEffect.StackIp im} {h : List V} {now : U64}
    (clock : s.host.now.val ≤ callTime now)
    (ended : fictionet_layer_ip.Ip.expire (ipMem im) s now = ok ip)
    (live : ∃ l, Rel s l h) : ∃ l, Rel ip l h := by
  obtain ⟨l, rel⟩ := live
  obtain ⟨_, es, ran, after⟩ := step now rel clock
  cases Library.ok_inj (ran.symm.trans ended)
  exact ⟨_, after⟩

/-- A stack that is ready ends the overdue reassemblies at its own clock, and stays ready. -/
def StackReadyExpires {im : IpMemory} (stackReady : stackOn! lm im → Prop) : Prop :=
  ∀ {stack : stackOn! lm im} {ip : StackEffect.StackIp im}, stackReady stack →
    fictionet_layer_ip.Ip.expire (ipMem im) stack.ip stack.last_now = ok ip →
    stack.ip.host.now.val ≤ callTime stack.last_now ∧ stackReady { stack with ip }

#print axioms IpExpireStep.ended
end StackGlue.Poll
