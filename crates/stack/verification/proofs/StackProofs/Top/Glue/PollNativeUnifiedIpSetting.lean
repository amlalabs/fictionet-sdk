import IpLayer.Top.Settings.Groups
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollGroupCall

/-! The calls that change a setting, on the unified native IP relation: each is its one
event, with the history as it was. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The addresses the relation names are the live ones. -/
theorem IpNativeEvolvedInv.live {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : liveAddrs4 s = e4 ∧ liveAddresses6 s = e6 := by
  obtain ⟨s4, read4, _, taken4⟩ := inv.addr4
  obtain ⟨s6, read6, _, taken6⟩ := inv.addr6
  have : s4 = s.host.v4.to_slice := Result.ok_injective read4.symm
  subst this
  have : s6 = s.host.v6.to_slice := Result.ok_injective read6.symm
  subst this
  exact ⟨by rw [← taken4]; simp only [Array.val_to_slice, liveAddrs4],
    by
      cases e6
      dsimp only at taken6
      simp only [liveAddresses6, Addresses6.mk.injEq]
      exact ⟨by rw [← taken6]; simp only [Array.val_to_slice, liveAddrs6],
        inv.six.networks.symm, inv.six.duplicates.symm⟩⟩

/-- **A group call of the stack** is one event of IP, the call with its answer, and the history stays. -/
theorem ipNativeUnifiedRel_group {c₀ e4₀ g4 g6 six₀ ctor l h} {before out : stackOn! lm im}
    {call : MulticastCall} {answer : Bool}
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : call.run before = ok (answer, out)) :
    ∃ change : IpGroupCall, change.call = call ∧ change.answer = answer ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ [.evolved (.setting (.group change))]) h := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨host, change, st', ran, asked, step, after⟩ := here.group call
  rw [run_host] at run
  obtain ⟨_, again, same⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (ran.symm.trans again)
  cases Library.ok_inj same
  have logged : IpNativeRoutedStep c₀ st (.evolved (.setting (.group change))) st' := ⟨step, IpEvolvedEv.noEnd4 rfl⟩
  have rules : st' = change.state st := step.2
  subst rules
  have gone := atSt.goes_quietly (xs := []) here counted after (.one logged ⟨le_rfl, rfl, rfl⟩) ⟨rfl, rfl, .nil, .nil⟩
    (atSt.untimed (latest_singleton_none _ _ rfl)) (atSt.control.step logged) (atSt.passed.append (by simp))
  rw [List.append_nil] at gone
  exact ⟨change, asked, rfl, _, _, _, _, _, _, gone⟩

#print axioms ipNativeUnifiedRel_group

end StackGlue.Poll
