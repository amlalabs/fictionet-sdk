import IpLayer.Top.Settings.AnyIp
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollEntryIpSettingNative

/-! `Stack::set_any_ip` on the unified native IP relation: the one event `.anyIp`. The
configuration of the host changes to the new value. -/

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

/-- **`Stack::set_any_ip`** is one event of IP at the stack's time, and the history stays. -/
theorem ipNativeUnifiedRel_any_ip {c₀ e4₀ g4 g6 six₀ ctor l h} {before out : stackOn! lm im} {on : Bool}
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.set_any_ip lm.mem im.mem before on = ok out) :
    ∃ reading : IpAnyIpReading, reading.clock = core.cmp.impls.OrdU64.max before.last_now before.ip.host.now ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ [.evolved (.setting (.anyIp on reading))]) h := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨ip, reading, st', ran, now, inForce, step, after⟩ := here.set_any_ip before.last_now on
  rw [StackEffect.set_any_ip_eq] at run
  obtain ⟨_, again, copy⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (ran.symm.trans again)
  have same : out.ip = ip := (copied_preserves_layers copy).2.1
  rw [← same] at after
  have logged : IpNativeRoutedStep c₀ st (.evolved (.setting (.anyIp on reading))) st' := ⟨step, IpEvolvedEv.noEnd4 rfl⟩
  have rules : st' = reading.state c₀ st on := step.2
  subst rules
  have last : ∀ ev ∈ l, ∀ time, ipMovesTo c₀ ev = some time → time ≤ reading.clock.val := fun ev member time moves => by
    rw [IpAnyIpReading.clock, core.cmp.impls.OrdU64.max_val, step.1.clock, atSt.aged, atSt.now_eq]
    exact (le_latest_of_mem (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) time l ⟨ev, member, moves⟩).trans (le_max_right ..)
  have gone := atSt.goes_on (xs := []) here after (.one logged ⟨le_rfl, rfl, rfl⟩) ⟨rfl, rfl, .nil, .nil⟩
    (atSt.untimed (latest_singleton_none _ _ rfl)) (by rw [counted, errorTimes4_append]; exact (List.append_nil _).symm)
    (here.redirect ▸ atSt.redirects_after)
    (fun plain =>
      have old := (List.forall_mem_append.mp plain).1
      (atSt.hops old).again (view := reading.view c₀ st on) rfl last rfl rfl rfl
        (inForce.trans (here.redirect.symm.trans (atSt.redirects.none_ old))) rfl)
    (atSt.control.set logged atSt.inv.owed.clean_parts rfl)
    (atSt.passed.append (by simp))
  rw [List.append_nil] at gone
  exact ⟨reading, by rw [IpAnyIpReading.clock, now, UScalar.eq_of_val_eq (step.1.clock.trans atSt.aged)], _, _, _, _, _, _, gone⟩

/-- It changes the setting and the messages owed, and IP waits for nothing. -/
theorem IpNativeUnifiedRel.any_ip_kept {c₀ e4₀ g4 g6 six₀ ctor l h} {before out : stackOn! lm im} {on : Bool}
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.set_any_ip lm.mem im.mem before on = ok out) : AnyIpKept before out on := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact stack_set_any_ip_kept atSt.inv.nativeBounds.toLiveBounds atSt.inv.owed run

#print axioms ipNativeUnifiedRel_any_ip

end StackGlue.Poll
