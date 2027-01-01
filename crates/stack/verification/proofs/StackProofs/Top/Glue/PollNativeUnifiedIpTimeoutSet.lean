import IpLayer.Top.Settings.Timeout
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting

/-! # `set_reassembly_timeout` on the relation the final trace reads

It is the one event `.setting (.timeout ms answer)` of the routed rule, `ms` being the duration in
whole milliseconds, a part of one as a whole one. IP hears it as a call from above and hands
`refused` up when it does not take the timeout. A taken timeout is stored for the next reassembly; each that is open keeps its
own deadline, and nothing goes out. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop IpLayerReassemble

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- What crosses IP's upper boundary for the call: the call, then IP's refusal when it does not
take the timeout. -/
def timeoutCalls (ms : U64) (answer : Bool) : List IpEv :=
  .above (.call (.reassemblyTimeout ms)) :: if answer then [] else [.up (.answer .refused)]

theorem ipNativeUnifiedRel_timeout {c₀ e4₀ g4 g6 six₀ ctor l h} {before out : stackOn! lm im}
    {timeout : core.time.Duration} {answer : Bool}
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.set_reassembly_timeout lm.mem im.mem before timeout = ok (answer, out)) :
    IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor out.ip
      (l ++ [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))])
      (h ++ timeoutCalls (StackEffect.millis timeout) answer) := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨ip, answered, st', ran, step, after⟩ := here.set_reassembly_timeout (StackEffect.millis timeout)
  obtain ⟨_, micros, up⟩ := StackEffect.millis_run timeout
  simp only [Stack.set_reassembly_timeout, micros, up, bind_ok] at run
  obtain ⟨_, again, same⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (ran.symm.trans again)
  cases Library.ok_inj same
  have logged : IpNativeRoutedStep c₀ st (.evolved (.setting (.timeout (StackEffect.millis timeout) answer))) st' :=
    ⟨step, IpEvolvedEv.noEnd4 rfl⟩
  have rules := IpSettingStep.timeout_iff.mp step
  have kept : st'.q.aged = st.q.aged ∧ st'.q.loopback = st.q.loopback := by rw [rules.2]; split <;> exact ⟨rfl, rfl⟩
  exact ⟨_, _, _, _, _, _, atSt.goes_quietly here counted after (.one logged ⟨le_rfl, rfl, rfl⟩)
    (by cases answer <;> exact ⟨rfl, rfl, by first | exact .nil | exact .cons trivial .nil, .nil⟩)
    (kept.1.trans (atSt.untimed (latest_singleton_none _ _ rfl))) (atSt.control.step logged)
    (atSt.passed.append (by simp [timeoutCalls])) (loopback := kept.2)⟩

#print axioms ipNativeUnifiedRel_timeout

end StackGlue.Poll
