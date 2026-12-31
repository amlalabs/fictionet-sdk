import StackProofs.Top.Glue.PollEntryIpSettingTimeout
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting

/-! # `set_reassembly_timeout` on the relation the final trace reads

It is the one event `.setting (.timeout ms answer)` of the routed rule, `ms` being the duration's
whole milliseconds. IP hears it as a call from above and hands `refused` up when it does not
take the timeout. A taken timeout is stored for the next reassembly; each that is open keeps its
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

/-- The setting event takes the call from above and, when refused, hands the refusal up. The
log is still allowed and its clock stays. -/
theorem IpNativeUnifiedAt.kept_timeout
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st} {st' : IpEvolvedState} {ms : U64} {answer : Bool}
    {i : Whole.Ids4}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (step : IpSettingStep c₀ st (.timeout ms answer) st') (idle : (IpLayerId4.hostIds s.host).Idle i) :
    RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i (l ++ [.evolved (.setting (.timeout ms answer))]) st' ∧
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [.evolved (.setting (.timeout ms answer))]) (h ++ timeoutCalls ms answer) ∧
    (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ [.evolved (.setting (.timeout ms answer))]) =
      (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest l ∧
    Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ [.evolved (.setting (.timeout ms answer))]) st' := by
  have logged : IpNativeRoutedStep c₀ st (.evolved (.setting (.timeout ms answer))) st' := ⟨step, IpEvolvedEv.noEnd4 rfl⟩
  have runs := atSt.runs.snoc logged idle
  refine ⟨runs, kept_native_routed_append runs atSt.kept ?_ ?_ ?_ ?_, ?_, atSt.control.step logged⟩
  · cases answer <;> rfl
  · cases answer <;> rfl
  · cases answer
    · exact .cons trivial .nil
    · exact .nil
  · cases answer <;> exact .nil
  · rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]

/-- `set_reassembly_timeout` on the relation, for any duration. A timeout IP takes is stored in
the configuration, the model's setting and the RFC state; a refused one leaves all three. -/
theorem IpNativeUnifiedAt.timeout_step
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l h st} {before out : stackOn! lm im}
    {timeout : time.Duration} {answer : Bool}
    (run : Stack.set_reassembly_timeout lm.mem im.mem before timeout = ok (answer, out))
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let ms := StackEffect.millis timeout
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor
      (if answer then { c with reassembly_timeout_ms := ms } else c) e4 e6 r4 r6 out.ip
      (l ++ [.evolved (.setting (.timeout ms answer))]) (h ++ timeoutCalls ms answer)
      (if answer then { st with timeout4 := ms, q := { st.q with timeout4 := ms.val } } else st) := by
  intro ms
  rcases StackEffect.set_reassembly_timeout_cases run with ⟨rfl, taken, rfl⟩ | ⟨rfl, refused, rfl⟩
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨runs, history, latest, control⟩ := atSt.kept_timeout
      (st' := { st with timeout4 := ms, q := { st.q with timeout4 := ms.val } })
      (IpSettingStep.timeout_iff.mpr ⟨taken.symm, rfl⟩) (IpLayerId4.hostIds_idle rfl le_rfl)
    exact {
      cfgBase := by
        show { c with reassembly_timeout_ms := ms } = _
        rw [atSt.cfgBase]
      addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq, tables := .trans (by keeps_tables) atSt.tables
      places := atSt.places.kept (by keeps_places)
      runs := runs, inv := (atSt.inv.with_timeout taken)
      noStale4 := atSt.noStale4, clean6 := atSt.clean6
      v6_entries := atSt.v6_entries
      kept := history, control := control, passed := atSt.passed.append (by simp [timeoutCalls])
      redirects := atSt.redirects_after
      hops := atSt.hops_step ⟨IpSettingStep.timeout_iff.mpr ⟨taken.symm, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
      reports := atSt.reports.kept rfl
      errors := atSt.errors_after
      now_eq := by rw [latest]; exact atSt.now_eq
      aged := atSt.aged }
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    obtain ⟨runs, history, latest, control⟩ := atSt.kept_timeout (st' := st)
      (IpSettingStep.timeout_iff.mpr ⟨refused.symm, rfl⟩) (IpLayerId4.hostIds_idle rfl le_rfl)
    exact { atSt with
      runs := runs
      kept := history, control := control, passed := atSt.passed.append (by simp [timeoutCalls])
      redirects := atSt.redirects_after
      hops := atSt.hops_step ⟨IpSettingStep.timeout_iff.mpr ⟨refused.symm, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
      errors := atSt.errors_after
      now_eq := by rw [latest]; exact atSt.now_eq }

theorem ipNativeUnifiedRel_timeout {c₀ e4₀ g4 g6 six₀ ctor l h} {before out : stackOn! lm im}
    {timeout : time.Duration} {answer : Bool}
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.set_reassembly_timeout lm.mem im.mem before timeout = ok (answer, out)) :
    IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor out.ip
      (l ++ [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))])
      (h ++ timeoutCalls (StackEffect.millis timeout) answer) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨_, _, _, _, _, _, atSt.timeout_step run⟩

#print axioms IpNativeUnifiedAt.kept_timeout
#print axioms IpNativeUnifiedAt.timeout_step
#print axioms ipNativeUnifiedRel_timeout

end StackGlue.Poll
