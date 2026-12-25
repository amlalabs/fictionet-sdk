import StackProofs.Top.Glue.PollEntryIpSettingTimeout
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting

/-! # `set_reassembly_timeout` on the relation the final trace reads

It is the one event `.setting (.timeout ms answer)` of the routed rule, `ms` being the duration's
whole milliseconds. IP hears it as a call from above and hands `refused` up when it does not
take the timeout. A taken timeout is stored for the next reassembly; each that is open keeps its
own deadline, and nothing goes out. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop IpLayerReassemble

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What crosses IP's upper boundary for the call: the call, then IP's refusal when it does not
take the timeout. -/
def timeoutCalls (ms : U64) (answer : Bool) : List IpEv :=
  .above (.call (.reassemblyTimeout ms)) :: if answer then [] else [.up (.answer .refused)]

private theorem forall₂_append_of {α β : Type} {rel : α → β → Prop} {a a' : List α} {b b' : List β}
    (first : List.Forall₂ rel a b) (rest : List.Forall₂ rel a' b') :
    List.Forall₂ rel (a ++ a') (b ++ b') := by
  induction first with
  | nil => simpa using rest
  | cons head _ ih => exact .cons head ih

/-- The setting event takes the call from above and, when refused, hands the refusal up. The
log is still allowed and its clock stays. -/
theorem IpNativeUnifiedAt.kept_timeout
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st} {st' : IpEvolvedState} {ms : U64} {answer : Bool}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (step : IpSettingStep c₀ st (.timeout ms answer) st') :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [.evolved (.setting (.timeout ms answer))]) st' ∧
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [.evolved (.setting (.timeout ms answer))]) (h ++ timeoutCalls ms answer) ∧
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ [.evolved (.setting (.timeout ms answer))]) =
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l ∧
    Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ [.evolved (.setting (.timeout ms answer))]) st' := by
  have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [.evolved (.setting (.timeout ms answer))]) st' := .snoc atSt.runs ⟨step, IpEvolvedEv.noEnd4 rfl⟩
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.evolved (.setting (.timeout ms answer))]) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      runs
  refine ⟨runs, ⟨⟨_, init⟩, ?_, ?_, ?_, ?_⟩, ?_, atSt.control.step ⟨step, IpEvolvedEv.noEnd4 rfl⟩⟩
  · rw [List.flatMap_append, tookBelow_append, atSt.kept.below]
    exact congrArg (tookBelow RfcFormIpReading.ipReading [] h ++ ·) (by cases answer <;> rfl)
  · rw [List.flatMap_append, tookAbove_append, atSt.kept.above]
    exact congrArg (tookAbove RfcFormIpReading.ipReading [] h ++ ·) (by cases answer <;> rfl)
  · rw [ups_append, Machines.Rfc.madeUp, List.flatMap_append]
    refine forall₂_append_of atSt.kept.up ?_
    cases answer
    · exact .cons trivial .nil
    · exact .nil
  · rw [downs_append, Machines.Rfc.madeDown, List.flatMap_append]
    refine forall₂_append_of atSt.kept.down ?_
    cases answer <;> exact .nil
  · rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]

/-- `set_reassembly_timeout` on the relation, for any duration. A timeout IP takes is stored in
the configuration, the model's setting and the RFC state; a refused one leaves all three. -/
theorem IpNativeUnifiedAt.timeout_step
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l h st} {before out : Stack R MB}
    {timeout : time.Duration} {answer : Bool}
    (run : Stack.set_reassembly_timeout before timeout = ok (answer, out))
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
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
      (IpSettingStep.timeout_iff.mpr ⟨taken.symm, rfl⟩)
    exact {
      cfgBase := by
        show { c with reassembly_timeout_ms := ms } = _
        rw [atSt.cfgBase]
      addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq, places := atSt.places.kept (by keeps_places)
      runs := runs, inv := IpNativeRoutedInv.toUnified (atSt.inv.toRoutedInv.with_timeout taken)
      noStale4 := atSt.noStale4, clean6 := atSt.clean6, lt1280NoV6 := atSt.lt1280NoV6
      v6_entries := atSt.v6_entries
      kept := history, control := control, left := atSt.left.append (by simp [timeoutCalls])
      noRedirect := atSt.noRedirect_after
      hops := atSt.hops_step ⟨IpSettingStep.timeout_iff.mpr ⟨taken.symm, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
      errors := atSt.errors_after
      now_eq := by rw [latest]; exact atSt.now_eq
      aged := atSt.aged }
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    obtain ⟨runs, history, latest, control⟩ := atSt.kept_timeout (st' := st)
      (IpSettingStep.timeout_iff.mpr ⟨refused.symm, rfl⟩)
    exact { atSt with
      runs := runs
      kept := history, control := control, left := atSt.left.append (by simp [timeoutCalls])
      noRedirect := atSt.noRedirect_after
      hops := atSt.hops_step ⟨IpSettingStep.timeout_iff.mpr ⟨refused.symm, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
      errors := atSt.errors_after
      now_eq := by rw [latest]; exact atSt.now_eq }

theorem ipNativeUnifiedRel_timeout {c₀ e4₀ g4 g6 six₀ ctor l h} {before out : Stack R MB}
    {timeout : time.Duration} {answer : Bool}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.set_reassembly_timeout before timeout = ok (answer, out)) :
    IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor out.ip
      (l ++ [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))])
      (h ++ timeoutCalls (StackEffect.millis timeout) answer) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨_, _, _, _, _, _, atSt.timeout_step run⟩

#print axioms IpNativeUnifiedAt.kept_timeout
#print axioms IpNativeUnifiedAt.timeout_step
#print axioms ipNativeUnifiedRel_timeout

end StackGlue.Poll
