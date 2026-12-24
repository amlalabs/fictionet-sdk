import StackProofs.Top.Glue.PollNativeUnifiedIpPrepareStages
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory

/-! Native arrival control prerequisites and upper error callback. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerTop IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The reached native prepare call can service an arrival's pending owed
frame, after the native release call when the link is holding it back. -/
theorem IpNativeUnifiedAt.waiting_of_leftOwed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clock : s.host.now.val ≤ callTime now)
    (left : LeftOwed (ipMem R MB) s.host (callNow now)) :
    OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now := by
  have openOwes {state : StackDriven.IpState R MB}
      (related : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 state l h st)
      (hostEq : state.host = s.host)
      (deadline : state.deferred_at = core.num.U64.MAX) (retry : state.retry = none) :
      OwesPrepare (ipTakes R MB) state now := by
    obtain ⟨out, s3, st1, st2, trace, stages⟩ := ipNativeUnifiedAt_prepare_stages now related (by rw [hostEq]; exact clock)
    have owedAtStart := stages.owed_of_left (by rw [hostEq]; exact left)
    obtain ⟨extra, append, _⟩ := stages.owed_extra
    have owedAtEnd : st2.q.owed ≠ [] := by
      intro empty
      rw [append] at empty
      exact owedAtStart (List.append_eq_nil_iff.mp empty).1
    have hasOut := stages.some_of_owed deadline retry owedAtEnd
    cases out with
    | none => cases hasOut
    | some hdr => exact ⟨hdr, s3, stages.prep_ok⟩
  by_cases openLink : s.deferred_at = core.num.U64.MAX ∧ s.retry = none
  · exact Or.inl (openOwes atSt rfl openLink.1 openLink.2)
  · let cleared := { s with deferred_at := core.num.U64.MAX, retry := none }
    have inv : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 cleared st.q :=
      atSt.inv.with_retry _ _
    have related : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 cleared l h st :=
      { atSt with inv := inv }
    exact Or.inr ⟨cleared, IpEffect.ip_unblocked_effect (ipMem R MB) s,
      openOwes related rfl rfl rfl⟩

/-- Quiet-tail refusal of a native upper ICMP error. -/
theorem IpNativeUnifiedAt.refused_icmp_error_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {l₀ : List IpNativeRoutedEv}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (pr : U8) (err : fictionet_interface_datagrams.Errored (Slice U8))
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let why := fictionet_core.layer.PairRefusal.Neither (fictionet_interface_datagrams.Up.Upward (.Error pr err))
    ∃ s' es, (ipTakes R MB).refused s now why = ok s' ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  dsimp only
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let ev := IpNativeRoutedEv.evolved (.normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf err)))
  have run : (ipTakes R MB).refused s now (.Neither (.Upward (.Error pr err))) = ok s := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
    simp [refusal_of]
  have step : IpNativeRoutedStep c₀ st ev st :=
    ⟨(IpEvolvedStep.normal id _ (by simp [Whole.Ev.Reconfig]) rfl), IpEvolvedEv.noEnd4 rfl⟩
  have runs := atSt.runs.snoc step
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have kept : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ [.above (.refusal (.Neither (.Upward (.Error pr err))))]) :=
    kept_native_routed_append init atSt.kept
      (by simp [ev, ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, ipNativeRoutedAbove, ipEvolvedAbove, tookAbove, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, ipNativeRoutedUp, ipEvolvedUp, ups, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, ipNativeRoutedDown, ipEvolvedDown, downs, Whole.whole, Machines.Rfc.ofSteps])
  have atTime : r.At (r.clock l now) [ev] := by
    intro e member time when
    rw [List.mem_singleton] at member
    subst e
    cases when
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨s, [ev], run,
    ⟨⟨c, e4, e6, r4, r6, st, { atSt with
      runs := runs
      kept := kept
      control := atSt.control.step step
      left := atSt.left.append (by simp)
      errors := atSt.errors_after
      now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩,
     htail.append fun e he => by simp at he; subst he; exact ipEvQuiet_of_normal _⟩,
    atTime, ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowRouted.sound k r0 hm) init
      atSt.inv.shadowRouted.heldNone (fun f hf => by rw [← mtu]; exact atSt.inv.shadowRouted.owedWire f hf) atTime⟩

/-- Refusing a native upper ICMP error records its exact untimed callback
without modifying the reached unified routed IP state. -/
theorem IpNativeUnifiedAt.refused_icmp_error
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (pr : U8) (err : fictionet_interface_datagrams.Errored (Slice U8))
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let why := fictionet_core.layer.PairRefusal.Neither (fictionet_interface_datagrams.Up.Upward (.Error pr err))
    ∃ s' es, (ipTakes R MB).refused s now why = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) :=
  let ⟨s', es, h1, h2, h3, h4⟩ := atSt.refused_icmp_error_quiet (l₀ := l) now pr err (.refl)
  ⟨s', es, h1, h2.1, h3, h4⟩

end StackGlue.Poll
