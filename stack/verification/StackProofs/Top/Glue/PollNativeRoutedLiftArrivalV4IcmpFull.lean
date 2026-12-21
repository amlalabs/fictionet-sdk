import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Icmp
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival

/-! The refusal of an ICMPv4 error that the host handed up. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Refusing a native upper ICMP error records its exact untimed callback
without modifying the reached routed IP state. -/
theorem ipNativeRoutedAt_refused_icmp_error
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (pr : U8) (err : fictionet_interface_datagrams.Errored (Slice U8))
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let why := fictionet_core.layer.PairRefusal.Neither (fictionet_interface_datagrams.Up.Upward (.Error pr err))
    ∃ s' es, (ipTakes R MB).refused s now why = ok s' ∧
      IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  dsimp only
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let ev := IpNativeRoutedEv.evolved (.normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf err)))
  have run : (ipTakes R MB).refused s now (.Neither (.Upward (.Error pr err))) = ok s := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
    simp [refusal_of]
  have step : IpNativeRoutedStep c₀ st ev st :=
    ⟨⟨id, _, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 rfl, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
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
  exact ⟨s, [ev], run, ⟨c, e4, e6, r4, r6, st, { atSt with
    runs := runs
    kept := kept
    now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩,
    atTime, ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) init
      atSt.inv.heldNone (fun f hf => by rw [← mtu]; exact atSt.inv.owedWire f hf) atTime⟩

end StackGlue.Poll
