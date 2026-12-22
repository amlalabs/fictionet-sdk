import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat

/-! Replay a native refusal of the prepared ICMP head at its unchanged clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open fictionet_interface_datagrams (SendRefusal)
open fictionet_interface_packets (Frame)
open IpLayerQueue IpLayerSend IpLayerTop
open FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem forall₂_snoc {α β : Type} {reads : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (before : List.Forall₂ reads xs ys) (last : reads x y) :
    List.Forall₂ reads (xs ++ [x]) (ys ++ [y]) := by
  induction before with
  | nil => exact .cons last .nil
  | cons head _ tail => exact .cons head tail

/-- Discard the exact offered ICMP message, recording its request and refusal. -/
theorem ipNativeEvolvedRel_prepared_unsent
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd)) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.unsent s now why = ok s' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, state, related⟩ := rel
  obtain ⟨candidate, read, empty, nonempty⟩ :=
    front_spec (ipMem R MB) s.host.icmp state.q.owed related.inv.owed
  have candidateEq := Library.ok_inj (read.symm.trans front)
  cases queue : state.q.owed with
  | nil => rw [empty queue] at candidateEq; cases candidateEq
  | cons frame rest =>
    obtain ⟨actual, actualEq, size, _, hop, bytes, tos, _⟩ := nonempty frame rest queue
    cases Option.some.inj (actualEq.symm.trans candidateEq)
    obtain ⟨icmp', pop⟩ := pop_spec (ipMem R MB) s.host.icmp frame rest (queue ▸ related.inv.owed)
    let s' : StackDriven.IpState R MB := { s with host := { s.host with icmp := icmp' } }
    let next : IpEvolvedState := { state with q := { state.q with owed := rest } }
    let ev : IpEvolvedEv := .configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why)
    have ran : (ipTakes R MB).LayerInst.unsent s now why = ok s' := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      rw [pop.run, bind_ok]
    have wireSize := related.inv.owedWire frame (by rw [queue]; simp)
    have mtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
    have step : IpNativeEvolvedStep c₀ state ev next :=
      ⟨rest, queue, by simpa only [mtu] using wireSize.1, wireSize.2, rfl⟩
    have runs := related.runs.snoc step
    have fromStart : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) next :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
        hi.2.2.2.2.2.1, trivial⟩) runs
    have inv : IpNativeEvolvedInv c e4 e6 r4 r6 state.groups4 state.groups6 s' next.q :=
      { related.inv with
        pmax := related.inv.pmax.frame rfl rfl rfl
        routeCache := ⟨related.inv.routeCache.last4_empty, related.inv.routeCache.last6_valid⟩
        owed := pop.owes
        icmpCountHalf := by simpa only [s', pop.count_eq] using related.inv.icmpCountHalf
        icmpSizeMtu := by simpa only [s', pop.size_eq] using related.inv.icmpSizeMtu
        icmpSizeMax := by simpa only [s', pop.size_eq] using related.inv.icmpSizeMax
        owedWire := fun f member => related.inv.owedWire f (by rw [queue]; exact List.mem_cons_of_mem _ member)
        ringFrozen := by simpa only [next, s', pop.count_eq] using related.inv.ringFrozen }
    have hNote : RfcFormIpReading.ipReading.down (.request hd.requested)
        (.request frame.nextHop frame.bytes.length frame.tos) := by
      simpa only [RfcFormIpReading.ipReading, ipAddrOf_eq] using
        And.intro hop.symm (And.intro bytes.symm tos.symm)
    have history : Kept r RfcFormIpReading.ipReading (l ++ [ev])
        (h ++ [.down (.request hd.requested), .unsent why]) := by
      refine ⟨⟨_, fromStart⟩, ?_, ?_, ?_, ?_⟩
      · simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
          Machines.Rfc.ofSteps, ev, ipEvolvedBelow, List.flatMap_append] using
          congrArg (· ++ [Whole.Below.unsent (RfcFormIpReading.ipSendRefusalOf why)]) related.kept.below
      · simpa [tookAbove_append, tookAbove, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ev,
          ipEvolvedAbove, List.flatMap_append] using related.kept.above
      · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil, r, ipNativeEvolvedRfc,
          Machines.Rfc.ofSteps, ev, ipEvolvedUp, List.flatMap_append] using related.kept.up
      · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil, r, ipNativeEvolvedRfc,
          Machines.Rfc.ofSteps, ev, ipEvolvedDown, List.flatMap_append] using
          forall₂_snoc related.kept.down hNote
    have atTime : r.At (r.clock l now) [ev] := by
      intro event member t timed
      simp only [List.mem_singleton] at member
      subst event
      cases timed
    refine ⟨s', [ev], ran, ⟨c, e4, e6, r4, r6, next, ?_⟩, atTime, ?_⟩
    · exact { related with
        places := related.places.kept (by keeps_places)
        runs := runs
        inv := inv
        kept := history
        now_eq := by
          change s.host.now.val = _
          rw [related.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero] }
    · exact ipNativeEvolved_onTime_of_runs
        (runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
          hi.2.2.2.2.2.1, trivial⟩) related.runs)
        (fun k a member _ => related.inv.sound k a member)
        fromStart related.inv.heldNone (fun f hf => by
          have hKeep := inv.owedWire f hf
          simpa only [mtu] using hKeep) atTime

#print axioms ipNativeEvolvedRel_prepared_unsent

end StackGlue.Poll
