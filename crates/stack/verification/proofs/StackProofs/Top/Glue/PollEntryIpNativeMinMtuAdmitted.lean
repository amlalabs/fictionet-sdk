import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat
import IpLayer.Top.Form.Stays
import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import StackProofs.Top.Glue.PollDeviceGrantLengths
import StackProofs.Top.Glue.PollEntryIpConfiguredHeaderV4

/-! Ordinary native IP laws and the admitted-clock specification for the full device MTU range. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeOrdinaryAndAdmitted

variable {R MB : Usize}

theorem IpNativeEvolvedInv.with_deferred {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (d : U64) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := d } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpNativeEvolvedInv.with_retry {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := d, retry := retry } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

/-- `want` writes the time to ask again, which the invariant does not read. -/
theorem IpNativeEvolvedInv.with_wake {c e4 e6 r4 r6 g4 g6 s q}
    (inv : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) {wake : U64} :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with want_wake := wake } } q :=
  { inv with
    pmax := inv.pmax.frame rfl rfl rfl
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩ }

/-- The invariant does not read which addresses the link refused. -/
theorem IpNativeEvolvedInv.with_refused {c e4 e6 r4 r6 g4 g6 s q}
    (inv : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (refused : Array Bool 8#usize) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with six := { s.host.six with refused } } } q :=
  { inv with
    pmax := inv.pmax.frame rfl rfl rfl
    six := { inv.six with }
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩ }

theorem IpNativeEvolvedInv.with_failed_v6 {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) (tok : U128) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with failed_v6 := tok } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpNativeEvolvedAt.hostConfig_eq
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
  rw [atSt.addrs4Eq]
  exact hostsOfConfig_now atSt.cfgBase atSt.inv.six (atSt.inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) atSt.inv.loopback atSt.inv.timeout4

theorem IpNativeEvolvedAt.runsInit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_any_start atSt.runs

theorem IpNativeEvolvedAt.snoc_counted
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hStep : CountedIds4 c (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices) st.q ev q')
    (hNr : ¬ ev.Reconfig)
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (stays : st.after ev q' = { st with q := q' } := by rfl) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev]) { st with q := q' } :=
  .snoc atSt.runs (IpEvolvedStep.counted_stays quiet q' hNr (by
    change CountedIds4 c₀ (Whole.Step (st.hostConfig c₀) ipChoices) st.q ev q'
    rw [atSt.hostConfig_eq]; exact hStep.of_key (by rw [atSt.cfgBase])) stays)

theorem IpNativeEvolvedAt.snoc_normal
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q')
    (hNr : ¬ ev.Reconfig)
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (silent : ev.readsIds4 = false := by rfl)
    (stays : st.after ev q' = { st with q := q' } := by rfl) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev]) { st with q := q' } :=
  atSt.snoc_counted (.quiet hStep silent) hNr quiet stays

theorem IpNativeEvolvedRel.with_retry
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor { s with deferred_at := d, retry := retry } l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry d retry }⟩

theorem IpNativeEvolvedRel.set_acquiring4_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'
        (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let s' : StackDriven.IpState R MB :=
    { s with host := { s.host with acquiring4 := if enabled then .OnLink else .No } }
  have hSet : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' := by
    unfold Ip.set_acquiring4; cases enabled <;> rfl
  let q' : Whole.State := { st.q with acquiring4 := enabled }
  have hRuns' := atSt.snoc_normal (q' := q') (ev := .setAcquiring4 enabled) rfl (by simp [Whole.Ev.Reconfig])
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal (.setAcquiring4 enabled)])
      { st with q := q' } :=
    runs_any_start hRuns'
  have hInv' : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' := { atSt.inv with
    pmax := atSt.inv.pmax.frame rfl rfl rfl
    routeCache := ⟨atSt.inv.routeCache.last4_empty, atSt.inv.routeCache.last6_valid⟩
    acquiring4 := by cases enabled <;> rfl }
  have hB : ipEvolvedBelow c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hA : ipEvolvedAbove c₀ (.normal (.setAcquiring4 enabled)) = [.setAcquiring4 enabled] := rfl
  have hU : ipEvolvedUp c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hD : ipEvolvedDown c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hKept' : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hB,
        List.flatMap_append] using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hA, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.setAcquiring4 enabled]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using atSt.kept.up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using
        atSt.kept.down
  exact ⟨s', hSet, c, e4, e6, r4, r6, { st with q := q' }, { atSt with
    places := atSt.places.kept (by keeps_places), runs := hRuns', inv := hInv'
    kept := hKept'
    now_eq := by
      show s.host.now.val = _
      rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero] }⟩

theorem ipNativeEvolvedRel_lower_progress
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes R MB).LayerInst.lower_progress s = ok s' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  rcases IpEffect.ip_lower_progress_effect (ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rel⟩
  · exact ⟨_, cleared, rel.with_retry _ _⟩

/-- Every active reassembly slot's deadline is at least `s.reasm.earliest` (below `U64.max`). -/
theorem ipNativeEvolvedInv_earliest_le_first_timeout
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∀ kr ∈ q.reasm,
      s.reasm.earliest.val ≤ kr.2.deadline ∧
      s.reasm.earliest.val < U64.max := by
  intro kr hkr
  obtain ⟨rCfg, hReasm⟩ := hinv.reasm
  obtain ⟨ss, bs, hsl⟩ := hReasm.wf.memSlices
  obtain ⟨hearl, _, hqr_act⟩ := hReasm.matchSlices ss bs hsl.slots_ref hsl.memory_ref
  obtain ⟨i, hs⟩ := hqr_act kr.1 kr.2 hkr
  have hmem_take : (ss.val[i]'hs.lt_len) ∈ ss.val.take s.reasm.count.val := by
    have htl : i < (ss.val.take s.reasm.count.val).length := by
      have hcnt := hsl.count_le; simp only [Slice.length] at hcnt
      have hlt := hs.lt_count; rw [List.length_take]; omega
    have heq : (ss.val.take s.reasm.count.val)[i]'htl = ss.val[i]'hs.lt_len := List.getElem_take
    rw [← heq]; exact List.getElem_mem htl
  have hle := minWake_le_mem _ _ hmem_take hs.active
  have hdl := hs.slot_matches.deadlineEq
  have hwake : slotWake (ss.val[i]'hs.lt_len).deadline ≤ (ss.val[i]'hs.lt_len).deadline.val := by
    unfold slotWake; split_ifs <;> omega
  have hwake_lt : slotWake (ss.val[i]'hs.lt_len).deadline < U64.max := by
    unfold slotWake; split_ifs
    · have : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
      omega
    · have : (ss.val[i]'hs.lt_len).deadline.val ≤ U64.max := by scalar_tac
      omega
  rw [hearl]
  have hfirst : (ss.val[i]'hs.lt_len).deadline.val ≤ kr.2.deadline := by
    rw [hdl]; exact Nat.min_le_right _ _
  exact ⟨by omega, by omega⟩

end NativeOrdinaryAndAdmitted

#print axioms IpNativeEvolvedRel.set_acquiring4_step
#print axioms ipNativeEvolvedRel_lower_progress
#print axioms ipNativeEvolvedInv_earliest_le_first_timeout
end StackGlue.Poll
