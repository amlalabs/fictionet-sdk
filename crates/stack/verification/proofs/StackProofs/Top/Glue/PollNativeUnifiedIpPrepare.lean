import IpLayer.Top.Routed.Prepares
import StackProofs.Top.Glue.PollEntryIpConfiguredPathsFit
import StackProofs.Top.Glue.PollNativeDefaultHops4
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted
import StackProofs.Top.Glue.PollNativeUnifiedIpTimed

/-! Full native `Ip.prepare`, `emit`, `unsent`, and `deferred` refinement over
`IpNativeUnifiedRel` across the full `68..65535` device MTU range under ONLY
`r4 = [] ∨ NoStaleRoute4` (ZERO `Routes4NoBcastTie`, ZERO `redirGw4`, ZERO
`noRedir4`, preserving `RoutedPaths` and `IpNativeStaticRoutes6Clean`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerExpire IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

section UnifiedPrepareFull

variable {im : IpMemory}

/-- The first message owed, when it fits its path or is no longer than the least link of IPv6, is one that the
rules let out. -/
theorem IpNativeUnifiedAt.preparedFrameFits
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (fits : ∀ f rest, st.q.owed = f :: rest → FitsPath6 (ipMem im) s.host f ∨ f.bytes.length ≤ 1280) :
    IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h := by
  intro c e4 e6 r4 r6 state related frame rest queue ipv6
  rw [related.hostConfig_eq]
  rcases fits frame rest ((atSt.inv.owed.unique related.inv.owed).trans queue) with fits | short
  · obtain ⟨whole, version⟩ := of_decide_eq_true ipv6
    obtain ⟨destination, limit, to_, limited, within⟩ := fits whole version
    obtain ⟨_, again, most⟩ :=
      ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 related.inv.cfgOk).1 related.inv.pmax related.inv.pmtu
        s.host.now (fun _ => related.aged) destination (source6 frame.bytes) (trafficClass6 frame.bytes)
    cases Library.ok_inj (limited.symm.trans again)
    rw [← to_] at most
    exact Nat.le_min.mp (within.trans (most.trans_le (min_le_right _ _)))
  · exact Nat.le_min.mp (related.inv.paths.fitsCurrentLink6 (q := state.q) (k := Whole.key6 frame.bytes) rfl
      (le_min (related.inv.owedWire frame (queue ▸ List.mem_cons_self)).1 short)
      related.inv.pmax.mtu6_floor related.inv.pmax.mtu6_le)

/-- Native preparation keeps the exact reached route configuration, records
the silent maintenance interval with quiet events and returns the checked queue head or quiet end. -/
theorem ipNativeUnifiedAt_prepare_spec_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now) :
    let m := ipTakes im
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ o s' es st', m.LayerInst.prepare s now = ok (o, s') ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h st' ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧
      AccountedRun c₀ st es st' ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd →
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  intro m r
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hcall_eq : (callNow now).val = callTime now := callNow_val now
  have hclk : r.clock l now = (callNow now).val := by
    simp only [Machines.Rfc.clock, r, ← atSt.now_eq, ← hcall_eq]; omega
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨o, s3, E, st2, ran, sp⟩ := atSt.routedAt.prepares (now := now) (by rw [callNow_val]; exact hClk)
  obtain ⟨es, st_fin, hAtFin, hQuiet_es, hTimer, -, hAt_es, hFinOwed, hFinReasm⟩ :=
    atSt.timed_tail hClk (.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws ran)) (IpLayerTop.prepare_groups ran) sp.toReadied
  have hOnTime0 : OnTime r l es (r.clock l now) (r.clock l now) :=
    atSt.onTime hAtFin (ipOwnClock_at_outside (fun e inside => (hQuiet_es e inside).2.1) hAt_es)
  refine ⟨o, s3, es, st_fin, ran, hAtFin, hQuiet_es, hTimer, hAt_es,
    fun _ _ => ⟨hOnTime0, hAtFin.preparedFrameFits (hFinOwed ▸ sp.fits)⟩, ?_⟩
  · intro _
    refine ⟨fun hrec => ?_, fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw_ok hw_max hrec => ?_⟩⟩
    · obtain ⟨_, _, _, finished⟩ := ipOwnClock_recoverable.1 (hOnTime0 hrec)
      refine ipOwnClock_recoverable.2 <| ipNativeRouted_recoverable_of_not_overdue hAtFin.floor hAtFin.runs (.of_finishes finished)
          hAtFin.inv.heldNone
        (hAtFin.inv.owedFits hMtu) hAtFin.reportsGo (r.clock l now + 1) ?_
      rintro ⟨k0, r0, hm0, _, hlt0⟩
      have hnd := sp.none_due (k0, r0) (by rw [← hFinReasm]; exact hm0)
      dsimp only at hnd; change r0.deadline < _ at hlt0; rw [hclk] at hlt0; omega
    · obtain ⟨w0, hwk⟩ := ipNativeRoutedInv_wake_native hAtFin.inv
      have hw0_ok : m.LayerInst.wake s3 = ok w0 :=
        hwk.wake_eq
      rw [hw_ok, Result.ok.injEq] at hw0_ok; subst hw0_ok
      show QuietEnd true m s3 (r.Finished (l ++ es))
      by_cases quiet : IpEffect.OwesNone s3.host
      · obtain ⟨_, _, _, finished⟩ := ipOwnClock_recoverable.1 hrec
        have owed := hAtFin.inv.owed.nil_iff.mpr (IpEffect.owes_none_val.mp quiet).2
        exact Or.inl (hAtFin.runs.finished (.of_finishes finished) owed (hAtFin.reports.none_due quiet.1) (hwk.max_idle owed hw_max).1
          hAtFin.inv.heldNone)
      · have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
        cases hret3 : s3.retry with
        | none =>
          exfalso
          by_cases hl : IpEffect.DeferredLive s3
          · have := (hwk.owed_deferred quiet hret3 hl).2; omega
          · have := hwk.owed_zero quiet hret3 hl; omega
        | some _ =>
          let cleared := { s3 with deferred_at := core.num.U64.MAX, retry := none }
          have invCleared := hAtFin.inv.with_retry core.num.U64.MAX none
          obtain ⟨w1, hwk1⟩ := ipNativeRoutedInv_wake_native invCleared
          have hz := hwk1.owed_zero quiet rfl (fun hl => hl.1 hmax64)
          have clearedWake : m.LayerInst.wake cleared = ok w1 :=
            hwk1.wake_eq
          exact Or.inr ⟨_, w1, IpEffect.ip_unblocked_effect (ipMem im) s3, clearedWake, by omega⟩

/-- Preparation from the existential native relation, keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_prepare_spec_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (clock : s.host.now.val ≤ callTime now) :
    let m := ipTakes im
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧
      (∀ hd, o = some hd →
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, reached⟩, htail⟩ := rel
  obtain ⟨o, s', es, st', actual, after, hquiet, _, timed, prepared, quiet⟩ :=
    ipNativeUnifiedAt_prepare_spec_quiet now reached clock
  exact ⟨o, s', es, actual, ⟨⟨c, e4, e6, r4, r6, st', after⟩, htail.append hquiet⟩, timed, prepared, quiet⟩

end UnifiedPrepareFull

end StackGlue.Poll
