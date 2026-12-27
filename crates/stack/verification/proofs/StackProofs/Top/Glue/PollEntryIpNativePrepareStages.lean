import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded
import StackProofs.Top.Glue.PollEntryIpNativePrepareOwed
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Join.HostParts
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import IpLayer.Lemmas.Prepare
import IpLayer.Step.Prepare

/-! Native `Ip.prepare` stages 1–7 (`want_wake`, conditional `set_now`,
`path_mtu_clock`, `settle_owed`, `Ip.expire`, and front/retry
dispatch) over `IpNativeEvolvedCleanRel` across the full `68..65535` device MTU
range. -/

open Aeneas Aeneas.Std Result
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

section NativePrepareStages

variable {R MB : Usize}

/-- Native-MTU evolved IP relation paired with `IpNativeStaticRoutes4Clean`
(vacuous whenever `r4 = []`, established at `InterfaceOf.new` and after every
`Stack.configure` commit whose static IPv4 gateways are non-broadcast, and
inductively preserved by `Ip.prepare`). -/
def IpNativeEvolvedCleanRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st,
    IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st ∧
    IpNativeStaticRoutes4Clean e4 r4 s st.q.paths

theorem IpNativeEvolvedCleanRel.toNative
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt, _⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, atSt⟩

theorem latest_all_some_native
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (es : List IpEvolvedEv) (t : Nat)
    (hall : ∀ e ∈ es, ipEvolvedTime c₀ e = some t) (hne : es ≠ []) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest es = t := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    have he : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time e = some t := hall e List.mem_cons_self
    cases rest with
    | nil => simp [Machines.Rfc.latest, he]
    | cons e2 rest2 =>
      have hih := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by simp)
      change max (((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time e).getD 0)
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (e2 :: rest2)) = t
      rw [he, hih]; simp

theorem kept_append_silent_native
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l es : List IpEvolvedEv} {h : List IpEv} {st' : IpEvolvedState}
    (hrun : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hkept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hsil : ∀ e ∈ es, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
      ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = []) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) h := by
  refine ⟨⟨st', hrun⟩, ?_, ?_, ?_, ?_⟩
  · simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).1)] using hkept.below
  · simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.1)] using hkept.above
  · simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.1)] using hkept.up
  · simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.2)] using hkept.down

/-- A call took IP from `s` to `s3` by the silent events `E` alone, each at the clock of the call,
and left no reassembly past its deadline. -/
structure NativeTimedSteps
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (st : IpEvolvedState) (now : U64)
    (s3 : StackDriven.IpState R MB) (st2 : IpEvolvedState) (E : List IpEvolvedEv) : Prop where
  limits : tableLimits s3.host = tableLimits s.host
  runs_E : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ E) st2
  sil_E : ∀ e ∈ E, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
    ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = some (callNow now).val
  meta_eq : st2.gateway4 = st.gateway4 ∧ st2.addrs4 = st.addrs4 ∧ st2.tried4 = st.tried4 ∧
    st2.tried6 = st.tried6 ∧ st2.q.six = st.q.six
  same : st2.SameSettings st
  aged_nil : E = [] → st2.q.aged = st.q.aged
  hostConfig2 : st2.hostConfig c₀ = hostOf c e4 e6 st2.groups4 st2.groups6
  inv3 : IpNativeEvolvedInv c e4 e6 r4 r6 st2.groups4 st2.groups6 s3 st2.q
  inv6_2 : ReasmV6Inv (hostOf c e4 e6 st2.groups4 st2.groups6) st2.q.reasm
  clean3 : IpNativeStaticRoutes4Clean e4 r4 s3 st2.q.paths
  now_or : s3.host.now = s.host.now ∨ s3.host.now = callNow now
  moves_now : E ≠ [] → s3.host.now = callNow now

/-- The relation holds after such a call, with the events of the call and at most one more. -/
theorem IpNativeEvolvedAt.timed_tail
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {now : U64} {s3 : StackDriven.IpState R MB} {st2 : IpEvolvedState} {E : List IpEvolvedEv}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now)
    (sp : NativeTimedSteps c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l st now s3 st2 E) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ es st_fin,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s3 (l ++ es) h st_fin ∧
      IpNativeStaticRoutes4Clean e4 r4 s3 st_fin.q.paths ∧
      r.At (r.clock l now) es ∧
      st_fin.q.owed = st2.q.owed ∧ st_fin.q.reasm = st2.q.reasm := by
  intro r
  have hcall_eq : (callNow now).val = callTime now := callNow_val now
  have hclk : r.clock l now = (callNow now).val := by
    simp only [Machines.Rfc.clock, r, ← atSt.now_eq, ← hcall_eq]; omega
  by_cases hstill : s3.host.now = s.host.now ∧ E = []
  · have hE_nil : E = [] := hstill.2
    have hnow_same : s3.host.now = s.host.now := hstill.1
    have haged_same : st2.q.aged = s3.host.now.val := by
      rw [sp.aged_nil hE_nil, hnow_same]; exact atSt.aged
    have hrun_nil : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ []) st2 := by
      simpa [hE_nil] using sp.runs_E
    have hrunInit_nil : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ []) st2 :=
      runs_any_start hrun_nil
    exact ⟨[], st2, {
      cfgBase := by rw [sp.same.settings c₀, sp.meta_eq.1]; exact atSt.cfgBase
      addrs4Eq := sp.meta_eq.2.1.trans atSt.addrs4Eq
      routes4Eq := sp.meta_eq.2.2.1.trans atSt.routes4Eq
      routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq, places := atSt.places.kept sp.limits
      runs := hrun_nil, inv := sp.inv3, v6_entries := sp.inv6_2
      kept := kept_append_silent_native hrunInit_nil atSt.kept (fun _ hm => nomatch hm)
      now_eq := by rw [List.append_nil, hnow_same]; exact atSt.now_eq
      aged := haged_same }, sp.clean3, (fun _ hm => nomatch hm), rfl, rfl⟩
  · have hs3_call : s3.host.now = callNow now := by
      by_cases hEne : E = []
      · rcases sp.now_or with hs | hc
        · exact absurd ⟨hs, hEne⟩ hstill
        · exact hc
      · exact sp.moves_now hEne
    obtain ⟨k4, k6, q_fin, hStepAge, hInvFin, hqFinEq⟩ :=
      sp.inv3.age_step (callNow now).val (by rw [← hs3_call]; exact sp.inv3.agedLe) (by rw [hs3_call])
    let ageEv : IpEvolvedEv := .normal (.age (callNow now).val k4 k6)
    let es := E ++ [ageEv]
    let st_fin : IpEvolvedState := { st2 with q := q_fin }
    have hStepNat : IpEvolvedStep c₀ st2 ageEv st_fin :=
      (IpEvolvedStep.normal id q_fin (by simp [Whole.Ev.Reconfig]) (by
        change Whole.Step (st2.hostConfig c₀) ipChoices st2.q _ q_fin; rw [sp.hostConfig2]; exact hStepAge))
    have hrun_fin : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ es) st_fin := by
      rw [show l ++ es = (l ++ E) ++ [ageEv] by simp [es, List.append_assoc]]
      exact sp.runs_E.snoc hStepNat
    have hrunInit_fin : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st_fin :=
      runs_any_start hrun_fin
    have hsil_es : ∀ e ∈ es, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
        ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = some (callNow now).val := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact sp.sil_E e h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hAt_fin : r.At (r.clock l now) es := fun e he t' ht' => by
      have := (hsil_es e he).2.2.2.2
      change ipEvolvedTime c₀ e = some t' at ht'
      rw [this, Option.some.injEq] at ht'; rw [← ht', hclk]
    have hnow_fin : s3.host.now.val = r.latest (l ++ es) := by
      rw [IpLayerTop.latest_append, ← atSt.now_eq,
        latest_all_some_native es (callNow now).val (fun e he => (hsil_es e he).2.2.2.2) (by simp [es]),
        hs3_call]; omega
    exact ⟨es, st_fin, {
      cfgBase := by
        show c = { st2.settings c₀ with gateway4 := st2.gateway4, gateway6 := c.gateway6 }
        rw [sp.same.settings c₀, sp.meta_eq.1]; exact atSt.cfgBase
      addrs4Eq := sp.meta_eq.2.1.trans atSt.addrs4Eq
      routes4Eq := sp.meta_eq.2.2.1.trans atSt.routes4Eq
      routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq, places := atSt.places.kept sp.limits
      runs := hrun_fin, inv := hInvFin
      v6_entries := by dsimp only [st_fin]; rw [hqFinEq]; exact sp.inv6_2
      kept := kept_append_silent_native hrunInit_fin atSt.kept (fun e he => ⟨(hsil_es e he).1, (hsil_es e he).2.1, (hsil_es e he).2.2.1, (hsil_es e he).2.2.2.1⟩)
      now_eq := hnow_fin
      aged := by dsimp only [st_fin]; rw [hqFinEq, hs3_call] },
      sp.clean3.of_same_redir_routes rfl (by dsimp only [st_fin]; rw [hqFinEq]),
      hAt_fin, by dsimp only [st_fin]; rw [hqFinEq], by dsimp only [st_fin]; rw [hqFinEq]⟩

end NativePrepareStages

end StackGlue.Poll
