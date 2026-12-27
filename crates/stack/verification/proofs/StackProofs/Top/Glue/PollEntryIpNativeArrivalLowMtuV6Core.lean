import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import IpLayer.Top.LaterClock

/-! Core low-MTU (`68..575`) IPv6 arrival primitives directly on
`IpNativeEvolvedInv` and `IpNativeEvolvedAt`:
- `v6_timed_out_eq_host_of_v6_len_zero` establishes that `v6.timed_out` is a silent
  no-op when `v6_len = 0#usize`;
- `IpNativeEvolvedInv.with_reasm_eq`, `ipNativeEvolved_close_le`,
  `controlOnly_of_nativeEvolvedAt`, and `native_leftOwed_of_set_now` provide
  clock-closing and reassembly-update utilities on `IpNativeEvolvedAt`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

abbrev IpHostLowV6 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

abbrev IpReasmLowV6 (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section NativeArrivalLowMtuV6Core

variable {R MB : Usize}

theorem v6_low_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## Section 1: Silent low-MTU ICMPv6 error path -/

private theorem match_u8_58 {α : Type} (x : U8) (a b : α) :
    (match x with | UScalar.mk 58#8 => a | _ => b) = if x = 58#u8 then a else b := by
  cases x with | mk bv =>
    by_cases h : bv = 58#8
    · subst h; rfl
    · have hne : UScalar.mk (ty := .U8) bv ≠ 58#u8 := fun e => h (by injection e)
      simp [h, hne]

/-- Whenever `host.v6_len = 0#usize`, `v6.timed_out` on a gathering IPv6 slot
always returns `ok host` unchanged. -/
theorem v6_timed_out_eq_host_of_v6_len_zero
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6)
    (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (atIdx : Usize) (now : U64)
    (has6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hZero : host.v6_len = 0#usize)
    (hwf : ReasmWf mem gathered) (hat : atIdx.val < gathered.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref gathered.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref gathered.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering) :
    v6.timed_out mem host gathered atIdx now = ok host := by
  let sl := ss.val[atIdx.val]'hvl
  obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem gathered atIdx hwf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl_s = sl := rfl
  rw [hsl_eq] at hslot_ok
  have hnf : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref gathered.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl_u, unit, hunit_post⟩ := reasm_unit_spec mem gathered atIdx hwf hat hnf ss bs hss hbs
  have hsl_u : ss.val[atIdx.val]'hvl_u = sl := rfl
  have hunit_ok := hunit_post.ok_eq
  have hunit_len := hunit_post.len_eq
  rw [hsl_u] at hunit_len
  obtain ⟨w1, w0, hss', hbs', _, _, hswfs, _, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss'; subst hss'
  rw [hbs, Result.ok.injEq] at hbs'; subst hbs'
  have hswf := hswfs atIdx.val hat
  have hne_free : sl.phase ≠ .Free := by rw [hgath]; intro hc; cases hc
  have hhz_le : sl.head.val + sl.zero.val ≤ unit.length := by
    have hz_le_reach : sl.zero.val ≤ sl.reach.val := hswf.zeroBound hne_free
    have htb : sl.total = reasm.UNKNOWN ∨ (sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ gathered.data_max.val) :=
      hswf.totalBound hne_free
    rcases htb with hu | ⟨hge, _⟩
    · rw [hu] at hunit_len; simp only [↓reduceIte] at hunit_len; omega
    · by_cases hu : sl.total = reasm.UNKNOWN
      · rw [hu] at hunit_len; simp only [↓reduceIte] at hunit_len; omega
      · rw [ite_eq_right hu] at hunit_len; omega
  have hhead_le : sl.head.val ≤ unit.length := by omega
  obtain ⟨inv, hinv_ok, _, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit hhead_le)
  have hu_max : unit.length ≤ Usize.max := by scalar_tac
  obtain ⟨iSum, hiSum_ok, hiSum_v⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := sl.zero) (by omega))
  obtain ⟨tail, htail_ok, _, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sl.head, «end» := iSum } unit
      (by show sl.head.val ≤ iSum.val; rw [hiSum_v]; omega) (by rw [hiSum_v]; exact hhz_le))
  obtain ⟨ou, hou_ok, _⟩ := ok_of_spec (Ipv6Upper.ipv6_upper_skipping_ah tail sl.next 0#usize (tail.length + 1) (by omega))
  have hrep := v6_report_eq_host_of_v6_len_zero mem host s6 now sl.cast
    (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail])
    { error := .V6TimeExceeded 1#u8, group := false } has6 hZero
  unfold v6.timed_out
  refine v6_low_bind hslot_ok (v6_low_bind hunit_ok (v6_low_bind hinv_ok (v6_low_bind hiSum_ok
    (v6_low_bind htail_ok (v6_low_bind hou_ok ?_)))))
  cases ou with
  | none => simp only [lift, bind_ok]; exact hrep
  | some p1 =>
    rcases p1 with ⟨i1, upper⟩
    refine (match_u8_58 i1 _ _).trans ?_
    by_cases h58 : i1 = 58#u8
    · simp only [h58, ↓reduceIte]
      by_cases hlt : upper < Slice.len tail
      · simp only [hlt, ↓reduceIte]
        have hlt_v : upper.val < tail.length := by scalar_tac
        obtain ⟨b, hb_ok, _⟩ := ok_of_spec (Slice.index_usize_spec tail upper hlt_v)
        refine v6_low_bind hb_ok ?_
        split_ifs
        · rfl
        · simp only [lift, bind_ok]; exact hrep
      · simp only [hlt, ↓reduceIte, lift, bind_ok]; exact hrep
    · simp only [h58, ↓reduceIte, lift, bind_ok]; exact hrep

/-! ## Section 2: `IpNativeEvolvedInv` & `IpNativeEvolvedAt` utilities -/

/-- Update `s.reasm` and `q.reasm` inside `IpNativeEvolvedInv` when `count`,
`data_max`, and `holding` are preserved and every surviving entry keeps `sound`
and `v4Live`. -/
theorem IpNativeEvolvedInv.with_reasm_eq
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig}
    (r1 : IpReasmLowV6 R MB) (qr1 : List (Key × Reassembly))
    (hrinv : ReasmInv (ipMem R MB) rCfg r1 qr1)
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max)
    (hhold : r1.holding = s.reasm.holding)
    (hsound : ∀ k r, (k, r) ∈ qr1 → IpLayerRuns.Sound r)
    (hv4 : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ qr1 → r.abandoned = false) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qr1 } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl, routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    reasm := ⟨rCfg, hrinv⟩, slotsFrozen := by show q.slots = r1.count.val; rw [hcnt]; exact hinv.slotsFrozen
    dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20 ∧ (1280 ≤ c.mtu.val → 1460 ≤ r1.data_max.val); rw [hdm]; exact hinv.dataRoom
    reassemblyData4 := by show q.reassembly_data4 = some r1.data_max.val; rw [hdm]; exact hinv.reassemblyData4
    sound := hsound, v4Live := hv4, holdNone := by show r1.holding = r1.count; rw [hhold, hcnt]; exact hinv.holdNone }

/-- Close a native evolved arrival trace at clock `t`, optionally appending one
silent `.normal (.age t k4 k6)` event to synchronize `q.aged` and `r.latest`. -/
theorem ipNativeEvolved_close_le
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s' : StackDriven.IpState R MB} {l es : List IpEvolvedEv} {h xs : List IpEv}
    {st0 st' : IpEvolvedState} {t : Nat}
    (hrun0 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hcfgBase : c = { st'.settings c₀ with gateway4 := st'.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st'.addrs4 = e4) (hroutes4 : st'.tried4 = r4) (hroutes6 : st'.tried6 = r6)
    (hruns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ es) st')
    (hinv' : IpNativeEvolvedInv c e4 e6 r4 r6 st'.groups4 st'.groups6 s' st'.q)
    (hinv6' : ReasmV6Inv (hostOf c e4 e6 st'.groups4 st'.groups6) st'.q.reasm)
    (hkept' : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
    (hnow_le : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ s'.host.now.val)
    (hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (hsync : (st'.q.aged = s'.host.now.val ∧ s'.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = t)
    (places : IpPlaces six₀ s' := by ip_places) :
    ∃ es' st'',
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es') (h ++ xs) st'' ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es' ∧
      Machines.Calls.OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es' t t ∧
      st''.groups4 = st'.groups4 ∧ st''.groups6 = st'.groups6 := by
  have hMtu : c.mtu = c₀.mtu := by rw [hcfgBase]
  have hrunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st' :=
    runs_any_start hruns'
  rcases hsync with ⟨haged, hnow_eq⟩ | hnow_t
  · exact ⟨es, st', {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6, places := places
      runs := hruns', inv := hinv', v6_entries := hinv6', kept := hkept'
      now_eq := hnow_eq, aged := haged },
      hAt, ipNativeEvolved_onTime_of_runs hrun0 hsound0 hrunInit' hinv'.heldNone
        (hinv'.owedFits hMtu) hAt, rfl, rfl⟩
  · obtain ⟨k4, k6, qa, hStep, hInvQa, hShape⟩ := hinv'.age_step s'.host.now.val hinv'.agedLe (le_refl _)
    have hhc : st'.hostConfig c₀ = hostOf c e4 e6 st'.groups4 st'.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [haddrs4]; exact hostsOfConfig_now hcfgBase hinv'.six (hinv'.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) hinv'.loopback hinv'.timeout4
    let evA : IpEvolvedEv := .normal (.age s'.host.now.val k4 k6)
    have hrunsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        (l ++ (es ++ [evA])) { st' with q := qa } := by
      rw [← List.append_assoc]
      exact .snoc hruns' (IpEvolvedStep.normal id qa (by intro hr; cases hr) (by
        change Whole.Step (st'.hostConfig c₀) ipChoices st'.q (.age s'.host.now.val k4 k6) qa
        rw [hhc]; exact hStep))
    have hrunInitA : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (es ++ [evA])) { st' with q := qa } :=
      runs_any_start hrunsA
    have hAtA : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t (es ++ [evA]) := by
      intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hAt x hx tx htx
      · change some s'.host.now.val = some tx at htx; injection htx with htx; omega
    have hkeptA : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ (es ++ [evA])) (h ++ xs) := by
      rw [← List.append_assoc] at hrunInitA ⊢
      exact ⟨⟨_, hrunInitA⟩,
        by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedBelow, evA, Whole.whole] using hkept'.below,
        by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedAbove, evA, Whole.whole] using hkept'.above,
        by simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedUp, evA, Whole.whole] using hkept'.up,
        by simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedDown, evA, Whole.whole] using hkept'.down⟩
    have hnowA : s'.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ (es ++ [evA])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some _ _ s'.host.now.val rfl]; omega
    exact ⟨es ++ [evA], { st' with q := qa }, {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6, places := places
      runs := hrunsA, inv := hInvQa, v6_entries := by rw [hShape]; exact hinv6'
      kept := hkeptA, now_eq := hnowA, aged := by rw [hShape] },
      hAtA, ipNativeEvolved_onTime_of_runs hrun0 hsound0 hrunInitA hInvQa.heldNone
        (hInvQa.owedFits hMtu) hAtA, rfl, rfl⟩

/-- Control-only witness on `ipNativeEvolvedRfc`: since `IpNativeEvolvedRuns`
is deterministic, `Whole.controlOnly (hostOf c e4 e6 g4 g6) [] b` at the
current state lifts directly to `(ipNativeEvolvedRfc ...).controlOnly l b`. -/
theorem controlOnly_of_nativeEvolvedAt
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {b : Whole.Below} (hCtrl : Whole.controlOnly (hostOf c e4 e6 st.groups4 st.groups6) [] b) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).controlOnly l b := by
  intro st' hRun'
  rw [ipNativeEvolvedRuns_hostConfig_det hRun' atSt.runsInit, atSt.hostConfig_eq]; exact hCtrl

/-- Preserve `LeftOwed` backward across a monotone `Host.set_now`. -/
theorem native_leftOwed_of_set_now
    {h0 h1 : IpHostLowV6 R MB} {now1 : U64}
    (hset : Host.set_now (ipMem R MB) h0 now1 = ok h1)
    (hlt : now1.val < U64.max)
    (hlo : LeftOwed (ipMem R MB) h1 now1) :
    LeftOwed (ipMem R MB) h0 now1 := by
  have hct : callNow now1 = now1 := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
  unfold Host.set_now at hset
  rw [call_time_eq, bind_ok, hct] at hset
  obtain ⟨moved, pick⟩ : ∃ moved : U64,
      (if now1 > h0.now then (ok now1 : Result U64) else ok h0.now) = ok moved := by
    split_ifs <;> exact ⟨_, rfl⟩
  have hmv := IpLayerHost.later_clock_val pick
  rw [pick, bind_ok] at hset
  have hfields : h1.pmtu6 = h0.pmtu6 ∧ h1.path_mtu_entries = h0.path_mtu_entries ∧ h1.has_pmtu6 = h0.has_pmtu6 ∧
      h1.icmp = h0.icmp ∧ h1.payload_max = h0.payload_max ∧ h1.config = h0.config ∧ h1.now = moved := by
    split_ifs at hset <;> (simp only [bind_ok] at hset; have := Result.ok_injective hset; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨e, act, o, ic, h1e, h2e, h3e, h4e⟩ := hlo
  have hmax_eq : core.cmp.impls.OrdU64.max now1 h1.now = core.cmp.impls.OrdU64.max now1 h0.now := by
    apply UScalar.eq_of_val_eq; rw [hfields.2.2.2.2.2.2]; unfold core.cmp.impls.OrdU64.max
    split_ifs with hlt1 hlt2 <;> scalar_tac
  refine ⟨e, act, o, ic, by rw [← hfields.1]; exact h1e, ?_, ?_, h4e⟩
  · have : IpLayerPmtu.owedCount h1 = IpLayerPmtu.owedCount h0 := by
      unfold IpLayerPmtu.owedCount; rw [hfields.2.1, hfields.2.2.1]
    rw [← this]; exact h2e
  · rw [← hfields.2.2.2.1, ← hfields.2.2.2.2.1, ← hfields.2.2.2.2.2.1, ← hmax_eq]; exact h3e

end NativeArrivalLowMtuV6Core

#print axioms v6_timed_out_eq_host_of_v6_len_zero
#print axioms IpNativeEvolvedInv.with_reasm_eq
#print axioms ipNativeEvolved_close_le
#print axioms controlOnly_of_nativeEvolvedAt
#print axioms native_leftOwed_of_set_now

end StackGlue.Poll
