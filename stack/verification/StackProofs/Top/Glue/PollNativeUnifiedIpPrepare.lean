import StackProofs.Top.Glue.PollEntryIpConfiguredPathsFit
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepareStages
import StackProofs.Top.Glue.PollEntryIpNativePrepare

/-! Full native `Ip.prepare`, `emit`, `unsent`, and `deferred` refinement over
`IpNativeRoutedRel` across the full `68..65535` device MTU range under ONLY
`r4 = [] ∨ NoStaleRoute4` (ZERO `Routes4NoBcastTie`, ZERO `redirGw4`, ZERO
`noRedir4`, preserving `ConfiguredPaths` and `IpNativeStaticRoutes6Clean`). -/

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

section UnifiedPrepareFull

variable {R MB : Usize}

/-- At device MTUs up to 1280, the owed wire bound suffices for every IPv6 path. -/
theorem ipNativeUnifiedPreparedFrameFits_of_mtu_le_1280
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (small : s.host.config.mtu.val ≤ 1280) :
    IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h := by
  intro c e4 e6 r4 r6 state related frame rest queue _
  have member : frame ∈ (withShadowQSix state.q s.host.six e6).owed := by
    change frame ∈ state.q.owed
    rw [queue]
    exact List.mem_cons_self
  have bound := (related.inv.shadowRouted.owedWire frame member).1
  have mtu : c.mtu.val ≤ 1280 := by
    have eq : s.host.config.mtu = c.mtu := related.inv.shadowRouted.mtuEq
    rwa [eq] at small
  have fits := related.inv.shadowRouted.paths.fitsCurrentLink6 (q := withShadowQSix state.q s.host.six e6)
    (k := Whole.key6 frame.bytes) rfl
    (le_min bound (bound.trans mtu)) related.inv.shadowRouted.pmax.mtu6_floor related.inv.shadowRouted.pmax.mtu6_le
  rw [related.hostConfig_eq]
  exact Nat.le_min.mp fits

/-- A prepared head checked by `front_fitting` fits the current IPv6 link and path limit. -/
theorem ipNativeUnifiedPreparedFrameFits_of_head_check
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    {entries active : Slice Pmtu6}
    (read : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries)
    (prefixRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      entries { «end» := IpLayerPmtu.owedCount s.host } = ok active)
    (headFits : IpHeadFitsAt (ipMem R MB) s.host.icmp active s.host.payload_max.2
      s.host.now s.host.config.path_mtu_expiry_ms.2) :
    IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h := by
  intro c e4 e6 r4 r6 state related frame rest queue ipv6
  have raw : Owes (ipMem R MB) s.host.icmp state.q.owed := related.inv.shadowRouted.owed
  have owed := queue ▸ raw
  rcases headFits with empty | ⟨first, _, gotFirst, check, _⟩
  · have count := owed.frames_len; rw [empty] at count; simp at count
  obtain ⟨buffer, bufferRead, wire⟩ := first_bytes_spec (ipMem R MB) s.host.icmp frame rest owed
  have firstEq := Library.ok_inj (bufferRead.symm.trans gotFirst); subst first
  have length : buffer.length = frame.bytes.length := by rw [← wire, wire_length]
  obtain ⟨fixed, parsed, parses⟩ := ok_of_spec
    (Ipv6Write.ipv6_fixed_read ⟨fun _ => false, fun _ => true, fun _ => 0⟩ buffer)
  have decoded : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) buffer.val = frame.bytes := wire
  rw [decoded] at parses
  have is6 := decide_eq_true_eq.mp ipv6
  cases fixed with
  | none =>
    rcases parses with ⟨short, _⟩ | ⟨_, version⟩
    · omega
    · exact (version.2 (show v6Version frame.bytes = 6 from is6.2)).elim
  | some v6 =>
    obtain ⟨forty, _, _, _, _, _, destination⟩ := parses
    obtain ⟨stored, view, _, _, _⟩ := related.inv.shadowRouted.pmtu
    have modelRead : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok stored := view.read
    have entriesEq := Library.ok_inj (modelRead.symm.trans read); subst entries
    obtain ⟨cachePrefix, otherRead, payloadRead, _⟩ := IpLayerPmtu.owed_cache6_spec (ipMem R MB) s.host stored view
    cases Library.ok_inj (otherRead.symm.trans prefixRead)
    obtain ⟨limit, limitRead, limitValue⟩ :=
      ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 related.inv.shadowRouted.cfgOk).1 related.inv.shadowRouted.pmax related.inv.shadowRouted.pmtu
        s.host.now (fun _ => related.aged) v6.destination (source6 frame.bytes) (trafficClass6 frame.bytes)
    simp only [parsed, bind_ok] at check
    change Host.payload_max6 (ipMem R MB) s.host v6.destination = ok limit at limitRead
    rw [payloadRead v6.destination, limitRead, bind_ok] at check
    simp only [lift, bind_ok] at check
    obtain ⟨total, added, checked⟩ := Library.bind_ok_inv check
    have totalValue := UScalar.add_equiv (UScalar.cast .Usize limit) 40#usize
    rw [added] at totalValue
    have accepted : buffer.length ≤ total.val := decide_eq_true_eq.mp (Library.ok_inj checked)
    have key : (⟨true, source6 frame.bytes, natBytes 16 v6.destination.val,
        trafficClass6 frame.bytes⟩ : PathKey) = Whole.key6 frame.bytes := by
      show _ = (⟨true, source6 frame.bytes, destination6 frame.bytes, trafficClass6 frame.bytes⟩ : PathKey)
      rw [IpLayerV6.destination6_eq frame.bytes forty, ← destination]
    rw [key] at limitValue
    change limit.val + 40 = min 65575 (min (state.q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (state.q.paths.sendLimit (state.q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 frame.bytes))) at limitValue
    rw [related.hostConfig_eq]
    have totalSize : total.val = limit.val + 40 := by
      simpa only [U32.cast_Usize_val_eq, show (40#usize : Usize).val = 40 from rfl] using totalValue.2.1
    exact Nat.le_min.mp (show frame.bytes.length ≤ min (state.q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (state.q.paths.sendLimit (state.q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 frame.bytes)) by omega)

private theorem latest_all_some_routed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (es : List IpNativeRoutedEv) (t : Nat)
    (hall : ∀ e ∈ es, ipNativeRoutedTime c₀ e = some t) (hne : es ≠ []) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest es = t := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    have he : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time e = some t := hall e List.mem_cons_self
    cases rest with
    | nil => simp [Machines.Rfc.latest, he]
    | cons e2 rest2 =>
      have hih := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by simp)
      change max (((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time e).getD 0)
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (e2 :: rest2)) = t
      rw [he, hih]; simp

private theorem kept_append_silent_routed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l es : List IpNativeRoutedEv} {h : List IpEv} {st' : IpEvolvedState}
    (hrun : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hkept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hsil : ∀ e ∈ es, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
      ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = []) :
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) h := by
  refine ⟨⟨st', hrun⟩, ?_, ?_, ?_, ?_⟩
  · simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).1)] using hkept.below
  · simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.1)] using hkept.above
  · simpa [Machines.Rfc.madeUp, ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.1)] using hkept.up
  · simpa [Machines.Rfc.madeDown, ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.2)] using hkept.down

private theorem wire_injective_pf : ∀ {a b : List U8}, wire a = wire b → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [wire, List.map_cons, List.cons.injEq] at h
    have hxy : x = y := UScalar.eq_of_val_eq (by simpa using congrArg UInt8.toNat h.1)
    rw [hxy, wire_injective_pf h.2]

private theorem path_payload6_empty_clock_pf
    (active : Slice Pmtu6) (link : U32) (d : U128) (t1 t2 expiry : U64)
    (hempty : active.length = 0) :
    path_payload6 active link d t1 expiry = path_payload6 active link d t2 expiry := by
  have his : core.slice.Slice.is_empty active = ok true := by unfold core.slice.Slice.is_empty; simp [hempty]
  unfold path_payload6; rw [his, bind_ok, bind_ok]; simp

private theorem ipHeadFitsAt_of_same_first_pf
    {q1 q2 : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    {active : Slice Pmtu6} {link : U32} {eff1 eff2 expiry : U64}
    {f : StackBoundary.Frame} {rest1 rest2 : List StackBoundary.Frame}
    (h1 : Owes (ipMem R MB) q1 (f :: rest1))
    (h2 : Owes (ipMem R MB) q2 (f :: rest2))
    (hFit : IpHeadFitsAt (ipMem R MB) q1 active link eff1 expiry)
    (hClock : eff1 = eff2 ∨ active.length = 0) :
    IpHeadFitsAt (ipMem R MB) q2 active link eff2 expiry := by
  rcases hFit with hlen0 | ⟨first1, _, hfirst1, hcheck1, _⟩
  · exfalso; have := h1.frames_len; rw [hlen0] at this; simp at this
  · obtain ⟨first1', hfb1', hw1⟩ := first_bytes_spec (ipMem R MB) q1 f rest1 h1
    obtain ⟨first2, hfb2, hw2⟩ := first_bytes_spec (ipMem R MB) q2 f rest2 h2
    have heq1 : first1' = first1 := Library.ok_inj (hfb1'.symm.trans hfirst1); subst heq1
    have hsame : first2 = first1' := Slice.ext first2 first1' (wire_injective_pf (hw2.trans hw1.symm)); subst hsame
    obtain ⟨o2, hfront2, _, _⟩ := front_spec (ipMem R MB) q2 (f :: rest2) h2
    refine Or.inr ⟨first2, o2, hfb2, ?_, hfront2⟩
    rcases hClock with rfl | hlen
    · exact hcheck1
    · obtain ⟨ofix, hfix, _⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C first2)
      simp only [hfix, bind_ok] at hcheck1 ⊢
      cases ofix with
      | none => exact hcheck1
      | some v6 =>
        dsimp only at hcheck1 ⊢
        rw [← path_payload6_empty_clock_pf active link v6.destination eff1 eff2 expiry hlen]; exact hcheck1

private theorem routedOnTimeLog_of_recoverable
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {time : Nat}
    (recoverable : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable log time) :
    RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ log := by
  obtain ⟨extension, _, _, _, valid⟩ := recoverable
  intro pre ev post st t splitLog runs eventTime
  exact valid pre ev (post ++ extension) st t
    (by rw [splitLog]; simp [List.append_assoc]) runs eventTime

/-- Native preparation keeps the exact reached route configuration, records
the silent maintenance interval with quiet events and returns the checked queue head or quiet end. -/
theorem ipNativeUnifiedAt_prepare_spec_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now) :
    let m := ipTakes R MB
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ o s' es st', m.LayerInst.prepare s now = ok (o, s') ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h st' ∧
      (∀ e ∈ es, IpEvQuiet e) ∧
      (r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) st'.q.paths) ∧
      (IpNativeStaticRoutes6Clean r6 st.q.paths → IpNativeStaticRoutes6Clean r6 st'.q.paths) ∧
      r.At (r.clock l now) es ∧
      (∀ hd, o = some hd →
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (1280 < s'.host.config.mtu.val → IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h)) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  intro m r
  have hns := atSt.noStale4
  have hinv := atSt.inv.shadowRouted
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hcall_eq : (callNow now).val = callTime now := callNow_val now
  have hclk : r.clock l now = (callNow now).val := by
    simp only [Machines.Rfc.clock, r, ← atSt.now_eq, ← hcall_eq]; omega
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨o, s3, st1, st2, E, sp⟩ := ipNativeUnifiedAt_prepare_stages now atSt hClk
  obtain ⟨es, st_fin, hAtFin, hQuiet_es, hRoutesEq, hAt_es, hFinOwed, hFinReasm⟩ :
      ∃ es st_fin,
        IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s3 (l ++ es) h st_fin ∧
        (∀ e ∈ es, IpEvQuiet e) ∧
        st_fin.q.paths.routes = st.q.paths.routes ∧
        r.At (r.clock l now) es ∧
        st_fin.q.owed = st2.q.owed ∧ st_fin.q.reasm = st2.q.reasm := by
    by_cases hstill : s3.host.now = s.host.now ∧ E = []
    · have hE_nil : E = [] := hstill.2
      have hnow_same : s3.host.now = s.host.now := hstill.1
      have haged_same : st2.q.aged = s3.host.now.val := by rw [sp.aged_nil hE_nil, hnow_same]; exact atSt.aged
      have hrun_nil : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) (l ++ []) st2 := by
        simpa [hE_nil] using sp.runs_E
      have hrunInit_nil : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ []) st2 :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_nil
      exact ⟨[], st2, {
        cfgBase := by rw [sp.same.settings c₀, sp.meta_eq.1]; exact atSt.cfgBase
        addrs4Eq := sp.meta_eq.2.1.trans atSt.addrs4Eq
        routes4Eq := sp.meta_eq.2.2.1.trans atSt.routes4Eq
        routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq, places := atSt.places.kept (ip_prepare_keeps_six_fit sp.prep_ok).2.1
        runs := hrun_nil
        inv := by rw [sp.same.groups4, sp.same.groups6]; exact sp.inv3
        v6_entries := by rw [sp.same.groups4, sp.same.groups6]; exact sp.inv6_2
        noStale4 := by
          rw [sp.redir_eq]
          exact hns.imp id (fun clean entry member => clean entry (by rw [← sp.meta_eq.2.2.2.2.2]; exact member))
        lt1280NoV6 := fun hLow => by rw [sp.six_eq]; exact atSt.lt1280NoV6 hLow
        clean6 := atSt.clean6.of_subset_routes (fun entry member =>
          Or.inl (by rw [← sp.meta_eq.2.2.2.2.2]; exact member))
        kept := kept_append_silent_routed hrunInit_nil atSt.kept (fun _ hm => nomatch hm)
        now_eq := by rw [List.append_nil, hnow_same]; exact atSt.now_eq
        aged := haged_same }, (fun _ hm => nomatch hm), sp.meta_eq.2.2.2.2.2, (fun _ hm => nomatch hm), rfl, rfl⟩
    · have hs3_call : s3.host.now = callNow now := by
        by_cases hEne : E = []
        · rcases sp.now_or with hs | hc
          · exact absurd ⟨hs, hEne⟩ hstill
          · exact hc
        · exact sp.moves_now hEne
      obtain ⟨k4, k6, q_finSh, hStepAgeSh, hInvFinSh, hqFinEqSh⟩ :=
        sp.inv3.shadowRouted.age_step (callNow now).val
          (by rw [← hs3_call]; exact sp.inv3.shadowRouted.agedLe)
          (by change (callNow now).val ≤ s3.host.now.val; rw [hs3_call])
      let q_fin : Whole.State := { q_finSh with six := st2.q.six }
      have ⟨hSameSix, hStepAge⟩ := wholeStep_lift_six hStepAgeSh st2.q.six
      have hInvFin : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s3 q_fin :=
        sp.inv3.of_shadowStep rfl rfl hSameSix hInvFinSh
      have hqFinEq : q_fin =
          { st2.q with
            paths := { st2.q.paths with paths := q_fin.paths.paths }
            pmtu4 := q_fin.pmtu4
            aged := (callNow now).val } := by
        dsimp only [q_fin]
        rw [hqFinEqSh]
        rfl
      let ageEv : IpNativeRoutedEv := .evolved (.normal (.age (callNow now).val k4 k6))
      let es := E ++ [ageEv]
      let st_fin : IpEvolvedState := { st2 with q := q_fin }
      have hStepNat : IpNativeRoutedStep c₀ st2 ageEv st_fin :=
        ⟨(IpEvolvedStep.normal id q_fin (by simp [Whole.Ev.Reconfig]) (by
          change Whole.Step (st2.hostConfig c₀) ipChoices st2.q _ q_fin; rw [sp.hostConfig2]; exact hStepAge)), IpEvolvedEv.noEnd4 rfl⟩
      have hrun_fin : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) (l ++ es) st_fin := by
        rw [show l ++ es = (l ++ E) ++ [ageEv] by simp [es, List.append_assoc]]
        exact sp.runs_E.snoc hStepNat
      have hrunInit_fin : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st_fin :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_fin
      have hsil_es : ∀ e ∈ es, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
          ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = [] ∧ ipNativeRoutedTime c₀ e = some (callNow now).val := by
        intro e he; rcases List.mem_append.mp he with h1 | h2
        · exact sp.sil_E e h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hAt_fin : r.At (r.clock l now) es := fun e he t' ht' => by
        have := (hsil_es e he).2.2.2.2; change ipNativeRoutedTime c₀ e = some t' at ht'
        rw [this, Option.some.injEq] at ht'; rw [← ht', hclk]
      have hnow_fin : s3.host.now.val = r.latest (l ++ es) := by
        rw [IpLayerTop.latest_append, ← atSt.now_eq,
          latest_all_some_routed es (callNow now).val (fun e he => (hsil_es e he).2.2.2.2) (by simp [es]),
          hs3_call]; omega
      have routesFin : st_fin.q.paths.routes = st.q.paths.routes := by
        dsimp only [st_fin]
        rw [hqFinEq]
        exact sp.meta_eq.2.2.2.2.2
      exact ⟨es, st_fin, {
        cfgBase := by
          show c = { st2.settings c₀ with gateway4 := st2.gateway4, gateway6 := c.gateway6 }
          rw [sp.same.settings c₀, sp.meta_eq.1]; exact atSt.cfgBase
        addrs4Eq := sp.meta_eq.2.1.trans atSt.addrs4Eq
        routes4Eq := sp.meta_eq.2.2.1.trans atSt.routes4Eq
        routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq, places := atSt.places.kept (ip_prepare_keeps_six_fit sp.prep_ok).2.1
        runs := hrun_fin
        inv := by
          show IpNativeUnifiedInv c e4 e6 r4 r6 st2.groups4 st2.groups6 s3 q_fin
          rw [sp.same.groups4, sp.same.groups6]; exact hInvFin
        noStale4 := by
          rw [sp.redir_eq]
          exact hns.imp id (fun clean entry member => clean entry (by rw [← routesFin]; exact member))
        lt1280NoV6 := fun hLow => by rw [sp.six_eq]; exact atSt.lt1280NoV6 hLow
        clean6 := atSt.clean6.of_subset_routes (fun entry member =>
          Or.inl (by rw [← routesFin]; exact member))
        v6_entries := by
          show ReasmV6Inv (hostOf c e4 e6 st2.groups4 st2.groups6) q_fin.reasm
          rw [sp.same.groups4, sp.same.groups6, hqFinEq]; exact sp.inv6_2
        kept := kept_append_silent_routed hrunInit_fin atSt.kept
          (fun e he => ⟨(hsil_es e he).1, (hsil_es e he).2.1, (hsil_es e he).2.2.1, (hsil_es e he).2.2.2.1⟩)
        now_eq := hnow_fin, aged := by dsimp only [st_fin]; rw [hqFinEq, hs3_call] },
        (fun e he => ipEvQuiet_of_preservesSix (IpNativeRoutedEv.preservesSix_of_time_some (hsil_es e he).2.2.2.2)),
        routesFin,
        hAt_fin, by dsimp only [st_fin]; rw [hqFinEq], by dsimp only [st_fin]; rw [hqFinEq]⟩
  have hns_fin : r4 = [] ∨ NoStaleRoute4 (redirOf s3.host) st_fin.q.paths := by
    rw [sp.redir_eq]
    exact hns.imp id (fun h0 e he => h0 e (by rw [← hRoutesEq]; exact he))
  have hclean6_fin : IpNativeStaticRoutes6Clean r6 st.q.paths → IpNativeStaticRoutes6Clean r6 st_fin.q.paths :=
    fun hc => hc.of_subset_routes (fun e he => Or.inl (by rw [← hRoutesEq]; exact he))
  have hOnTime0 : OnTime r l es (r.clock l now) (r.clock l now) :=
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => hinv.sound k r0 hm)
      hAtFin.runsInit hAtFin.inv.shadowRouted.heldNone (fun f hf => by rw [← hMtu]; exact hAtFin.inv.shadowRouted.owedWire f hf) hAt_es
  refine ⟨o, s3, es, st_fin, sp.prep_ok, hAtFin, hQuiet_es, hns_fin, hclean6_fin, hAt_es, ?_, ?_⟩
  · intro hd ho
    refine ⟨hOnTime0, fun hgt1280 => ?_⟩
    cases hq1 : st1.q.owed with
    | nil =>
      obtain ⟨extra, hextra_eq, hextra_le⟩ := sp.owed_extra
      rw [hq1, List.nil_append] at hextra_eq
      cases hq2 : st2.q.owed with
      | nil => have hnone := sp.o_nil_if_owed_nil hq2; rw [ho] at hnone; cases hnone
      | cons f rest =>
        have hf1280 : f.bytes.length ≤ 1280 := hextra_le f (by rw [← hextra_eq, hq2]; exact List.mem_cons_self)
        intro c' e4' e6' r4' r6' state' related' frame rest' hq' _
        obtain ⟨fb1, hfb1, hw1⟩ := first_bytes_spec (ipMem R MB) s3.host.icmp f rest (hq2 ▸ sp.inv3.shadowRouted.owed)
        obtain ⟨fb2, hfb2, hw2⟩ := first_bytes_spec (ipMem R MB) s3.host.icmp frame rest' (hq' ▸ related'.inv.shadowRouted.owed)
        have hfbEq : fb1 = fb2 := Library.ok_inj (hfb1.symm.trans hfb2)
        have hbytesEq : frame.bytes = f.bytes := by rw [← hw2, ← hfbEq, hw1]
        have hmtu' : 1280 < c'.mtu.val := by
          have hCfg : s3.host.config.mtu = c'.mtu := related'.inv.shadowRouted.mtuEq
          rwa [hCfg] at hgt1280
        have hfits := related'.inv.shadowRouted.paths.fitsCurrentLink6 (q := withShadowQSix state'.q s3.host.six e6')
          (k := Whole.key6 frame.bytes) rfl
          (show frame.bytes.length ≤ min c'.mtu.val 1280 by rw [hbytesEq]; omega)
          related'.inv.shadowRouted.pmax.mtu6_floor related'.inv.shadowRouted.pmax.mtu6_le
        rw [related'.hostConfig_eq]; exact Nat.le_min.mp hfits
    | cons f rest =>
      obtain ⟨q1, entries, active, how1, hEnt3, hAct3, hFits1, hClock⟩ := sp.head_fit f rest hq1
      obtain ⟨extra, hextra_eq, _⟩ := sp.owed_extra
      have how2 : Owes (ipMem R MB) s3.host.icmp (f :: (rest ++ extra)) := by
        have h : Owes (ipMem R MB) s3.host.icmp st2.q.owed := sp.inv3.shadowRouted.owed
        rw [hextra_eq, hq1, List.cons_append] at h
        exact h
      have hFits3 : IpHeadFitsAt (ipMem R MB) s3.host.icmp active s3.host.payload_max.2
          s3.host.now s3.host.config.path_mtu_expiry_ms.2 :=
        ipHeadFitsAt_of_same_first_pf how1 how2 hFits1 hClock
      intro c' e4' e6' r4' r6' state' rel' frame rest' hq' hv6'
      exact ipNativeUnifiedPreparedFrameFits_of_head_check hEnt3 hAct3 hFits3 rel' frame rest' hq' hv6'
  · intro _
    refine ⟨fun hrec => ?_, fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw_ok hw_max hrec => ?_⟩⟩
    · have hrec1 := hOnTime0 hrec
      have hlog1 := routedOnTimeLog_of_recoverable hrec1
      refine ipNativeRouted_recoverable_of_not_overdue hAtFin.runsInit hlog1 hAtFin.inv.shadowRouted.heldNone
        (fun f hf => by rw [← hMtu]; exact hAtFin.inv.shadowRouted.owedWire f hf) (r.clock l now + 1) ?_
      rintro ⟨k0, r0, hm0, _, hlt0⟩
      have hnd := sp.not_due (k0, r0) (by rw [← hFinReasm]; exact hm0)
      dsimp only at hnd; change r0.deadline < _ at hlt0; rw [hclk] at hlt0; omega
    · obtain ⟨w0, hwk⟩ := ipNativeRoutedInv_wake_native hAtFin.inv.shadowRouted
      have hw0_ok : m.LayerInst.wake s3 = ok w0 :=
        sixLim_transport_read (f := fun ip => m.LayerInst.wake ip)
          (fun ip x lim => ip_layer_wake_sixLim (ipMem R MB) ip x lim) hwk.wake_eq
      rw [hw_ok, Result.ok.injEq] at hw0_ok; subst hw0_ok
      show QuietEnd true m s3 (r.Finished (l ++ es))
      by_cases hnil_q : st_fin.q.owed = []
      · have hlog1 := routedOnTimeLog_of_recoverable hrec
        exact Or.inl ⟨⟨st_fin, hAtFin.runsInit, hnil_q, (hwk.max_idle hnil_q hw_max).1,
          hAtFin.inv.shadowRouted.heldNone⟩, hlog1⟩
      · have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
        cases hret3 : s3.retry with
        | none =>
          exfalso
          by_cases hl : IpEffect.DeferredLive s3
          · have := (hwk.owed_deferred hnil_q hret3 hl).2; omega
          · have := hwk.owed_zero hnil_q hret3 hl; omega
        | some _ =>
          let cleared := { s3 with deferred_at := core.num.U64.MAX, retry := none }
          have invCleared := hAtFin.inv.with_retry core.num.U64.MAX none
          obtain ⟨w1, hwk1⟩ := ipNativeRoutedInv_wake_native invCleared.shadowRouted
          have hz := hwk1.owed_zero hnil_q rfl (fun hl => hl.1 hmax64)
          have clearedWake : m.LayerInst.wake cleared = ok w1 :=
            sixLim_transport_read (f := fun ip => m.LayerInst.wake ip)
              (fun ip x lim => ip_layer_wake_sixLim (ipMem R MB) ip x lim) hwk1.wake_eq
          exact Or.inr ⟨_, w1, IpEffect.ip_unblocked_effect (ipMem R MB) s3, clearedWake, by omega⟩

/-- Native preparation keeps the exact reached route configuration, records
the silent maintenance interval and returns the checked queue head or quiet end. -/
theorem ipNativeUnifiedAt_prepare_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now) :
    let m := ipTakes R MB
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ o s' es st', m.LayerInst.prepare s now = ok (o, s') ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h st' ∧
      (r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) st'.q.paths) ∧
      (IpNativeStaticRoutes6Clean r6 st.q.paths → IpNativeStaticRoutes6Clean r6 st'.q.paths) ∧
      r.At (r.clock l now) es ∧
      (∀ hd, o = some hd →
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (1280 < s'.host.config.mtu.val → IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h)) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  obtain ⟨o, s', es, st', prep, atFin, _, hns, hclean, hAt, hReady, hNone⟩ :=
    ipNativeUnifiedAt_prepare_spec_quiet now atSt hClk
  exact ⟨o, s', es, st', prep, atFin, hns, hclean, hAt, hReady, hNone⟩

/-- Preparation from the existential native relation, keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_prepare_spec_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (clock : s.host.now.val ≤ callTime now) :
    let m := ipTakes R MB
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h ∧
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
  obtain ⟨o, s', es, st', actual, after, hquiet, _, _, timed, prepared, quiet⟩ :=
    ipNativeUnifiedAt_prepare_spec_quiet now reached clock
  refine ⟨o, s', es, actual, ⟨⟨c, e4, e6, r4, r6, st', after⟩, htail.append hquiet⟩, timed, ?_, quiet⟩
  intro hd eq
  obtain ⟨onTime, head⟩ := prepared hd eq
  refine ⟨onTime, ?_⟩
  by_cases small : s'.host.config.mtu.val ≤ 1280
  · exact ipNativeUnifiedPreparedFrameFits_of_mtu_le_1280 small
  · exact head (by omega)

/-- Preparation from the existential native relation supplies the frame-fit
condition for every prepared header and retains the exact quiet continuation. -/
theorem ipNativeUnifiedRel_prepare_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (clock : s.host.now.val ≤ callTime now) :
    let m := ipTakes R MB
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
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
  obtain ⟨o, s', es, actual, hrel, timed, ready, quiet⟩ :=
    ipNativeUnifiedRel_prepare_spec_quiet now ⟨rel, .refl⟩ clock
  exact ⟨o, s', es, actual, hrel.1, timed, ready, quiet⟩

end UnifiedPrepareFull

#print axioms ipNativeUnifiedPreparedFrameFits_of_mtu_le_1280
#print axioms ipNativeUnifiedPreparedFrameFits_of_head_check
#print axioms ipNativeUnifiedAt_prepare_spec
#print axioms ipNativeUnifiedRel_prepare_spec

end StackGlue.Poll
