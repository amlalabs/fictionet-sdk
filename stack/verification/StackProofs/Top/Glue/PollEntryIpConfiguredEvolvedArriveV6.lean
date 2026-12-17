import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedArriveV4

/-! Full evolved IPv6 packet arrival (`ipEvolvedAt_arrive_v6`) directly on
`IpEvolvedAt` against `ipEvolvedRfc`, covering native `Host.set_now` clock
synchronization when `r6 ≠ []`, `LeftOwed` control-only drops, reassembly
gathering (`HeldThen`), and whole-datagram delivery (`refused`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedArriveV6

variable {R MB : Usize}

private theorem ev_latest_none_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    (ev : IpEvolvedEv) (h : ipEvolvedTime c₀ ev = none) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = 0 := by
  simp [Machines.Rfc.latest, ipEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem ev_latest_some_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    (ev : IpEvolvedEv) (t : Nat) (h : ipEvolvedTime c₀ ev = some t) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = t := by
  simp [Machines.Rfc.latest, ipEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem runs_init_of_ctor6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st) :
    IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) h

private theorem ipEvolved_runs_append6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {l es : List IpEvolvedEv} {st st' : IpEvolvedState}
    (h1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st)
    (h2 : Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) es st') :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ es) st' := by
  induction h2 with
  | nil h0 => subst h0; simpa using h1
  | snoc _ hstep ih => rw [← List.append_assoc]; exact .snoc ih hstep

/-- Generalization of `ipEvolved_close` that also synchronizes `r.latest` when
`Host.set_now` advanced `s'.host.now` to `t` ahead of `r.latest (l ++ es)` by
appending one silent `.normal (.age t k4 k6)` event. -/
theorem ipEvolved_close_le
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s' : StackDriven.IpState R MB} {l es : List IpEvolvedEv} {h xs : List IpEv}
    {st0 st' : IpEvolvedState} {t : Nat}
    (hrun0 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hcfgBase : c = { st'.settings c₀ with gateway4 := st'.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st'.addrs4 = e4) (hroutes4 : st'.routes4 = r4) (hroutes6 : st'.routes6 = r6)
    (hruns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ es) st')
    (hinv' : IpEvolvedInv c e4 e6 r4 r6 st'.groups4 st'.groups6 s' st'.q)
    (hinv6' : ReasmV6Inv (hostOf c e4 e6 st'.groups4 st'.groups6) st'.q.reasm)
    (hkept' : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
    (hnow_le : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ s'.host.now.val)
    (hAt : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (hsync : (st'.q.aged = s'.host.now.val ∧ s'.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = t) :
    ∃ es' st'',
      IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es') (h ++ xs) st'' ∧
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es' ∧
      Machines.Calls.OnTime (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) l es' t t ∧
      st''.groups4 = st'.groups4 ∧ st''.groups6 = st'.groups6 := by
  have hMtu : c.mtu = c₀.mtu := by rw [hcfgBase]
  rcases hsync with ⟨haged, hnow_eq⟩ | hnow_t
  · exact ⟨es, st', {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6
      runs := hruns', inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnow_eq, aged := haged },
      hAt, ipEvolved_onTime_of_runs hrun0 hsound0 (runs_init_of_ctor6 hruns') hinv'.heldNone
        (fun f hf => by rw [← hMtu]; exact hinv'.owedWire f hf) hAt, rfl, rfl⟩
  · obtain ⟨k4, k6, qa, hStep, hInvQa, hShape⟩ := hinv'.age_step s'.host.now.val hinv'.agedLe (le_refl _)
    have hhc : st'.hostConfig c₀ = hostOf c e4 e6 st'.groups4 st'.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [haddrs4]; exact hostsOfConfig_now hcfgBase hinv'.six
    let evA : IpEvolvedEv := .normal (.age s'.host.now.val k4 k6)
    have hrunsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        (l ++ (es ++ [evA])) { st' with q := qa } := by
      rw [← List.append_assoc]
      exact .snoc hruns' ⟨qa, (Whole.hostStep_iff (by intro hr; cases hr)).2 (by
        change Whole.Step (st'.hostConfig c₀) ipChoices st'.q (.age s'.host.now.val k4 k6) qa
        rw [hhc]; exact hStep), rfl⟩
    have hrunInitA := runs_init_of_ctor6 hrunsA
    have hAtA : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t (es ++ [evA]) := by
      intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact hAt x hx tx htx
      change some s'.host.now.val = some tx at htx; injection htx with htx; omega
    have hkeptA : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ (es ++ [evA])) (h ++ xs) := by
      rw [← List.append_assoc] at hrunInitA ⊢
      exact ⟨⟨_, hrunInitA⟩,
        by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedBelow, evA, Whole.whole] using hkept'.below,
        by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedAbove, evA, Whole.whole] using hkept'.above,
        by simpa [Machines.Rfc.madeUp, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedUp, evA, Whole.whole] using hkept'.up,
        by simpa [Machines.Rfc.madeDown, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedDown, evA, Whole.whole] using hkept'.down⟩
    have hnowA : s'.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ (es ++ [evA])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, ev_latest_some_v6 _ s'.host.now.val rfl]; omega
    exact ⟨es ++ [evA], { st' with q := qa }, {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6
      runs := hrunsA, inv := hInvQa, v6_entries := by rw [hShape]; exact hinv6'
      kept := hkeptA, now_eq := hnowA, aged := by rw [hShape] },
      hAtA, ipEvolved_onTime_of_runs hrun0 hsound0 hrunInitA hInvQa.heldNone
        (fun f hf => by rw [← hMtu]; exact hInvQa.owedWire f hf) hAtA, rfl, rfl⟩

private theorem leftOwed_of_set_now
    {h0 h1 : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {now1 : U64}
    (hset : Host.set_now (StackEffect.Tx.ipMem R MB) h0 now1 = ok h1)
    (hle : h0.now.val ≤ now1.val) (hlt : now1.val < U64.max)
    (hlo : LeftOwed (StackEffect.Tx.ipMem R MB) h1 now1) :
    LeftOwed (StackEffect.Tx.ipMem R MB) h0 now1 := by
  have hct : callNow now1 = now1 := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
  unfold Host.set_now at hset; rw [call_time_eq, bind_ok, hct] at hset
  have hfields : h1.pmtu6 = h0.pmtu6 ∧ h1.path_mtu_entries = h0.path_mtu_entries ∧ h1.has_pmtu6 = h0.has_pmtu6 ∧
      h1.icmp = h0.icmp ∧ h1.payload_max = h0.payload_max ∧ h1.config = h0.config ∧ h1.now = now1 := by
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

/-- Exact `IpEvolvedArrives` for IPv6 packets `.Packet (.Ipv6 p mc)` directly
on `IpEvolvedAt`, handling native `Host.set_now` when `r6 ≠ []` (under
`monoRoutes`), `LeftOwed` control-only drops, reassembly (`HeldThen`), and
whole-datagram delivery (`refused`). Unconditional when `r4 = [] ∧ r6 = []`. -/
theorem ipEvolvedAt_arrive_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (htie : Routes4NoBcastTie e4 r4)
    (hmono : (r4 = [] ∧ r6 = []) ∨ s.host.now.val ≤ (callNow now).val)
    (plain6 : c.any_ip = false ∨ r6 = [])
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let mem := StackEffect.Tx.ipMem R MB
  set r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
  set m := StackDriven.Prepare.ipTakes R MB
  set t := r.clock l now
  have hclk : t = max (min now.val (U64.max - 1)) s.host.now.val := ipEvolvedRfc_clock_eq atSt now
  have ht_lt : t < U64.max := by rw [hclk]; have := atSt.inv.nowBelowMax; omega
  have hmtu0 : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  have hlc_ne : (IpLayerV4.castOf lc != .unicast) = mc := by dsimp only [lc]; cases mc <;> simp [IpLayerV4.castOf, bne]
  obtain ⟨h0, hset_branch, hinv0, ht0, hleft0, hs0_sync⟩ :
      ∃ h0,
        (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host) = ok h0 ∧
        IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := h0 } st.q ∧
        t = max (callNow now).val h0.now.val ∧
        (LeftOwed mem h0 (callNow now) → LeftOwed mem s.host (callNow now)) ∧
        (({ s with host := h0 } = s ∧ h0.now = s.host.now) ∨ h0.now.val = t) := by
    have hr6_len : r6.length = s.host.routes6_len.val := by
      rw [← atSt.inv.routes6Take]; unfold liveRoutes6
      rw [List.length_take, s.host.routes6.property]; exact Nat.min_eq_left atSt.inv.routes6Len
    by_cases hr6 : r6 = []
    · have hr6z : (s.host.routes6_len != 0#usize) = false := by
        have hv : s.host.routes6_len.val = 0 := by rw [← hr6_len, hr6]; rfl
        have : s.host.routes6_len = 0#usize := UScalar.eq_of_val_eq hv; simp [this]
      exact ⟨s.host, by simp [hr6z], atSt.inv, by rw [hclk, callNow_val], id, Or.inl ⟨rfl, rfl⟩⟩
    · have hle : s.host.now.val ≤ (callNow now).val := by
        rcases hmono with ⟨_, hr6e⟩ | hle; exact absurd hr6e hr6; exact hle
      have hr6nz : (s.host.routes6_len != 0#usize) = true := by
        have hpos : 0 < r6.length := List.length_pos_iff.mpr hr6
        have hne : s.host.routes6_len ≠ 0#usize := fun hz => by rw [hz] at hr6_len; change r6.length = 0 at hr6_len; omega
        simpa using hne
      have hcn_lt : (callNow now).val < U64.max := by rw [callNow_val]; omega
      have hcn_id : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
      obtain ⟨h0, hset_ok, h0_now, _, _, hinv0⟩ := atSt.inv.with_set_now (callNow now) (by rw [hcn_id]; exact hle)
      have h0_val : h0.now.val = t := by
        rw [h0_now, hcn_id, hclk, callNow_val]; rw [callNow_val] at hle; omega
      exact ⟨h0, by simp only [hr6nz, ↓reduceIte]; exact hset_ok, hinv0, by rw [h0_val, hclk, callNow_val]; omega,
        fun hlo => leftOwed_of_set_now hset_ok hle hcn_lt hlo, Or.inr h0_val⟩
  let s0 := { s with host := h0 }
  obtain ⟨a, s', harr6, _, hbody6⟩ := v6_arrive_evolved s0 st.q hinv0 atSt.v6_entries atSt.unfinished
    hinv0.owed.count_pos plain6 (callNow now) t ht0 ht_lt lc p
  have harr : m.arrive s now (.Packet (.Ipv6 p mc)) = ok (a, s') := by
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem s now (.Packet (.Ipv6 p mc)) = ok (a, s')
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    simp only [call_time_eq, hset_branch, hcast6, Std.bind_ok, bind_ok]; exact harr6
  refine ⟨a, s', harr, by cases a <;> trivial, ?_⟩
  rcases hbody6 with ⟨rfl, hs'_eq0, hfits, hctrl6⟩ |
      ⟨s1, q0, pre, hpre, hinv1, hinv6_1, ev, sg6, q', hnr, hrt, htm_rt, hstep, hbel, habv, hdwn, htm, hres⟩
  · -- Branch 1: `LeftOwed` control-only bailout
    right
    have hkeptOff : Kept r RfcFormIpReading.ipReading (l ++ []) (h ++ [.offered (.Packet (.Ipv6 p mc))]) := by
      simpa using ipEvolved_kept_offered (.Packet (.Ipv6 p mc)) atSt.kept
    have hnow_le : r.latest (l ++ []) ≤ s0.host.now.val := by
      rw [List.append_nil, ← atSt.now_eq]; rcases hs0_sync with ⟨_, hnw⟩ | hnw
      · change s.host.now.val ≤ h0.now.val; rw [hnw]
      · change s.host.now.val ≤ h0.now.val; rw [hnw, hclk]; exact Nat.le_max_right _ _
    have hsync0 : (st.q.aged = s0.host.now.val ∧ s0.host.now.val = r.latest (l ++ [])) ∨ s0.host.now.val = t := by
      rcases hs0_sync with ⟨_, hnw⟩ | hnw
      · left; exact ⟨by change st.q.aged = h0.now.val; rw [hnw, atSt.aged], by change h0.now.val = _; rw [List.append_nil, hnw, atSt.now_eq]⟩
      · exact Or.inr hnw
    obtain ⟨es', st'', atSt', hAt', hOn', groups4, groups6⟩ := ipEvolved_close_le (s' := s0) (st' := st)
      atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
      (by simpa using atSt.runs) hinv0 atSt.v6_entries hkeptOff hnow_le (fun _ hx => by cases hx) hsync0
    exact ⟨rfl,
      ip_owes_of_fits_evolved (plain4 := plain4) atSt.inv atSt.v6_entries atSt.unfinished hmtu0 hns htie now hmono (hleft0 hfits),
      es', controlOnly_of_evolvedAt atSt' (by rw [groups4, groups6]; exact hctrl6), by rw [hs'_eq0]; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  · -- Branch 2: Normal arrival (`pre` + `ev` + optional `AgedRun6`/`SilentStep6Evolved` or `Held` or `Up`)
    left
    let st0 : IpEvolvedState := { st with q := q0 }
    have hpre_facts : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ pre) st0 ∧
        Kept r RfcFormIpReading.ipReading (l ++ pre) h ∧ r.At t pre ∧
        r.latest (l ++ pre) ≤ s1.host.now.val ∧
        ((q0.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ pre)) ∨ s1.host.now.val = t) := by
      rcases hpre with (⟨rfl, hs1_eq0, rfl⟩ | ⟨k_e, owe, sg6_e, rfl, hrt_e, hst_e, hnow_e⟩) | ⟨preW, rfl, hsp⟩
      · refine ⟨by simpa using atSt.runs, by simpa using atSt.kept, (fun _ hx => by cases hx), ?_, ?_⟩
        · rw [List.append_nil, ← atSt.now_eq, hs1_eq0]; rcases hs0_sync with ⟨_, hnw⟩ | hnw
          · change s.host.now.val ≤ h0.now.val; rw [hnw]
          · change s.host.now.val ≤ h0.now.val; rw [hnw, hclk]; exact Nat.le_max_right _ _
        · rw [hs1_eq0]; rcases hs0_sync with ⟨_, hnw⟩ | hnw
          · left; exact ⟨by change st.q.aged = h0.now.val; rw [hnw, atSt.aged], by change h0.now.val = _; rw [List.append_nil, hnw, atSt.now_eq]⟩
          · exact Or.inr hnw
      · let evP := IpEvolvedEv.routed (.expireReasm6 t k_e owe) t none sg6_e
        have hstepP : IpEvolvedStep c₀ st evP st0 :=
          ⟨(by intro hr; cases hr), Or.inr rfl, (fun _ hc => by cases hc),
           fun gw hgw => by rw [atSt.routes6Eq]; exact hrt_e gw hgw, q0, by rw [atSt.hostConfig_eq]; exact hst_e, rfl⟩
        have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ [evP]) st0 :=
          .snoc atSt.runs hstepP
        have hkeptP : Kept r RfcFormIpReading.ipReading (l ++ [evP]) h := by
          have := ipEvolved_kept_snoc (xs := []) (runs_init_of_ctor6 hrunP) atSt.kept rfl rfl .nil .nil
          simpa using this
        have hAtP : r.At t [evP] := by
          intro x hx tx htx; have hxe := List.mem_singleton.mp hx; rw [hxe] at htx
          change some t = some tx at htx; injection htx with htx; exact htx.symm
        have hlatP : r.latest (l ++ [evP]) ≤ s1.host.now.val := by
          rw [hnow_e]; exact ipEvolved_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtP
        exact ⟨hrunP, hkeptP, hAtP, hlatP, Or.inr hnow_e⟩
      · have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ preW.map .normal) st0 :=
          ipEvolved_runs_append6 atSt.runs (runs_normal_of_whole atSt.hostConfig_eq hsp.no_reconfig hsp.runs)
        have hB : (preW.map IpEvolvedEv.normal).flatMap (ipEvolvedBelow c₀) = [] := by
          rw [List.flatMap_map]
          have : preW.flatMap (fun ew => ipEvolvedBelow c₀ (.normal ew)) =
              preW.flatMap (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).below :=
            List.flatMap_congr fun ew _ => ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)
          rw [this]; exact hsp.below_nil
        have hA : (preW.map IpEvolvedEv.normal).flatMap (ipEvolvedAbove c₀) = [] := by
          rw [List.flatMap_map]
          have : preW.flatMap (fun ew => ipEvolvedAbove c₀ (.normal ew)) =
              preW.flatMap (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).above :=
            List.flatMap_congr fun ew _ => ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)
          rw [this]; exact hsp.above_nil
        have hU : (preW.map IpEvolvedEv.normal).flatMap (ipEvolvedUp c₀) = [] := by
          rw [List.flatMap_map]
          have : preW.flatMap (fun ew => ipEvolvedUp c₀ (.normal ew)) =
              preW.flatMap (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).up :=
            List.flatMap_congr fun ew _ => ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)
          rw [this]; exact hsp.up_nil
        have hD : (preW.map IpEvolvedEv.normal).flatMap (ipEvolvedDown c₀) = [] := by
          rw [List.flatMap_map]
          have : preW.flatMap (fun ew => ipEvolvedDown c₀ (.normal ew)) =
              preW.flatMap (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).down :=
            List.flatMap_congr fun ew _ => ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)
          rw [this]; exact hsp.down_nil
        have hkeptP : Kept r RfcFormIpReading.ipReading (l ++ preW.map .normal) h := by
          have := kept_evolved_append (xs := []) (runs_init_of_ctor6 hrunP) atSt.kept
            (by simpa [tookBelow] using hB) (by simpa [tookAbove] using hA) (by simp [ups, hU]) (by simp [downs, hD])
          simpa using this
        have hAtP : r.At t (preW.map .normal) := by
          intro x hx tx htx; obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp hx
          change ipEvolvedTime c₀ (.normal ew) = some tx at htx
          rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)] at htx
          exact hsp.at_t ew hew tx htx
        rcases hsp.clock_move with ⟨rfl, hs1_now⟩ | ⟨_, hs1_t⟩
        · have hq0_eq : q0 = st.q := by
            have hr0 := hsp.runs
            generalize hl0 : ([] : List Whole.Ev) = l0 at hr0
            cases hr0 with
            | nil h => exact h
            | snoc _ _ => simp at hl0
          have hlatP : r.latest (l ++ [].map .normal) ≤ s1.host.now.val := by
            simp only [List.map_nil, List.append_nil]; rw [← atSt.now_eq, hs1_now]
            rcases hs0_sync with ⟨_, hnw⟩ | hnw; change s.host.now.val ≤ h0.now.val; rw [hnw]; change s.host.now.val ≤ h0.now.val; rw [hnw, hclk]; exact Nat.le_max_right _ _
          have hsyncP : (q0.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ [].map .normal)) ∨ s1.host.now.val = t := by
            rcases hs0_sync with ⟨_, hnw⟩ | hnw
            · left; exact ⟨by rw [hq0_eq, hs1_now]; change st.q.aged = h0.now.val; rw [hnw, atSt.aged],
                by simp only [List.map_nil, List.append_nil]; rw [hs1_now]; change h0.now.val = _; rw [hnw, atSt.now_eq]⟩
            · exact Or.inr (by rw [hs1_now]; exact hnw)
          exact ⟨hrunP, hkeptP, hAtP, hlatP, hsyncP⟩
        · have hlatP : r.latest (l ++ preW.map .normal) ≤ s1.host.now.val := by
            rw [hs1_t]; exact ipEvolved_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtP
          exact ⟨hrunP, hkeptP, hAtP, hlatP, Or.inr hs1_t⟩
    obtain ⟨hrunPre, hkeptPre, hAtPre, hlatPre_le, hsyncPre⟩ := hpre_facts
    have hhc0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six
    let evE : IpEvolvedEv := match (generalizing := false) sg6 with | none => .normal ev | some _ => .routed ev t none sg6
    have hevE_form : evE = .normal ev ∨ ∃ t' s4' s6', evE = .routed ev t' s4' s6' := by
      cases sg6 with | none => exact Or.inl rfl | some gw => exact Or.inr ⟨t, none, some gw, rfl⟩
    have hstepE : IpEvolvedStep c₀ st0 evE { st0 with q := q' } := by
      cases hsg : sg6 with
      | none =>
        dsimp only [evE]; rw [hsg]
        refine ⟨q', (Whole.hostStep_iff hnr).2 ?_, rfl⟩
        change Whole.Step (st0.hostConfig c₀) ipChoices q0 ev q'
        rw [hhc0]; simpa [hsg, hostConfigWithStatic] using hstep
      | some gw =>
        dsimp only [evE]; rw [hsg]
        have htm_ev : (Whole.whole (hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) ipChoices).time ev = some t := by
          change ipEvolvedTime c₀ (.normal ev) = some t
          rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]
          exact htm_rt (by rw [hsg]; simp)
        refine ⟨hnr, Or.inr htm_ev, (fun _ hc => by cases hc), fun gw' hgw' => ?_, q', ?_, rfl⟩
        · rw [atSt.routes6Eq]; exact hrt gw' (by rw [hsg]; exact hgw')
        · rw [hhc0]; simpa [hsg] using hstep
    have hrun1a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        ((l ++ pre) ++ [evE]) { st0 with q := q' } := .snoc hrunPre hstepE
    have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        (l ++ (pre ++ [evE])) { st0 with q := q' } := by simpa [List.append_assoc] using hrun1a
    have hbelE : ipEvolvedBelow c₀ evE = [.input (.ipv6 (wire p.val) mc)] := by
      rw [hlc_ne] at hbel; rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hbel
    have habvE : ipEvolvedAbove c₀ evE = [] := by
      rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact habv
    have hdwnE : ipEvolvedDown c₀ evE = [] := by
      rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hdwn
    have htmE_eq : ipEvolvedTime c₀ evE = (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).time ev :=
      ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form
    have hAt1 : r.At t (pre ++ [evE]) := by
      intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hAtPre x hx tx htx
      · change ipEvolvedTime c₀ evE = some tx at htx; rw [htmE_eq] at htx
        rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
        · rw [htn] at htx; cases htx
        · rw [hts] at htx; injection htx with htx; exact htx.symm
    have hlat1_le : r.latest (l ++ (pre ++ [evE])) ≤ s'.host.now.val ∧
        ((q'.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ (pre ++ [evE]))) ∨ s'.host.now.val = t) := by
      rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
      · have hlat_eq : r.latest (l ++ (pre ++ [evE])) = r.latest (l ++ pre) := by
          rw [← List.append_assoc, IpLayerTop.latest_append, ev_latest_none_v6 _ (by rw [htmE_eq, htn]), Nat.max_zero]
        rw [hlat_eq, hnw]
        refine ⟨hlatPre_le, ?_⟩
        rcases hsyncPre with ⟨hag0, hlat0⟩ | h1t
        · have hag' : q'.aged = q0.aged := by
            have := IpLayerRuns.step_aged_at (t := q0.aged) hstep (Or.inl htn)
            rcases this with h | h <;> exact h
          exact Or.inl ⟨by rw [hag', hag0], hlat0⟩
        · exact Or.inr h1t
      · have hle1 : r.latest (l ++ pre) ≤ t := ipEvolved_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
        refine ⟨?_, Or.inr hnw⟩
        rw [← List.append_assoc, IpLayerTop.latest_append, ev_latest_some_v6 _ t (by rw [htmE_eq, hts]), hnw]; omega
    rcases hres with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv', hinv6'⟩ | ⟨rfl, hnow_t, hup, ⟨hhd⟩⟩
    · -- Outcome 1: `a = .Done`
      have hupE : ipEvolvedUp c₀ evE = [] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hup
      have hkept1a : Kept r RfcFormIpReading.ipReading ((l ++ pre) ++ [evE])
          (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) :=
        ipEvolved_kept_snoc (runs_init_of_ctor6 hrun1a) hkeptPre
          (by rw [hbelE]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev])
          (by rw [habvE]; simp [tookAbove, answer]) (by rw [hupE]; exact .nil) (by rw [hdwnE]; exact .nil)
      rcases hdone with ⟨hinv', hinv6'⟩ | ⟨ag, qa, ev2, sg6_2, q2, hnow_t, hag, hsil⟩
      · obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipEvolved_close_le (s' := s') (st' := { st0 with q := q' })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv' hinv6'
          (by simpa [List.append_assoc] using hkept1a) hlat1_le.1 hAt1 hlat1_le.2
        exact ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
      · -- `AgedRun6` + `SilentStep6Evolved`
        have hhc1 : ({ st0 with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
          have := Whole.step_six hstep; simpa [IpEvolvedState.hostConfig, IpEvolvedState.hosts, Whole.Hosts.now, this] using hhc0
        have hnrAg : ∀ e ∈ ag, ¬ e.Reconfig := fun e he =>
          Whole.not_reconfig_of_below_nil (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (hag.silent e he).1
        have hrunAg := ipEvolved_runs_append6 hrun1a (runs_normal_of_whole hhc1 hnrAg hag.runs)
        have hhcAg : ({ st0 with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
          have h6 : qa.six = q'.six := by
            have := hag.runs; clear * - this; induction this with
            | nil h0 => subst h0; rfl | snoc _ hst ih => exact (Whole.step_six hst).trans ih
          simpa [IpEvolvedState.hostConfig, IpEvolvedState.hosts, Whole.Hosts.now, h6] using hhc1
        let ev2E : IpEvolvedEv := match (generalizing := false) sg6_2 with | none => .normal ev2 | some _ => .routed ev2 t none sg6_2
        have hev2_form : ev2E = .normal ev2 ∨ ∃ t' s4' s6', ev2E = .routed ev2 t' s4' s6' := by
          cases sg6_2 with | none => exact Or.inl rfl | some gw => exact Or.inr ⟨t, none, some gw, rfl⟩
        have hstep2E : IpEvolvedStep c₀ { st0 with q := qa } ev2E { st0 with q := q2 } := by
          cases hsg2 : sg6_2 with
          | none =>
            dsimp only [ev2E]; rw [hsg2]
            refine ⟨q2, (Whole.hostStep_iff hsil.not_reconfig).2 ?_, rfl⟩
            change Whole.Step ({ st0 with q := qa }.hostConfig c₀) ipChoices qa ev2 q2
            rw [hhcAg]; simpa [hsg2, hostConfigWithStatic] using hsil.step
          | some gw =>
            dsimp only [ev2E]; rw [hsg2]
            have htm2 : (Whole.whole (hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) ipChoices).time ev2 = some t := by
              change ipEvolvedTime c₀ (.normal ev2) = some t
              rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]
              exact hsil.time_if_routed (by rw [hsg2]; simp)
            refine ⟨hsil.not_reconfig, Or.inr htm2, (fun _ hc => by cases hc), fun gw' hgw' => ?_, q2, ?_, rfl⟩
            · rw [atSt.routes6Eq]; exact hsil.route_ok gw' (by rw [hsg2]; exact hgw')
            · rw [hhcAg]; simpa [hsg2] using hsil.step
        have hrun2a := Machines.Rfc.Runs.snoc hrunAg hstep2E
        let suf := pre ++ ([evE] ++ ag.map .normal ++ [ev2E])
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ suf) { st0 with q := q2 } := by
          simpa [suf, List.append_assoc] using hrun2a
        have hbel2 : ipEvolvedBelow c₀ ev2E = [] := by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.below
        have habv2 : ipEvolvedAbove c₀ ev2E = [] := by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.above
        have hup2 : ipEvolvedUp c₀ ev2E = [] := by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.up
        have hdwn2 : ipEvolvedDown c₀ ev2E = [] := by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.down
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ suf) (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) := by
          have hB_ag : (ag.map IpEvolvedEv.normal).flatMap (ipEvolvedBelow c₀) = [] := List.flatMap_eq_nil_iff.mpr fun e he => by
            obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp he; rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)]; exact (hag.silent ew hew).1
          have hA_ag : (ag.map IpEvolvedEv.normal).flatMap (ipEvolvedAbove c₀) = [] := List.flatMap_eq_nil_iff.mpr fun e he => by
            obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp he; rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)]; exact (hag.silent ew hew).2.1
          have hU_ag : (ag.map IpEvolvedEv.normal).flatMap (ipEvolvedUp c₀) = [] := List.flatMap_eq_nil_iff.mpr fun e he => by
            obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp he; rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)]; exact (hag.silent ew hew).2.2.1
          have hD_ag : (ag.map IpEvolvedEv.normal).flatMap (ipEvolvedDown c₀) = [] := List.flatMap_eq_nil_iff.mpr fun e he => by
            obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp he; rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)]; exact (hag.silent ew hew).2.2.2.1
          have hkeptAg := kept_evolved_append (xs := []) (runs_init_of_ctor6 hrunAg) hkept1a
            (by simpa [tookBelow] using hB_ag) (by simpa [tookAbove] using hA_ag) (by simp [ups, hU_ag]) (by simp [downs, hD_ag])
          have hkept2' := ipEvolved_kept_snoc (xs := []) (runs_init_of_ctor6 hrun2a) (by simpa using hkeptAg)
            (by simpa [tookBelow] using hbel2) (by simpa [tookAbove] using habv2) (by simp [ups, hup2]) (by simp [downs, hdwn2])
          simpa [suf, List.append_assoc] using hkept2'
        have hAt2 : r.At t suf := by
          intro x hx tx htx; simp only [suf, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | (rfl | hx) | rfl
          · exact hAtPre x hx tx htx
          · exact hAt1 evE (by simp) tx htx
          · obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp hx
            change ipEvolvedTime c₀ (.normal ew) = some tx at htx
            rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl), (hag.silent ew hew).2.2.2.2] at htx
            injection htx with htx; exact htx.symm
          · have htm2e : ipEvolvedTime c₀ ev2E = (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).time ev2 :=
              ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form
            change ipEvolvedTime c₀ ev2E = some tx at htx; rw [htm2e] at htx
            rcases hsil.time with htn | hts
            · rw [htn] at htx; cases htx
            · rw [hts] at htx; injection htx with htx; exact htx.symm
        have hlat2_le : r.latest (l ++ suf) ≤ s'.host.now.val := by
          rw [hnow_t]; exact ipEvolved_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAt2
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipEvolved_close_le (s' := s') (st' := { st0 with q := q2 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun2 hsil.inv hsil.table hkept2 hlat2_le hAt2 (Or.inr hnow_t)
        exact ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · -- Outcome 2: `a = .Up u`
      have hupE : ipEvolvedUp c₀ evE = [u'] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hup
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evE]))
          (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) := by
        rw [← List.append_assoc]
        exact ipEvolved_kept_snoc (runs_init_of_ctor6 hrun1a) hkeptPre
          (by rw [hbelE]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev])
          (by rw [habvE]; simp [tookAbove, answer])
          (by rw [hupE]; exact .cons (readUp6_to_reading u u' hru) .nil)
          (by rw [hdwnE]; exact .nil)
      obtain ⟨es', st'', atSt', hAt', hOn', hG4, hG6⟩ := ipEvolved_close_le (s' := s') (st' := { st0 with q := q' })
        atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv' hinv6' hkept1 hlat1_le.1 hAt1 hlat1_le.2
      have hupward : ∃ up, u = .Upward up := by cases hu : u with | Upward up => exact ⟨up, rfl⟩ | ProbeDue _ _ => rw [hu] at hru; exact False.elim hru
      have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s'.host.now.val := by
        intro pr er hu; rw [hu] at hru
        rcases htm with ⟨htn, _⟩ | ⟨_, hnw⟩
        · exfalso
          cases u' with
          | upward up' =>
            cases up' with
            | error _ _ =>
              cases ev with
              | recv6 _ _ out0 =>
                simp only [Whole.whole, Machines.Rfc.ofSteps] at hup
                cases out0 with
                | none | transport _ _ => cases hup
                | error _ _ =>
                  rcases hstep.1 with ⟨hrec, _⟩ | ⟨_, hc, _⟩
                  · exact hrec
                  · cases hc
              | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | reject6 _ _ _ _ _ | evictReasm6 _ _ _ _ _ _ => cases htn
              | _ => exact absurd hbel (by simp [Whole.whole, Machines.Rfc.ofSteps])
            | _ => exact False.elim hru
          | _ => exact False.elim hru
        · rw [hnw, hclk]; exact Nat.le_max_left _ _
      refine ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), fun x hx why hbu => ?_⟩
      injection hx with hx; subst hx
      exact ipEvolvedRel_refused_v6 now u atSt'
        (fun pr dg hu => by obtain ⟨_, _, hacc, hlim⟩ := htr pr dg hu; exact ⟨⟨pr.val, hacc.choose, by rw [hG4, hG6]; exact hacc.choose_spec⟩, hlim⟩)
        herr_now hupward why hbu
    · -- Outcome 3: `a = .Held`
      have hupE : ipEvolvedUp c₀ evE = [] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hup
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evE])) (h ++ [.below (.Packet (.Ipv6 p mc))]) := by
        rw [← List.append_assoc]
        exact ipEvolved_kept_snoc (runs_init_of_ctor6 hrun1a) hkeptPre
          (by rw [hbelE]; simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev])
          (by rw [habvE]; simp [tookAbove]) (by rw [hupE]; exact .nil) (by rw [hdwnE]; exact .nil)
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [evE])) := by
        rw [← List.append_assoc, IpLayerTop.latest_append]
        rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
        · exfalso
          have hh0 := hinv1.heldNone; have hh1 := hhd.heldEq
          cases ev with
          | recv6 _ _ _ =>
            have hq_eq : q' = q0 := hstep.2
            have : q0.held = some hhd.k := by rw [← hq_eq]; exact hh1
            rw [hh0] at this; cases this
          | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | reject6 _ _ _ _ _ | evictReasm6 _ _ _ _ _ _ => cases htn
          | _ => exact absurd hbel (by simp [Whole.whole, Machines.Rfc.ofSteps])
        · rw [ev_latest_some_v6 _ t (by rw [htmE_eq, hts]), hnow_t]
          have hle1 : r.latest (l ++ pre) ≤ t := ipEvolved_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
          omega
      let qRel : Whole.State := { q' with reasm := q'.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none }
      obtain ⟨evC, hstepC, hbelC, habvC, htmC⟩ : ∃ evC : Whole.Ev,
          Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q' evC qRel ∧
          ipEvolvedBelow c₀ (.normal evC) = [] ∧ ipEvolvedAbove c₀ (.normal evC) = [] ∧
          (ipEvolvedTime c₀ (.normal evC) = none ∨ ipEvolvedTime c₀ (.normal evC) = some t) := by
        rcases hhd.outcome with ⟨pr, rec6, hrecv, hno58, _, _⟩ | ⟨pos, out, pr, x, hacc58, hrecv, _, hans, _⟩
        · exact ⟨.completeReasm6 hhd.k (wire hhd.unit.val) (castOf hhd.cast != .unicast) (.transport pr rec6),
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV6, hhd.notAbandoned, hhd.notTooLong,
              hhd.finished, hhd.reasmBody, hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hrecv, hno58, by simp [qRel, hhd.heldEq]⟩,
            rfl, rfl, Or.inl rfl⟩
        · exact ⟨.completeReasmIcmp6 t hhd.k (wire hhd.unit.val) (castOf hhd.cast != .unicast) out (.toUpperLayer pr x) [],
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV6, hhd.notAbandoned, hhd.notTooLong,
              hhd.finished, hhd.reasmBody, hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hrecv, pos,
              q'.paths, q'.sent6Frag, hacc58, hans q' t q'.paths q'.sent6 q'.sent6Frag, by simp [qRel, hhd.heldEq]⟩,
            rfl, rfl, Or.inr rfl⟩
      let evD : IpEvolvedEv := .normal evC
      have hhc1 : ({ st0 with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
        have := Whole.step_six hstep; simpa [IpEvolvedState.hostConfig, IpEvolvedState.hosts, Whole.Hosts.now, this] using hhc0
      have hnrC : ¬ evC.Reconfig := Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hbelC
      have hrunD : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ((pre ++ [evE]) ++ [evD])) { st0 with q := qRel } := by
        rw [← List.append_assoc]
        exact .snoc (runs_init_of_ctor6 hrun1) ⟨qRel, (Whole.hostStep_iff hnrC).2 (by change Whole.Step ({ st0 with q := q' }.hostConfig c₀) _ _ _ _; rw [hhc1]; exact hstepC), rfl⟩
      obtain ⟨r', hrel_post⟩ := reasm_release_spec mem hhd.rCfg s'.reasm
        (q'.reasm.filter (fun e => decide (e.1 ≠ hhd.k))) hhd.idx hhd.k hhd.heldInv
      have hinvRel := hhd.inv_on_free r' hrel_post.inv hrel_post.count_eq hrel_post.data_max_eq hrel_post.holding_count
      have howedRel : ∀ f ∈ qRel.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 := fun f hf => by
        rw [← hmtu0]; exact hinvRel.owedWire f hf
      have hAtEvD : r.At t [evD] := fun x hx tx htx => by
        have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; change ipEvolvedTime c₀ evD = some tx at htx
        rcases htmC with htn | hts
        · rw [htn] at htx; cases htx
        · rw [hts] at htx; injection htx with htx; exact htx.symm
      have hAtD : r.At t ((pre ++ [evE]) ++ [evD]) := by
        intro x hx tx htx; rcases List.mem_append.mp hx with hx | hx
        · exact hAt1 x hx tx htx
        · exact hAtEvD x hx tx htx
      have hOn1 : OnTime r l (pre ++ [evE]) t t :=
        ipEvolved_onTime_of_own_drop (evD := evD) ⟨hbelC, habvC⟩ hAtEvD
          (ipEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hrunD rfl howedRel hAtD)
      refine ⟨pre ++ [evE], (fun h0 => absurd rfl h0), hAt1, hOn1, fun _ => ?_, (fun _ h0 => by cases h0)⟩
      exact ipEvolvedRel_heldThen_v6 (st := { st0 with q := q' }) now atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
        hrun1 hkept1 hnow1 (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd

end EvolvedArriveV6

#print axioms ipEvolved_close_le
#print axioms ipEvolvedAt_arrive_v6

end StackGlue.Poll
