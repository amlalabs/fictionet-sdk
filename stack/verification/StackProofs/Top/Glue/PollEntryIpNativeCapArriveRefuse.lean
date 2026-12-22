import StackProofs.Top.Glue.PollEntryIpNativeCapPrepare
import StackProofs.Top.Glue.PollEntryIpNativeCapNotices
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRefuse
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedNotices

/-!
Capacity-aware refusal (`refused_v4`, `refused_v6`) and non-reconfiguring link
notices (`Failure`, `Unreachable`) over `IpNativeCapEvolvedRel` and
`ipNativeEvolvedRfc`, preserving `host.six` across every transition.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section CapArriveRefuse

variable {R MB : Usize}

private theorem cap_forall₂_append {α β : Type} {P : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ P a₁ b₁) (h₂ : List.Forall₂ P a₂ b₂) :
    List.Forall₂ P (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

theorem ipNativeCap_kept_snoc
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {l : List IpEvolvedEv} {h xs : List IpEv} {ev : IpEvolvedEv} {st' : IpEvolvedState}
    (hrun : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st')
    (hkept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hbel : tookBelow RfcFormIpReading.ipReading h xs = ipEvolvedBelow c₀ ev)
    (habv : tookAbove RfcFormIpReading.ipReading h xs = ipEvolvedAbove c₀ ev)
    (hup : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (ipEvolvedUp c₀ ev))
    (hdwn : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (ipEvolvedDown c₀ ev)) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ [ev]) (h ++ xs) := by
  refine ⟨⟨_, hrun⟩, ?_, ?_, ?_, ?_⟩
  · simpa [tookBelow_append, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hbel] using
      congrArg (· ++ ipEvolvedBelow c₀ ev) hkept.below
  · simpa [tookAbove_append, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, habv] using
      congrArg (· ++ ipEvolvedAbove c₀ ev) hkept.above
  · simpa [Machines.Rfc.madeUp, ups_append, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append] using
      cap_forall₂_append hkept.up hup
  · simpa [Machines.Rfc.madeDown, downs_append, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append] using
      cap_forall₂_append hkept.down hdwn

/-- Close an intermediate capacity-aware state into `IpNativeCapEvolvedAt` plus
`r.At` and `OnTime`, appending a single silent `.normal (.age ...)` step when
the native clock moved ahead of `q.aged`. -/
theorem ipNativeCap_close_le
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s' : StackDriven.IpState R MB} {l es : List IpEvolvedEv} {h xs : List IpEv}
    {st0 st' : IpEvolvedState} {t : Nat}
    (hrun0 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hcfgBase : c = { st'.settings c₀ with gateway4 := st'.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st'.addrs4 = e4) (hroutes4 : st'.routes4 = r4) (hroutes6 : st'.routes6 = r6)
    (hruns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ es) st')
    (hinv' : IpNativeCapInv c e4 e6 r4 r6 st'.groups4 st'.groups6 s' st'.q)
    (hinv6' : ReasmV6Inv (hostOf c e4 e6 st'.groups4 st'.groups6) st'.q.reasm)
    (hkept' : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
    (hnow_le : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ s'.host.now.val)
    (hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (hsync : (st'.q.aged = s'.host.now.val ∧ s'.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = t) :
    ∃ es' st'',
      IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es') (h ++ xs) st'' ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es' ∧
      Machines.Calls.OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es' t t ∧
      st''.groups4 = st'.groups4 ∧ st''.groups6 = st'.groups6 := by
  have hMtu : c.mtu = c₀.mtu := by rw [hcfgBase]
  have hrunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hruns'
  rcases hsync with ⟨haged, hnow_eq⟩ | hnow_t
  · exact ⟨es, st', {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6
      runs := hruns', inv := hinv', v6_entries := hinv6', kept := hkept'
      now_eq := hnow_eq, aged := haged }, hAt,
      ipNativeEvolved_onTime_of_runs hrun0 hsound0 hrunInit' hinv'.shadowInv.heldNone
        (fun f hf => by rw [← hMtu]; exact hinv'.shadowInv.owedWire f hf) hAt, rfl, rfl⟩
  · obtain ⟨k4, k6, qaSh, hStepSh, hInvQaSh, hShape⟩ :=
      hinv'.shadowInv.age_step s'.host.now.val hinv'.shadowInv.agedLe le_rfl
    obtain ⟨hQaSix, hStep⟩ := wholeStep_lift_six hStepSh st'.q.six
    let qa : Whole.State := { qaSh with six := st'.q.six }
    have hhc : st'.hostConfig c₀ = hostOf c e4 e6 st'.groups4 st'.groups6 := by
      have hSh := hostsOfConfig_now (e4 := e4) (g4 := st'.groups4) (g6 := st'.groups6) (six₀ := st'.q.six)
        hcfgBase hinv'.shadowInv.six (hinv'.shadowInv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) hinv'.shadowInv.loopback hinv'.shadowInv.timeout4
      have hHeld : st'.q.six.held = (shadowQSixOf e6 s'.host.six).held := hinv'.six.held
      have hDef : st'.q.six.defaultRouter = (shadowQSixOf e6 s'.host.six).defaultRouter := by
        unfold Whole.Six.defaultRouter shadowQSixOf; rw [hinv'.six.gateway, hinv'.six.router]
      unfold Whole.Hosts.now at hSh; unfold IpEvolvedState.hostConfig IpEvolvedState.hosts Whole.Hosts.now
      rw [haddrs4, hHeld, hDef]; exact hSh
    let evA : IpEvolvedEv := .normal (.age s'.host.now.val k4 k6)
    have hrunsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
        (l ++ (es ++ [evA])) { st' with q := qa } := by
      rw [← List.append_assoc]
      exact .snoc hruns' ⟨id, qa, (Whole.hostStep_iff (by intro hr; cases hr)).2 (by
        change Whole.Step (st'.hostConfig c₀) ipChoices st'.q (.age s'.host.now.val k4 k6) qa
        rw [hhc]; exact hStep), rfl⟩
    have hrunInitA : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (es ++ [evA])) { st' with q := qa } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunsA
    have hAtA : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t (es ++ [evA]) := by
      intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hAt x hx tx htx
      · change some s'.host.now.val = some tx at htx; injection htx with htx; omega
    have hkeptA : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
        (l ++ (es ++ [evA])) (h ++ xs) := by
      rw [← List.append_assoc] at hrunInitA ⊢
      exact ⟨⟨_, hrunInitA⟩,
        by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedBelow, evA, Whole.whole] using hkept'.below,
        by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedAbove, evA, Whole.whole] using hkept'.above,
        by simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedUp, evA, Whole.whole] using hkept'.up,
        by simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedDown, evA, Whole.whole] using hkept'.down⟩
    have hnowA : s'.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ (es ++ [evA])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append,
        latest_singleton_some (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) evA s'.host.now.val rfl]; omega
    have hInvQaCap : IpNativeCapInv c e4 e6 r4 r6 st'.groups4 st'.groups6 s' qa :=
      hinv'.of_shadowStep rfl rfl hQaSix hInvQaSh
    exact ⟨es ++ [evA], { st' with q := qa }, {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6
      runs := hrunsA, inv := hInvQaCap
      v6_entries := by change ReasmV6Inv _ qaSh.reasm; rw [hShape]; exact hinv6'
      kept := hkeptA, now_eq := hnowA, aged := by change qaSh.aged = _; rw [hShape] },
      hAtA, ipNativeEvolved_onTime_of_runs hrun0 hsound0 hrunInitA hInvQaSh.heldNone
        (fun f hf => by rw [← hMtu]; exact hInvQaSh.owedWire f hf) hAtA, rfl, rfl⟩

/-- Transport refusal for IPv4 upward records on `IpNativeCapEvolvedAt` for
`576 ≤ c₀.mtu.val`, preserving `s''.host.six = s.host.six`. -/
theorem ipNativeCapEvolvedRel_refused_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (h576 : 576 ≤ c₀.mtu.val)
    (u : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s'' es', (ipTakes R MB).refused s now why = ok s'' ∧
      s''.host.six = s.host.six ∧
      IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es' ∧
      Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
  intro r
  let mem := ipMem R MB
  have h576c : 576 ≤ c.mtu.val := by rw [atSt.cfgBase]; exact h576
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  have htrans : ∀ (d : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused)
      (why' : fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))),
      refusal_of why' = ok (some (d, which)) →
      tookAbove RfcFormIpReading.ipReading h [.above (.refusal why')] =
        [.handBack (wire d.packet.val) (castOf d.link) (match which with | .Protocol => .noTransport | .Port => .noPort)] →
      0 < d.packet.length → byteAt (wire d.packet.val) 0 / 16 = 4 →
      ∃ s'' es', (ipTakes R MB).refused s now why' = ok s'' ∧
        s''.host.six = s.host.six ∧
        IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why')]) ∧
        r.At (r.clock l now) es' ∧
        Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
    intro d which why' href_why habv_eq hpos hv4
    obtain ⟨eff, h_tick, htp⟩ := host_tick_val mem (withShadowSix s e6).host now
    have heff_val : eff.val = r.clock l now := by rw [htp.eff_val, hclk, Nat.max_comm]; rfl
    have hht := htp.host_eq; subst hht
    have hNowMax : s.host.now.val < U64.max := atSt.inv.shadowInv.nowBelowMax
    have hinv_t : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6
        { withShadowSix s e6 with host := { (withShadowSix s e6).host with now := eff } }
        (withShadowQSix st.q s.host.six e6) :=
      (atSt.inv.shadowInv.with_now (by rw [heff_val, hclk]; exact le_max_right _ _)
        (by rw [heff_val, hclk]; omega)).toEvolved (Or.inl h576c)
    obtain ⟨b0, ver, hempty, hb0, hver, hverv⟩ := ip_refused_version_ev d.packet hpos
    have hver_ne6 : ver ≠ 6#u8 := fun h6 => by have : (6#u8).val = 6 := rfl; rw [h6, this] at hverv; omega
    obtain ⟨hSh', owe, href⟩ := v4_refused_evolved (plain4 := plain4) hinv_t eff d.link d.packet which
    have hrfSh : (ipTakes R MB).refused (withShadowSix s e6) now why' = ok { withShadowSix s e6 with host := hSh' } :=
      ip_refused_step_ev (withShadowSix s e6) now eff _ hSh' why' d which b0 ver href_why htp.run hempty hb0 hver
        (by simp only [hver_ne6, ↓reduceIte, href.run])
    obtain ⟨s'', hrfReal, hSix'', hLim'', hShEq''⟩ :=
      sixLim_transport_state (f := fun s0 => (ipTakes R MB).refused s0 now why')
        (fun s0 x lim => ip_takes_refused_sixLim mem s0 now why' x lim) hrfSh
    let ev' : Whole.Ev := .handBack4 (r.clock l now) (wire d.packet.val) (castOf d.link)
      (match (generalizing := false) which with | .Protocol => .noTransport | .Port => .noPort) owe
    have hstepSh : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices (withShadowQSix st.q s.host.six e6) ev'
        { withShadowQSix st.q s.host.six e6 with owed := (withShadowQSix st.q s.host.six e6).owed ++ owe } := by
      cases which <;> simpa [ev', heff_val] using href.step
    obtain ⟨_, hstep⟩ := wholeStep_lift_six hstepSh st.q.six
    let q' : Whole.State := { st.q with owed := st.q.owed ++ owe }
    have hrun' := atSt.snoc_normal (q' := q') hstep (by intro hr; cases hr)
    have hrunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev']) { st with q := q' } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun'
    have hkept' := ipNativeCap_kept_snoc (xs := [.above (.refusal why')]) hrunInit' atSt.kept rfl
      (by rw [habv_eq]; simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev']) .nil .nil
    have hAt : r.At (r.clock l now) [.normal ev'] := by
      intro x hx tx htx; simp at hx; subst hx; change some (r.clock l now) = some tx at htx; injection htx with htx; exact htx.symm
    have hs''Now : s''.host.now.val = r.clock l now := by
      have h1 : (withShadowSix s'' e6).host.now = hSh'.now := congrArg (fun u => u.host.now) hShEq''
      change (withShadowSix s'' e6).host.now.val = _; rw [h1, href.now_kept]; exact heff_val
    have hnow_le : r.latest (l ++ [.normal ev']) ≤ s''.host.now.val := by
      rw [IpLayerTop.latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← atSt.now_eq, hs''Now, hclk]; omega
    have hInvCap' : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 s'' q' :=
      atSt.inv.of_shadowStep hSix'' hLim'' rfl (hShEq''.symm ▸ href.inv.toNative)
    obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (st' := { st with q := q' }) atSt.runsInit
      (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
      atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun' hInvCap' atSt.v6_entries hkept'
      hnow_le hAt (Or.inr hs''Now)
    exact ⟨s'', es', hrfReal, hSix'', ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
      let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
      have hrun' := atSt.snoc_normal (q' := st.q) (ev := ev') rfl (by intro hr; cases hr)
      have hrunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev']) st :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun'
      have hkept' := ipNativeCap_kept_snoc (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))])
        hrunInit' atSt.kept rfl
        (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev', Machines.Calls.tookAbove, RfcFormIpReading.ipReading])
        .nil .nil
      have hAt : r.At (r.clock l now) [.normal ev'] := by
        intro x hx tx htx; simp at hx; subst hx; cases htx
      have hnow' : s.host.now.val = r.latest (l ++ [.normal ev']) := by
        rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le atSt.runsInit
        (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun' atSt.inv atSt.v6_entries hkept'
        (le_of_eq hnow'.symm) hAt (Or.inl ⟨atSt.aged, hnow'⟩)
      exact ⟨s, es', by
        change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused mem s now _ = _
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        simp [refusal_of], rfl, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
    | Transport pr d =>
      obtain ⟨hpos, hv4⟩ := htr pr d rfl
      exact htrans d .Protocol (.Neither (.Upward (.Transport pr d))) rfl
        (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) hpos hv4
  · obtain ⟨hpos, hv4⟩ := htr pr d rfl
    exact htrans d .Port (.Refused ⟨d⟩) rfl
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) hpos hv4

/-- Transport refusal for IPv6 upward records on `IpNativeCapEvolvedAt` for
`576 ≤ c₀.mtu.val`, preserving `s''.host.six = s.host.six`. -/
theorem ipNativeCapEvolvedRel_refused_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (h576 : 576 ≤ c₀.mtu.val)
    (u : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) →
      (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire d.packet.val) pr0 pos0) ∧ limit6 (wire d.packet.val) ≤ U32.max)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s'' es', (ipTakes R MB).refused s now why = ok s'' ∧
      s''.host.six = s.host.six ∧
      IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es' ∧
      Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
  intro r
  let mem := ipMem R MB
  have h576c : 576 ≤ c.mtu.val := by rw [atSt.cfgBase]; exact h576
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  have htrans : ∀ (d : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused)
      (why' : fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))),
      refusal_of why' = ok (some (d, which)) →
      tookAbove RfcFormIpReading.ipReading h [.above (.refusal why')] =
        [.handBack (wire d.packet.val) (castOf d.link) (match which with | .Protocol => .noTransport | .Port => .noPort)] →
      (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire d.packet.val) pr0 pos0) →
      limit6 (wire d.packet.val) ≤ U32.max →
      ∃ s'' es', (ipTakes R MB).refused s now why' = ok s'' ∧
        s''.host.six = s.host.six ∧
        IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why')]) ∧
        r.At (r.clock l now) es' ∧
        Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
    intro d which why' href_why habv_eq hacc0 hlim32
    obtain ⟨pr0, pos0, ha0⟩ := hacc0
    have hpos : 0 < d.packet.length := by
      have h40 := ha0.1.1; have hwl : (wire d.packet.val).length = d.packet.length := wire_length d.packet.val; omega
    have hv6 : byteAt (wire d.packet.val) 0 / 16 = 6 := ha0.1.2.1
    obtain ⟨eff, h_tick, htp⟩ := host_tick_val mem (withShadowSix s e6).host now
    have heff_val : eff.val = r.clock l now := by rw [htp.eff_val, hclk, Nat.max_comm]; rfl
    have hht := htp.host_eq; subst hht
    have hNowMax : s.host.now.val < U64.max := atSt.inv.shadowInv.nowBelowMax
    have hinv_t : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6
        { withShadowSix s e6 with host := { (withShadowSix s e6).host with now := eff } }
        (withShadowQSix st.q s.host.six e6) :=
      (atSt.inv.shadowInv.with_now (by rw [heff_val, hclk]; exact le_max_right _ _)
        (by rw [heff_val, hclk]; omega)).toEvolved (Or.inl h576c)
    obtain ⟨b0, ver, hempty, hb0, hver, hverv⟩ := ip_refused_version_ev d.packet hpos
    have hver6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hverv, hv6]; rfl)
    obtain ⟨hSh', owe, sg6, qSh', href⟩ := v6_refused_evolved
      { withShadowSix s e6 with host := { (withShadowSix s e6).host with now := eff } }
      (withShadowQSix st.q s.host.six e6) eff d.link d.packet which hinv_t rfl ⟨pr0, pos0, ha0⟩ hlim32
    have hrfSh : (ipTakes R MB).refused (withShadowSix s e6) now why' = ok { withShadowSix s e6 with host := hSh' } :=
      ip_refused_step_ev (withShadowSix s e6) now eff _ hSh' why' d which b0 ver href_why htp.run hempty hb0 hver
        (by simp only [hver6, ↓reduceIte, href.refused_ok])
    obtain ⟨s'', hrfReal, hSix'', hLim'', hShEq''⟩ :=
      sixLim_transport_state (f := fun s0 => (ipTakes R MB).refused s0 now why')
        (fun s0 x lim => ip_takes_refused_sixLim mem s0 now why' x lim) hrfSh
    let wEv : Whole.Ev := .handBack6 (r.clock l now) (wire d.packet.val) (castOf d.link)
      (match (generalizing := false) which with | .Protocol => .noTransport | .Port => .noPort) owe
    let evE : IpEvolvedEv := .routed wEv (r.clock l now) none sg6
    have hstepSh : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) none sg6) ipChoices
        (withShadowQSix st.q s.host.six e6) wEv qSh' := by
      cases which <;> simpa [wEv, heff_val] using href.step
    obtain ⟨hq'Six, hstep⟩ := wholeStep_lift_six hstepSh st.q.six
    let q' : Whole.State := { qSh' with six := st.q.six }
    have hstep_ev : IpNativeEvolvedStep c₀ st evE { st with q := q' } := by
      refine ⟨by simp [wEv, Whole.Ev.SetsHost], by simp [wEv, Whole.Ev.Reconfig], Or.inr rfl, (fun _ h => by cases h), ?_, q', ?_, rfl⟩
      · intro gw hgw; rw [← heff_val, atSt.routes6Eq]; exact href.route_ok gw hgw
      · rw [atSt.hostConfig_eq]; exact hstep
    have hrun' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
        (l ++ [evE]) { st with q := q' } := .snoc atSt.runs hstep_ev
    have hrunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evE]) { st with q := q' } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun'
    have hkept' := ipNativeCap_kept_snoc (xs := [.above (.refusal why')]) hrunInit' atSt.kept rfl
      (by rw [habv_eq]; simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evE, wEv]) .nil .nil
    have hAt : r.At (r.clock l now) [evE] := by
      intro x hx tx htx; simp at hx; subst hx; change some (r.clock l now) = some tx at htx; injection htx with htx; exact htx.symm
    have hs''Now : s''.host.now.val = r.clock l now := by
      have h1 : (withShadowSix s'' e6).host.now = hSh'.now := congrArg (fun u => u.host.now) hShEq''
      change (withShadowSix s'' e6).host.now.val = _; rw [h1, href.core.now_eq]; exact heff_val
    have hnow_le : r.latest (l ++ [evE]) ≤ s''.host.now.val := by
      rw [IpLayerTop.latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← atSt.now_eq, hs''Now, hclk]; omega
    have hInvCap' : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 s'' q' :=
      atSt.inv.of_shadowStep hSix'' hLim'' hq'Six (hShEq''.symm ▸ href.inv.toNative)
    obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (st' := { st with q := q' }) atSt.runsInit
      (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
      atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun' hInvCap'
      (by change ReasmV6Inv _ qSh'.reasm; rw [href.reasm_eq]; exact atSt.v6_entries)
      hkept' hnow_le hAt (Or.inr hs''Now)
    exact ⟨s'', es', hrfReal, hSix'', ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
      let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
      have hrun' := atSt.snoc_normal (q' := st.q) (ev := ev') rfl (by intro hr; cases hr)
      have hrunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev']) st :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun'
      have hkept' := ipNativeCap_kept_snoc (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))])
        hrunInit' atSt.kept rfl
        (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev', Machines.Calls.tookAbove, RfcFormIpReading.ipReading])
        .nil .nil
      have hAt : r.At (r.clock l now) [.normal ev'] := by
        intro x hx tx htx; simp at hx; subst hx; cases htx
      have hnow' : s.host.now.val = r.latest (l ++ [.normal ev']) := by
        rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le atSt.runsInit
        (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun' atSt.inv atSt.v6_entries hkept'
        (le_of_eq hnow'.symm) hAt (Or.inl ⟨atSt.aged, hnow'⟩)
      exact ⟨s, es', by
        change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused mem s now _ = _
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        simp [refusal_of], rfl, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
    | Transport pr d =>
      obtain ⟨hacc0, hlim32⟩ := htr pr d rfl
      exact htrans d .Protocol (.Neither (.Upward (.Transport pr d))) rfl
        (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) hacc0 hlim32
  · obtain ⟨hacc0, hlim32⟩ := htr pr d rfl
    exact htrans d .Port (.Refused ⟨d⟩) rfl
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) hacc0 hlim32

/-- Link failure notice (`ToIp.Packet (.Failure f)`) on `IpNativeCapEvolvedRel`
across the full `68..65535` range, leaving `s` and `s.host.six` unchanged. -/
theorem ipNativeCapEvolvedRel_notice_failure
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (f : fictionet_interface_packets.LinkFailure)
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeCapEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Failure f)) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let f' : StackBoundary.LinkFailure :=
    { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
      source := RfcFormIpReading.ipAddrOf f.source
      destination := RfcFormIpReading.ipAddrOf f.destination
      tos := f.tos.val, nextHop := RfcFormIpReading.ipAddrOf f.next_hop }
  have hRuns' := atSt.snoc_normal (q' := st.q) (ev := .linkFailure f') ⟨st.q.paths, Or.inl rfl, rfl⟩
    (by intro hr; cases hr)
  have hRunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal (.linkFailure f')]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hKept' := ipNativeCap_kept_snoc (xs := .below (.Packet (.Failure f)) :: Machines.Calls.answer .Done)
    hRunInit' atSt.kept
    (by simp [ipEvolvedBelow, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, f']; cases f.destination <;> rfl)
    (by simp [ipEvolvedAbove, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
    .nil .nil
  have hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
      [.normal (.linkFailure f')] := by
    intro x hx _ ht'; simp only [List.mem_singleton] at hx; subst hx; cases ht'
  refine ⟨.Done, s, (by
    show (ipTakes R MB).arrive s now (.Packet (.Failure f)) = ok (.Done, s)
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]), trivial, Or.inl ⟨[.normal (.linkFailure f')],
    fun _ => ⟨c, e4, e6, r4, r6, st,
      { atSt with
        runs := hRuns', kept := hKept'
        now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩,
    hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r hm _ => atSt.inv.shadowInv.sound k r hm) hRunInit'
      atSt.inv.shadowInv.heldNone (fun f0 hf0 => by rw [← hMtu]; exact atSt.inv.shadowInv.owedWire f0 hf0) hAt,
    ⟨(fun h => by cases h), (fun _ h => by cases h)⟩⟩⟩

/-- Link unreachable notice (`ToIp.Unreachable u_`) on `IpNativeCapEvolvedRel`
across `68..65535`, preserving `host.six`. -/
theorem ipNativeCapEvolvedRel_notice_unreachable
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (u_ : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeCapEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Unreachable u_) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let mem := ipMem R MB
  obtain ⟨i', hdrop⟩ := IpLayerDropTo.drop_to_spec mem atSt.inv.shadowInv.memLaws s.host.icmp st.q.owed u_.next_hop
    atSt.inv.shadowInv.owed atSt.inv.shadowInv.icmpCountHalf
  let fail' : U64 := match (generalizing := false) u_.next_hop with | .V4 _ => s.failed_v6 | .V6 _ => u_.resolution
  let s1 : StackDriven.IpState R MB := { s with host := { s.host with icmp := i' }, failed_v6 := fail' }
  have hunr : Ip.unreachable mem s u_.next_hop u_.resolution = ok s1 := by
    unfold Ip.unreachable; rw [hdrop.run, bind_ok]
    cases hnh : u_.next_hop <;> simp [s1, fail', hnh, bind_ok]
  let q' : Whole.State := { st.q with owed := st.q.owed.filter (Keep u_.next_hop) }
  have hinv1Sh : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s1 e6) (withShadowQSix q' s1.host.six e6) :=
    { atSt.inv.shadowInv with
      pmax := atSt.inv.shadowInv.pmax.frame rfl rfl rfl
      routeCache := ⟨atSt.inv.shadowInv.routeCache.last4_empty, atSt.inv.shadowInv.routeCache.last6_valid⟩
      owed := hdrop.owes
      icmpCountHalf := by show i'.count.val + i'.count.val ≤ _; rw [hdrop.count_eq]; exact atSt.inv.shadowInv.icmpCountHalf
      icmpSizeMtu := by show c.mtu.val ≤ i'.size.val; rw [hdrop.size_eq]; exact atSt.inv.shadowInv.icmpSizeMtu
      icmpSizeMax := by show i'.size.val ≤ 65535; rw [hdrop.size_eq]; exact atSt.inv.shadowInv.icmpSizeMax
      owedWire := fun f hf => atSt.inv.shadowInv.owedWire f (List.mem_filter.mp hf).1
      ringFrozen := by show st.q.ring = i'.count.val; rw [hdrop.count_eq]; exact atSt.inv.shadowInv.ringFrozen }
  obtain ⟨s'Sh, hlowerSh, hhostSh, hinv'Sh⟩ := hinv1Sh.lower_progress
  have hlp : ∀ (u : StackDriven.IpState R MB) x lim,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem (withSixLimIp u x lim) =
        Std.bind (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem u)
          (fun r => ok (withSixLimIp r x lim)) := by
    intro u x lim
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
    frame_steps
  obtain ⟨s', hlower, hSix', hLim', hShEq'⟩ :=
    sixLim_transport_state (f := Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem)
      hlp hlowerSh
  have hnow' : s'.host.now = s.host.now := by
    have h1 : (withShadowSix s' e6).host = s'Sh.host := congrArg (·.host) hShEq'
    have h2 : s'.host.now = s'Sh.host.now := congrArg (·.now) h1
    rw [h2, hhostSh]; rfl
  have hfil : st.q.owed.filter (Keep u_.next_hop) =
      st.q.owed.filter (fun f => decide (f.nextHop ≠ RfcFormIpReading.ipAddrOf u_.next_hop)) := by
    rw [ipAddrOf_eq]; rfl
  have hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop)) q' :=
    congrArg (fun o => ({ st.q with owed := o } : Whole.State)) hfil
  have hRuns' := atSt.snoc_normal hStep (by intro hr; cases hr)
  have hRunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀
      (l ++ [.normal (.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop))]) { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hKept' := ipNativeCap_kept_snoc (xs := .below (.Unreachable u_) :: Machines.Calls.answer .Done)
    hRunInit' atSt.kept
    (by simp [ipEvolvedBelow, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [ipEvolvedAbove, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
    .nil .nil
  have hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
      [.normal (.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop))] := by
    intro x hx _ ht'; simp only [List.mem_singleton] at hx; subst hx; cases ht'
  have hInvCap' : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' :=
    atSt.inv.of_shadowStep hSix' hLim' rfl (hShEq'.symm ▸ hinv'Sh)
  refine ⟨.Done, s', (by
    show (ipTakes R MB).arrive s now (.Unreachable u_) = ok (.Done, s')
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let s1' ← Ip.unreachable mem s u_.next_hop u_.resolution
               let s2' ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1'
               ok (fictionet_core.layer.Arrival.Done, s2')) = ok (fictionet_core.layer.Arrival.Done, s')
    rw [hunr, bind_ok, hlower, bind_ok]), trivial,
    Or.inl ⟨[.normal (.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop))],
      fun _ => ⟨c, e4, e6, r4, r6, { st with q := q' }, {
        cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
        routes6Eq := atSt.routes6Eq, runs := hRuns', inv := hInvCap', v6_entries := atSt.v6_entries
        kept := hKept'
        now_eq := by rw [hnow', IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
        aged := by change st.q.aged = s'.host.now.val; rw [hnow']; exact atSt.aged }⟩,
      hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r hm _ => atSt.inv.shadowInv.sound k r hm) hRunInit'
        hinv'Sh.heldNone (fun f0 hf0 => by rw [← hMtu]; exact hinv'Sh.owedWire f0 hf0) hAt,
      ⟨(fun h => by cases h), (fun _ h => by cases h)⟩⟩⟩

end CapArriveRefuse

end StackGlue.Poll
