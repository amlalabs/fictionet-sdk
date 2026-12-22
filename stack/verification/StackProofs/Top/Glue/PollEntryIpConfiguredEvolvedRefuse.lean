import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Held
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Refused
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Arrive
import IpLayer.Top.Rfc.IpRefusedV6
import IpLayer.Top.Rfc.HeldThenV6Entries

/-! Unified closing, `refused` (IPv4 and IPv6), and `HeldThen` (IPv4 and IPv6)
lemmas directly on `IpEvolvedRel` against `ipEvolvedRfc` and
`RfcFormIpReading.ipReading`, unconditional across arbitrary live static routes
`r4`/`r6` and retained legacy IPv4 reassemblies / owed frames. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedHeldRefuse

variable {R MB : Usize}

abbrev IpTakesEvolved (R MB : Usize) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    (StackEffect.Tx.ipMem R MB)

/-- Close an evolved run `l ++ es` into `IpEvolvedAt`, `At t es'`, and `OnTime`,
appending a silent `.normal (.age t ...)` step only when `st'.q.aged ≠ s'.host.now.val`. -/
theorem ipEvolved_close
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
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
    (hnow' : s'.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (hAt : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (haged_or : st'.q.aged = s'.host.now.val ∨ s'.host.now.val = t)
    (places : IpPlaces six₀ s' := by ip_places) :
    ∃ es' st'',
      IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es') (h ++ xs) st'' ∧
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es' ∧
      Machines.Calls.OnTime (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) l es' t t := by
  have hMtu : c.mtu = c₀.mtu := by rw [hcfgBase]
  have hrunInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hruns'
  rcases haged_or with haged | hnow_t
  · exact ⟨es, st', {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6, places := places
      runs := hruns', inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnow', aged := haged },
      hAt, ipEvolved_onTime_of_runs hrun0 hsound0 hrunInit' hinv'.heldNone
        (fun f hf => by rw [← hMtu]; exact hinv'.owedWire f hf) hAt⟩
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
    have hrunInitA : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (es ++ [evA])) { st' with q := qa } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunsA
    have hAtA : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t (es ++ [evA]) := by
      intro x hx tx htx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hAt x hx tx htx
      · change some s'.host.now.val = some tx at htx; injection htx with htx; omega
    have hkeptA : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ (es ++ [evA])) (h ++ xs) := by
      rw [← List.append_assoc] at hrunInitA ⊢
      exact ⟨⟨_, hrunInitA⟩,
        by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedBelow, evA, Whole.whole] using hkept'.below,
        by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedAbove, evA, Whole.whole] using hkept'.above,
        by simpa [Machines.Rfc.madeUp, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedUp, evA, Whole.whole] using hkept'.up,
        by simpa [Machines.Rfc.madeDown, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedDown, evA, Whole.whole] using hkept'.down⟩
    have hnowA : s'.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ (es ++ [evA])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, ← hnow', latest_singleton_some _ _ s'.host.now.val rfl]; omega
    exact ⟨es ++ [evA], { st' with q := qa }, {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6, places := places
      runs := hrunsA, inv := hInvQa, v6_entries := by rw [hShape]; exact hinv6'
      kept := hkeptA, now_eq := hnowA, aged := by rw [hShape] },
      hAtA, ipEvolved_onTime_of_runs hrun0 hsound0 hrunInitA hInvQa.heldNone
        (fun f hf => by rw [← hMtu]; exact hInvQa.owedWire f hf) hAtA⟩

/-- `Kept` update helper for a single evolved step appended to `l` and `xs` appended to `h`. -/
theorem ipEvolved_kept_snoc
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l : List IpEvolvedEv} {h xs : List IpEv} {ev : IpEvolvedEv} {st' : IpEvolvedState}
    (hrun' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st')
    (hkept : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hbel : ipEvolvedBelow c₀ ev = tookBelow RfcFormIpReading.ipReading h xs)
    (habv : ipEvolvedAbove c₀ ev = tookAbove RfcFormIpReading.ipReading h xs)
    (hup : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (ipEvolvedUp c₀ ev))
    (hdwn : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (ipEvolvedDown c₀ ev)) :
    Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ [ev]) (h ++ xs) :=
  kept_evolved_append hrun' hkept (by simpa using hbel) (by simpa using habv)
    (by simpa using hup) (by simpa using hdwn)

theorem ip_refused_version_ev (pkt : Slice U8) (hne : 0 < pkt.length) :
    ∃ b0 ver, core.slice.Slice.is_empty pkt = ok false ∧
      Slice.index_usize pkt 0#usize = ok b0 ∧
      (b0 >>> 4#i32) = ok ver ∧
      ver.val = byteAt (wire pkt.val) 0 / 16 := by
  obtain ⟨b0, hb0, hb0v⟩ := slice_idx_ok pkt 0#usize 0 rfl hne
  obtain ⟨ver, hver, hverv⟩ := ok_of_spec (show (b0 >>> 4#i32) ⦃ v => v.val = b0.val / 16 ⦄ by
    step as ⟨v, hv, _⟩; rw [hv, Nat.shiftRight_eq_div_pow])
  have hempty : core.slice.Slice.is_empty pkt = ok false := by
    have hspec := core.slice.Slice.is_empty_spec pkt
    obtain ⟨b, hb, hbiff⟩ := ok_of_spec hspec
    have hbf : b = false := by
      cases b with | false => rfl | true => exfalso; have := hbiff.mp rfl; omega
    rw [hb, hbf]
  refine ⟨b0, ver, hempty, hb0, hver, ?_⟩
  rw [hverv]; unfold byteAt wire
  have h0 : 0 < pkt.val.length := by simpa [Slice.length] using hne
  simp [List.getElem?_eq_getElem h0, hb0v]

theorem ipWire_eq_ev (bs : List U8) : RfcFormIpReading.ipWire bs = wire bs := rfl
theorem ipCastOf_eq_ev (lc : fictionet_interface_packets.LinkCast) :
    RfcFormIpReading.ipCastOf lc = castOf lc := by cases lc <;> rfl

theorem ip_refused_step_ev
    (s : StackDriven.IpState R MB) (now eff : U64)
    (h_tick h' : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused) (b0 ver : U8)
    (href : refusal_of why = ok (some (d, which)))
    (htick : Host.tick (StackEffect.Tx.ipMem R MB) s.host now = ok (eff, h_tick))
    (hempty : core.slice.Slice.is_empty d.packet = ok false)
    (hb0 : Slice.index_usize d.packet 0#usize = ok b0)
    (hver : (b0 >>> 4#i32) = ok ver)
    (hcall : (if ver = 6#u8 then v6.refused (StackEffect.Tx.ipMem R MB) h_tick eff d.link d.packet which
              else v4.refused (StackEffect.Tx.ipMem R MB) h_tick eff d.link d.packet which) = ok h') :
    (IpTakesEvolved R MB).refused s now why = ok { s with host := h' } := by
  have hspec : (IpTakesEvolved R MB).refused s now why ⦃ res => res = { s with host := h' } ⦄ := by
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      (StackEffect.Tx.ipMem R MB) s now why ⦃ res => res = { s with host := h' } ⦄
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
    have hr : refusal_of why ⦃ o => o = some (d, which) ⦄ := by rw [href]; simp
    have ht : Host.tick (StackEffect.Tx.ipMem R MB) s.host now ⦃ p => p = (eff, h_tick) ⦄ := by rw [htick]; simp
    have he : core.slice.Slice.is_empty d.packet ⦃ b => b = false ⦄ := by rw [hempty]; simp
    have hb : Slice.index_usize d.packet 0#usize ⦃ x => x = b0 ⦄ := by rw [hb0]; simp
    have hv : (b0 >>> 4#i32) ⦃ v => v = ver ⦄ := by rw [hver]; simp
    step with hr as ⟨o, ho⟩; subst ho
    step with ht as ⟨now1, h1, h1e, h2e⟩; subst h1e; subst h2e
    step with he as ⟨b, hb_eq⟩; subst hb_eq
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with hb as ⟨i, hi_eq⟩; subst hi_eq
    step with hv as ⟨v, hv_eq⟩; subst hv_eq
    split_ifs at hcall ⊢
    · have hc : v6.refused (StackEffect.Tx.ipMem R MB) h1 now1 d.link d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
    · have hc : v4.refused (StackEffect.Tx.ipMem R MB) h1 now1 d.link d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
  obtain ⟨res, hres, rfl⟩ := ok_of_spec hspec
  exact hres

/-- Unconditional `MeetsRfc` refusal step for any IPv4 record handed up from
`IpEvolvedAt` (works for ANY live static routes `r4`/`r6`). -/
theorem ipEvolvedRel_refused_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (u : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s'' es', (IpTakesEvolved R MB).refused s now why = ok s'' ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es' ∧
      Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
  intro r
  let mem := StackEffect.Tx.ipMem R MB
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
      have hle := herr_now pr e rfl
      let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
      have hrun' := atSt.snoc_normal (q' := st.q) (ev := ev') rfl (by intro hr; cases hr)
      have hrunInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev']) st :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun'
      have hkept' := ipEvolved_kept_snoc (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))])
        hrunInit' atSt.kept rfl
        (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev', Machines.Calls.tookAbove, RfcFormIpReading.ipReading])
        .nil .nil
      have hAt : r.At (r.clock l now) [.normal ev'] := by
        intro x hx tx htx; simp at hx; subst hx; cases htx
      have hnow' : s.host.now.val = r.latest (l ++ [.normal ev']) := by
        rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
      obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun' atSt.inv atSt.v6_entries hkept' hnow' hAt (Or.inl atSt.aged)
      exact ⟨s, es', by
        change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused mem s now _ = _
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        simp [refusal_of],
        ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
    | Transport pr d =>
      obtain ⟨hpos, hv4⟩ := htr pr d rfl
      obtain ⟨eff, h_tick, htp⟩ := host_tick_val mem s.host now
      have heff_val : eff.val = r.clock l now := by rw [htp.eff_val, hclk, Nat.max_comm]
      have hht := htp.host_eq; subst hht
      have hinv_t := atSt.inv.with_now (by rw [heff_val, hclk]; exact le_max_right _ _) (by have := atSt.inv.nowBelowMax; rw [heff_val, hclk]; omega)
      obtain ⟨b0, ver, hempty, hb0, hver, hverv⟩ := ip_refused_version_ev d.packet hpos
      have hver_ne6 : ver ≠ 6#u8 := fun h6 => by have : (6#u8).val = 6 := rfl; rw [h6, this] at hverv; omega
      obtain ⟨h', owe, href⟩ := v4_refused_evolved (plain4 := plain4) hinv_t eff d.link d.packet .Protocol
      have hrf_full := ip_refused_step_ev s now eff _ h' (.Neither (.Upward (.Transport pr d))) d .Protocol b0 ver rfl htp.run hempty hb0 hver
        (by simp only [hver_ne6, ↓reduceIte, href.run])
      let ev' : Whole.Ev := .handBack4 (r.clock l now) (wire d.packet.val) (castOf d.link) .noTransport owe
      have hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev' { st.q with owed := st.q.owed ++ owe } := by
        simpa [ev', heff_val] using href.step
      have hrun' := atSt.snoc_normal hstep (by intro hr; cases hr)
      have hrunInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev']) { st with q := { st.q with owed := st.q.owed ++ owe } } :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun'
      have hkept' := ipEvolved_kept_snoc (xs := [.above (.refusal (.Neither (.Upward (.Transport pr d))))])
        hrunInit' atSt.kept rfl
        (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev', Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        .nil .nil
      have hAt : r.At (r.clock l now) [.normal ev'] := by
        intro x hx tx htx; simp at hx; subst hx; change some (r.clock l now) = some tx at htx; injection htx with htx; exact htx.symm
      have hnow' : h'.now.val = r.latest (l ++ [.normal ev']) := by
        rw [href.now_kept, IpLayerTop.latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← atSt.now_eq, heff_val, hclk]; omega
      obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := { s with host := h' })
        (st' := { st with q := { st.q with owed := st.q.owed ++ owe } })
        atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun' href.inv atSt.v6_entries hkept' hnow' hAt
        (Or.inr (by change h'.now.val = r.clock l now; rw [href.now_kept]; exact heff_val))
      exact ⟨{ s with host := h' }, es', hrf_full, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  · obtain ⟨hpos, hv4⟩ := htr pr d rfl
    obtain ⟨eff, h_tick, htp⟩ := host_tick_val mem s.host now
    have heff_val : eff.val = r.clock l now := by rw [htp.eff_val, hclk, Nat.max_comm]
    have hht := htp.host_eq; subst hht
    have hinv_t := atSt.inv.with_now (by rw [heff_val, hclk]; exact le_max_right _ _) (by have := atSt.inv.nowBelowMax; rw [heff_val, hclk]; omega)
    obtain ⟨b0, ver, hempty, hb0, hver, hverv⟩ := ip_refused_version_ev d.packet hpos
    have hver_ne6 : ver ≠ 6#u8 := fun h6 => by have : (6#u8).val = 6 := rfl; rw [h6, this] at hverv; omega
    obtain ⟨h', owe, href⟩ := v4_refused_evolved (plain4 := plain4) hinv_t eff d.link d.packet .Port
    have hrf_full := ip_refused_step_ev s now eff _ h' (.Refused ⟨d⟩) d .Port b0 ver rfl htp.run hempty hb0 hver
      (by simp only [hver_ne6, ↓reduceIte, href.run])
    let ev' : Whole.Ev := .handBack4 (r.clock l now) (wire d.packet.val) (castOf d.link) .noPort owe
    have hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev' { st.q with owed := st.q.owed ++ owe } := by
      simpa [ev', heff_val] using href.step
    have hrun' := atSt.snoc_normal hstep (by intro hr; cases hr)
    have hrunInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev']) { st with q := { st.q with owed := st.q.owed ++ owe } } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun'
    have hkept' := ipEvolved_kept_snoc (xs := [.above (.refusal (.Refused ⟨d⟩))])
      hrunInit' atSt.kept rfl
      (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev', Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
      .nil .nil
    have hAt : r.At (r.clock l now) [.normal ev'] := by
      intro x hx tx htx; simp at hx; subst hx; change some (r.clock l now) = some tx at htx; injection htx with htx; exact htx.symm
    have hnow' : h'.now.val = r.latest (l ++ [.normal ev']) := by
      rw [href.now_kept, IpLayerTop.latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← atSt.now_eq, heff_val, hclk]; omega
    obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := { s with host := h' })
      (st' := { st with q := { st.q with owed := st.q.owed ++ owe } })
      atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun' href.inv atSt.v6_entries hkept' hnow' hAt
      (Or.inr (by change h'.now.val = r.clock l now; rw [href.now_kept]; exact heff_val))
    exact ⟨{ s with host := h' }, es', hrf_full, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩

/-- Unconditional `MeetsRfc` refusal step for any IPv6 record handed up from
`IpEvolvedAt` (works for ANY live static routes `r4`/`r6`). -/
theorem ipEvolvedRel_refused_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (u : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) →
      (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire d.packet.val) pr0 pos0) ∧ limit6 (wire d.packet.val) ≤ U32.max)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s'' es', (IpTakesEvolved R MB).refused s now why = ok s'' ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es' ∧
      Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
  intro r
  let mem := StackEffect.Tx.ipMem R MB
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  have htrans_v6 : ∀ (d : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused)
      (why' : fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))),
      refusal_of why' = ok (some (d, which)) →
      tookAbove RfcFormIpReading.ipReading h [.above (.refusal why')] =
        [.handBack (wire d.packet.val) (castOf d.link) (match which with | .Protocol => .noTransport | .Port => .noPort)] →
      (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire d.packet.val) pr0 pos0) →
      limit6 (wire d.packet.val) ≤ U32.max →
      ∃ s'' es', (IpTakesEvolved R MB).refused s now why' = ok s'' ∧
        IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why')]) ∧
        r.At (r.clock l now) es' ∧
        Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
    intro d which why' href_why habv_eq hacc0 hlim32
    obtain ⟨pr0, pos0, ha0⟩ := hacc0
    have hpos : 0 < d.packet.length := by
      have h40 := ha0.1.1; have hwl : (wire d.packet.val).length = d.packet.length := wire_length d.packet.val; omega
    have hv6 : byteAt (wire d.packet.val) 0 / 16 = 6 := ha0.1.2.1
    obtain ⟨eff, h_tick, htp⟩ := host_tick_val mem s.host now
    have heff_val : eff.val = r.clock l now := by rw [htp.eff_val, hclk, Nat.max_comm]
    have hht := htp.host_eq; subst hht
    have hinv_t := atSt.inv.with_now (by rw [heff_val, hclk]; exact le_max_right _ _) (by have := atSt.inv.nowBelowMax; rw [heff_val, hclk]; omega)
    obtain ⟨b0, ver, hempty, hb0, hver, hverv⟩ := ip_refused_version_ev d.packet hpos
    have hver6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hverv, hv6]; rfl)
    obtain ⟨h', owe, sg6, q', href⟩ := v6_refused_evolved { s with host := { s.host with now := eff } } st.q eff
      d.link d.packet which hinv_t rfl ⟨pr0, pos0, ha0⟩ hlim32
    have hrf_full := ip_refused_step_ev s now eff _ h' why' d which b0 ver href_why htp.run hempty hb0 hver
      (by simp only [hver6, ↓reduceIte, href.refused_ok])
    let wEv : Whole.Ev := .handBack6 (r.clock l now) (wire d.packet.val) (castOf d.link)
      (match (generalizing := false) which with | .Protocol => .noTransport | .Port => .noPort) owe
    let evE : IpEvolvedEv := .routed wEv (r.clock l now) none sg6
    have hstep_ev : IpEvolvedStep c₀ st evE { st with q := q' } := by
      refine ⟨by simp [wEv, Whole.Ev.SetsHost], by simp [wEv, Whole.Ev.Reconfig], Or.inr rfl, (fun _ h => by cases h), ?_, q', ?_, rfl⟩
      · intro gw hgw; rw [← heff_val]; rw [atSt.routes6Eq]; exact href.route_ok gw hgw
      · rw [atSt.hostConfig_eq]; cases which <;> simpa [wEv, heff_val] using href.step
    have hrun' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ [evE]) { st with q := q' } :=
      .snoc atSt.runs hstep_ev
    have hrunInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evE]) { st with q := q' } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun'
    have hkept' := ipEvolved_kept_snoc (xs := [.above (.refusal why')]) hrunInit' atSt.kept rfl
      (by rw [habv_eq]; simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evE, wEv])
      .nil .nil
    have hAt : r.At (r.clock l now) [evE] := by
      intro x hx tx htx; simp at hx; subst hx; change some (r.clock l now) = some tx at htx; injection htx with htx; exact htx.symm
    have hnow' : h'.now.val = r.latest (l ++ [evE]) := by
      rw [href.core.now_eq, IpLayerTop.latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← atSt.now_eq, heff_val, hclk]; omega
    obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := { s with host := h' }) (st' := { st with q := q' })
      atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun' href.inv (by change ReasmV6Inv _ q'.reasm; rw [href.reasm_eq]; exact atSt.v6_entries)
      hkept' hnow' hAt (Or.inr (by change h'.now.val = r.clock l now; rw [href.core.now_eq]; exact heff_val))
    exact ⟨{ s with host := h' }, es', hrf_full, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
      have hle := herr_now pr e rfl
      let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
      have hrun' := atSt.snoc_normal (q' := st.q) (ev := ev') rfl (by intro hr; cases hr)
      have hrunInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev']) st :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun'
      have hkept' := ipEvolved_kept_snoc (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))])
        hrunInit' atSt.kept rfl
        (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev', Machines.Calls.tookAbove, RfcFormIpReading.ipReading])
        .nil .nil
      have hAt : r.At (r.clock l now) [.normal ev'] := by
        intro x hx tx htx; simp at hx; subst hx; cases htx
      have hnow' : s.host.now.val = r.latest (l ++ [.normal ev']) := by
        rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
      obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun' atSt.inv atSt.v6_entries hkept' hnow' hAt (Or.inl atSt.aged)
      exact ⟨s, es', by
        change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused mem s now _ = _
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        simp [refusal_of],
        ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
    | Transport pr d =>
      obtain ⟨hacc0, hlim32⟩ := htr pr d rfl
      exact htrans_v6 d .Protocol (.Neither (.Upward (.Transport pr d))) rfl
        (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) hacc0 hlim32
  · obtain ⟨hacc0, hlim32⟩ := htr pr d rfl
    exact htrans_v6 d .Port (.Refused ⟨d⟩) rfl
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev]) hacc0 hlim32


end EvolvedHeldRefuse

#print axioms ipEvolved_close
#print axioms ipEvolved_kept_snoc
#print axioms ipEvolvedRel_refused_v4
#print axioms ipEvolvedRel_refused_v6

end StackGlue.Poll
