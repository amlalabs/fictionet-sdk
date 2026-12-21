import StackProofs.Top.Glue.PollNativeRoutedLiftV6Timeout
import IpLayer.Top.LaterClock

/-! Exact IPv6 end-slot expiry while preserving the active IPv4 Redirect. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftV6Aux

variable {R MB : Usize}

/-- Exact `Ip.end_slot` on an expired IPv6 slot over `IpNativeRoutedInv`,
preserving active IPv4 Redirect, `ConfiguredPaths`, and `IpNativeStaticRoutes6Clean`. -/
theorem ipNativeRoutedInv_end_slot6 {times : IpTimes}
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s st.q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ st.q.reasm)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp_rfc : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val)
    {rcfg : HostConfig} {life : Key → Nat}
    (hlife : ∀ k r, (k, r) ∈ st.q.reasm → life k = times.life k r.first)
    (hreasm : ReasmInv (life := life) (ipMem R MB) rcfg s.reasm st.q.reasm)
    (hmatch : SlotMatches (life := life) rcfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent) :
    ∃ h1 r1 owe,
      Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 } ∧
      IpNativeRoutedStep c₀ st
        (.evolved (.normal (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)))
        { st with q := { st.q.owe st.q.paths owe with
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
          errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList } } ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { st.q.owe st.q.paths owe with
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
          errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList } ∧
      h1.now = eff ∧ h1.config = s.host.config ∧ redirOf h1 = redirOf s.host ∧
      h1.pmtu6 = s.host.pmtu6 ∧ h1.has_pmtu6 = s.host.has_pmtu6 ∧
      h1.path_mtu_entries = s.host.path_mtu_entries ∧ h1.payload_max = s.host.payload_max ∧
      r1.count = s.reasm.count ∧ r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding ∧
      (∀ f, owe = some f → f.bytes.length ≤ 1280) ∧
      (∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }) := by
  let sV6 : StackDriven.IpState R MB := { s with host := clearV4Host s.host }
  let qV6 : Whole.State := { st.q with paths := { st.q.paths with routes := st.q.paths.routes.filter (fun e => e.key.ipv6) } }
  let stV6 : IpEvolvedState := { st with q := qV6 }
  have hHostV6 : stV6.hostConfig c₀ = hostOf c e4 e6 g4 g6 := hHost
  obtain ⟨h1V6, r1, owe, post⟩ := ipNativeEvolvedInv_end_slot6 hHostV6 hinv.toEvolvedV6Only hinv6 atIdx eff
    heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv6 r_ent hmem hunf hexp_rfc hlife hreasm hmatch
  let h1 : StackHost R MB := restoreV4Host s.host h1V6
  have hcore := post.core
  have hrun_eq : Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 } := by
    have hrun0 := post.run
    unfold Ip.end_slot at hrun0 ⊢
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok] at hrun0 ⊢
    obtain ⟨sl0, hsl0, hrun0⟩ := Library.bind_ok_inv hrun0; rw [hsl0, bind_ok]
    obtain ⟨b0, hb0, hrun0⟩ := Library.bind_ok_inv hrun0; rw [hb0, bind_ok]
    by_cases hc : (b0 && (sl0.head > 0#usize)) = true
    · simp only [hc, ↓reduceIte] at hrun0 ⊢
      have hss0 : sl0 = ss.val[atIdx.val]'hvl := by
        obtain ⟨_, hslot⟩ := reasm_slot_spec (ipMem R MB) s.reasm atIdx hreasm.wf hat ss hss
        exact Library.ok_inj (hsl0.symm.trans hslot)
      rw [hss0, hv6] at hrun0 ⊢
      obtain ⟨h_to, hto, hrun0⟩ := Library.bind_ok_inv hrun0
      obtain ⟨r_f, hrf, hok⟩ := Library.bind_ok_inv hrun0
      have ⟨hh, hr⟩ : h_to = h1V6 ∧ r_f = r1 := by injection Library.ok_inj hok with ha hb; exact ⟨ha, hb⟩
      subst h_to; subst r_f
      have hto_s := v6_timed_out_clearV4 { s.host with now := eff } h1V6 s.reasm atIdx eff hto
      rw [hto_s, bind_ok, hrf, bind_ok]; rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrun0 ⊢
      rw [bind_ok] at hrun0 ⊢
      obtain ⟨r_f, hrf, hok⟩ := Library.bind_ok_inv hrun0
      have ⟨hh, hr⟩ : { sV6.host with now := eff } = h1V6 ∧ r_f = r1 := by
        injection Library.ok_inj hok with ha hb; exact ⟨ha, hb⟩
      subst r_f
      rw [hrf, bind_ok]
      simp only [h1, ← hh]
      rfl
  have hstep_r : IpNativeRoutedStep c₀ st
      (.evolved (.normal (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)))
      { st with q := { st.q.owe st.q.paths owe with
        reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
        errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList } } := by
    obtain ⟨q1, hhs, hstEq⟩ := post.step
    rw [Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])] at hhs
    have hq1_eq : q1 = { qV6.owe qV6.paths owe with
        reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
        errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList } := by
      exact (congrArg IpEvolvedState.q hstEq).symm
    subst hq1_eq
    refine ⟨⟨_, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩, rfl⟩
    change Whole.Step (st.hostConfig c₀) ipChoices st.q _ _
    obtain ⟨r0, hm0, hk60, hto0, hunf0, hrep0, hqeq0⟩ := hhs
    exact ⟨r0, hm0, hk60, hto0, hunf0, hrep0, by
      have hh0 : (if st.q.held = some (keyOf (ss.val[atIdx.val]'hvl).key) then none else st.q.held) = st.q.held := by
        simp [hinv.heldNone]
      simp [Whole.State.owe, hh0]⟩
  have hred1 : redirOf h1 = redirOf s.host := by
    unfold redirOf h1 restoreV4Host; dsimp only
    rw [hcore.redirect4_src, hcore.redirect4_dst, hcore.redirect4_tos, hcore.redirect4_gw]
  have hinv1 := post.inv
  have hinv_r : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
      { st.q.owe st.q.paths owe with
        reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
        errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList } := {
    memLaws := hinv1.memLaws, within := hinv1.within, stored := hinv1.stored, cfgOk := hinv1.cfgOk
    pmax := hinv1.pmax.frame rfl rfl rfl, addr4 := hinv1.addr4, addr6 := hinv1.addr6
    groups4Len := hinv1.groups4Len, groups4Take := hinv1.groups4Take
    groups6Len := hinv1.groups6Len, groups6Take := hinv1.groups6Take
    last4 := hinv.last4, last4Redir := hinv.last4Redir
    redirGateway := fun hset => by
      change s.host.redirect4_set = true at hset
      change bcastHop4 e4 h1V6.redirect4_gw = false
      rw [hcore.redirect4_gw]; exact hinv.redirGateway hset
    routeCache := {
      last4_empty := hinv.routeCache.last4_empty
      last6_valid := hinv1.routeCache.last6_valid }
    slots := hinv1.slots, owed := hinv1.owed
    icmpCountHalf := hinv1.icmpCountHalf, icmpSizeMtu := hinv1.icmpSizeMtu, icmpSizeMax := hinv1.icmpSizeMax
    owedWire := hinv1.owedWire, limit := hinv1.limit, limit4 := hinv1.limit4
    limitLeNow := hinv1.limitLeNow, nowBelowMax := hinv1.nowBelowMax
    paths := by rw [hred1]; simpa [Whole.State.owe] using hinv.paths
    ident4Valid := hinv1.ident4Valid, ident4Clock := hinv1.ident4Clock
    ident4Deadline := hinv1.ident4Deadline, sent4Ids := hinv1.sent4Ids
    heldNone := hinv1.heldNone
    routes4Len := hinv1.routes4Len, routes4Take := hinv1.routes4Take
    routes6Len := hinv1.routes6Len, routes6Take := hinv1.routes6Take
    expiry6Min := hinv1.expiry6Min, expiry4Min := hinv1.expiry4Min, agedLe := hinv1.agedLe
    slotsFrozen := hinv1.slotsFrozen, ringFrozen := hinv1.ringFrozen
    dataRoom := hinv1.dataRoom, reassemblyData4 := hinv1.reassemblyData4
    sound := hinv1.sound, v4Live := hinv1.v4Live
    pmtu := hinv1.pmtu, pmtu4 := hinv1.pmtu4, acquiring4 := hinv1.acquiring4
    sixLen := hinv1.sixLen, six := hinv1.six, sixValid := hinv1.sixValid, holdNone := hinv1.holdNone }
  exact ⟨h1, r1, owe, hrun_eq, hstep_r, hinv_r, hcore.now, hcore.config, hred1,
    hcore.pmtu6, hcore.has_pmtu6, hcore.path_mtu_entries, hcore.payload_max,
    post.count, post.data_max, post.holding, post.owe_size, post.slots_free⟩

end RoutedLiftV6Aux

#print axioms ipNativeRoutedInv_end_slot6

end StackGlue.Poll
