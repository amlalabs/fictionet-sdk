import StackProofs.Top.Glue.PollEntryIpTimeoutFrame
import IpLayer.Top.LaterClock

/-! Native `Ip.end_slot` specification on expired IPv6 reassembly slots over
`IpNativeEvolvedInv` across the full `68..65535` device MTU range and arbitrary
live IPv6 static routes `r6`, emitting silent `.normal (.expireReasm6 ...)` steps. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareExpire6

variable {R MB : Usize}

private theorem step_bindE {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- Postcondition of `Ip.end_slot` on an expired IPv6 slot over `IpNativeEvolvedInv`,
paired with its exact silent timed `.normal (.expireReasm6 ...)` step. -/
structure NativeEndSlot6Post
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (atIdx : Usize) (eff : U64) (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length)
    (h1 : StackHost R MB)
    (r1 : reasm.Reassembly (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (owe : Option StackBoundary.Frame)
    (times : IpTimes := .steady c) : Prop where
  run : Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 }
  step : IpNativeEvolvedStep c₀ st
        (.normal (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe))
        { st with q := { st.q.owe st.q.paths owe with
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
          errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList } }
  inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { st.q.owe st.q.paths owe with
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
          errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  core : HostSameCore { s.host with now := eff } h1
  last6_until_eq : h1.last6_until = s.host.last6_until
  icmp_len : h1.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f, owe = some f → f.bytes.length ≤ 1280
  slots_free : ∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }

/-- Exact `Ip.end_slot` on an expired IPv6 slot over `IpNativeEvolvedInv` across
the full `68..65535` device MTU range and arbitrary live static routes `r6`. -/
theorem ipNativeEvolvedInv_end_slot6 {times : IpTimes}
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s st.q)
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
    ∃ h1 r1 owe, NativeEndSlot6Post (times := times) c₀ c e4 e6 r4 r6 g4 g6 s st atIdx eff ss hvl h1 r1 owe := by
  let q := st.q
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  have hk6 : ∃ sv dv iv, k = .v6 sv dv iv := by dsimp only [k]; unfold keyOf; rw [hv6]; exact ⟨_, _, _, rfl⟩
  have hheld_eq : (if q.held = some k then none else q.held) = q.held := by have hhn := hinv.heldNone; simp [q, hhn]
  obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec (ipMem R MB) s.reasm atIdx hreasm.wf hat ss hss
  have hsl_slot_eq : ss.val[atIdx.val]'hvl_slot = sl := rfl; rw [hsl_slot_eq] at hslot_ok
  have hinv_eff := hinv.with_now heff_ge heff_lt
  obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
  obtain ⟨hss0, hbs0, hcnt_le, hblen, hswfs, hheld_m, huniq⟩ := hsl0
  have hss0_eq : ss0 = ss := Result.ok_injective (hss0.symm.trans hss); subst ss0
  have hbs0_eq : bs0 = bs := Result.ok_injective (hbs0.symm.trans hbs); subst bs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq; have hh : sl.phase = .Held := (hheld_m atIdx.val hat).mpr heq.symm
    change sl.phase.isActive = true at hsl_act; rw [hh] at hsl_act; cases hsl_act
  obtain ⟨hvl_f, r1, hfree_post⟩ :=
    reasm_free_spec (ipMem R MB) rcfg s.reasm q.reasm atIdx hreasm hat hhold_ne ss hss
  have hfree_ok := hfree_post.ok_eq; have hrinv1 := hfree_post.inv
  have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
      q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) = qr' := by
    have : ss.val[atIdx.val]'hvl_f = sl := rfl; rw [this, hsl_act]; rfl
  rw [hqr'_eq] at hrinv1
  obtain ⟨r1', hfwf⟩ :=
    reasm_free_wf_spec (ipMem R MB) s.reasm atIdx hreasm.wf.laws hreasm.wf.dataMaxBound
      hreasm.wf.dataMaxAligned hreasm.wf.holdingBound hat hhold_ne
      ⟨ss, bs, hss, hbs, hcnt_le, hblen, hswfs, fun i hi _ => hheld_m i hi, huniq⟩
  have hr1_eq : r1' = r1 := Result.ok_injective (hfwf.ok_eq.symm.trans hfree_ok); subst r1'
  obtain ⟨ss1, bs1, hsl1⟩ := hfwf.wf.memSlices
  obtain ⟨_, _, _, hss1_set, _⟩ := hfwf.slices_after ss bs ss1 bs1 hss hbs hsl1.slots_ref hsl1.memory_ref
  have hslices : ∀ ss', (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
      ss'.val = ss.val.set atIdx.val { sl with phase := .Free } := by
    intro ss' h'; rw [hsl1.slots_ref, Result.ok.injEq] at h'; subst h'; exact hss1_set hvl
  have hmk_inv : ∀ (h1 : StackHost R MB) (owe : Option StackBoundary.Frame)
      (hcore : HostSameCore { s.host with now := eff } h1)
      (hroutes : h1.routes4 = s.host.routes4 ∧ h1.routes6 = s.host.routes6 ∧ h1.last6_until = s.host.last6_until)
      (howes : Owes (ipMem R MB) h1.icmp (q.owed ++ owe.toList))
      (hsz : h1.icmp.size = s.host.icmp.size)
      (hlim : LimitInv h1.limit (q.errors6 ++ (owe.map (fun _ => eff.val)).toList))
      (hlim_le : h1.limit.last.val ≤ eff.val)
      (howe_w : ∀ f, owe = some f → f.bytes.length ≤ c.mtu.val ∧ f.tos = 0),
      IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { q.owe q.paths owe with reasm := qr', errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList } := by
    intro h1 owe hcore hroutes howes hsz hlim hlim_le howe_w
    have hnow1 : h1.now = eff := hcore.now
    have hred1 : redirOf h1 = redirOf s.host := by
      unfold redirOf; rw [hcore.redirect4_set, hcore.redirect4_src, hcore.redirect4_dst,
        hcore.redirect4_tos, hcore.redirect4_gw]
    exact {
      memLaws := hinv.memLaws, within := hinv.within, stored := hcore.config.trans hinv.stored, cfgOk := hinv.cfgOk
      pmax := hinv_eff.pmax.frame hcore.payload_max
        (by unfold IpLayerPmtu.hostMtu6; dsimp only; rw [hcore.config, hcore.link_mtu6_acquiring4.1])
        rfl
      addr4 := by rw [hcore.v4, hcore.v4_len]; exact hinv.addr4
      addr6 := by rw [hcore.v6, hcore.v6_len]; exact hinv.addr6
      groups4Len := by rw [hcore.groups4_len]; exact hinv.groups4Len
      groups4Take := by rw [hcore.groups4, hcore.groups4_len]; exact hinv.groups4Take
      groups6Len := by rw [hcore.groups6_len]; exact hinv.groups6Len
      groups6Take := by rw [hcore.groups6, hcore.groups6_len]; exact hinv.groups6Take
      last4 := by rw [hcore.last4, hcore.redirect4_set]; exact hinv.last4
      last4Redir := by rw [hcore.last4, hcore.redirect4_set]; exact hinv.last4Redir
      redirGateway := by rw [hcore.redirect4_set, hcore.redirect4_gw]; exact hinv.redirGateway
      routeCache := {
        last4_empty := fun hr4 => by show h1.last4.2 = none; rw [hcore.last4]; exact hinv.routeCache.last4_empty hr4
        last6_valid := fun src dst nh h6 => by
          rw [hcore.last6] at h6
          obtain ⟨hHeld, t₀, ht0, hhop, hlim6⟩ := hinv_eff.routeCache.last6_valid src dst nh h6
          exact ⟨hHeld, t₀, by rw [hnow1]; exact ht0, hhop, by rw [hroutes.2.2]; exact hlim6⟩ }
      slots := ⟨rcfg, life, fun k r inside => hlife k r (List.mem_filter.mp inside).1, hrinv1⟩
      owed := by simpa [Whole.State.owe] using howes
      icmpCountHalf := by show h1.icmp.count.val + h1.icmp.count.val ≤ Usize.max; rw [hcore.icmp_count]; exact hinv.icmpCountHalf
      icmpSizeMtu := by show c.mtu.val ≤ h1.icmp.size.val; rw [hsz]; exact hinv.icmpSizeMtu
      icmpSizeMax := by show h1.icmp.size.val ≤ 65535; rw [hsz]; exact hinv.icmpSizeMax
      owedWire := fun f hf => by
        simp only [Whole.State.owe, List.mem_append] at hf
        rcases hf with hf | hf
        · exact hinv.owedWire f hf
        · cases owe with
          | none => cases hf
          | some g => simp only [Option.toList_some, List.mem_singleton] at hf; subst hf; exact howe_w f rfl
      limit := hlim, limit4 := by rw [hcore.limit4]; exact hinv.limit4
      limitLeNow := by rw [hnow1]; exact hlim_le, nowBelowMax := by rw [hnow1]; exact heff_lt
      paths := by rw [hred1]; simpa [Whole.State.owe] using hinv.paths
      ident4Valid := by rw [hcore.ident4]; exact hinv.ident4Valid
      ident4Clock := by rw [hcore.ident4, hnow1]; exact hinv_eff.ident4Clock
      ident4Deadline := by rw [hcore.ident4_wake, hnow1]; exact hinv_eff.ident4Deadline
      sent4Ids := by rw [hcore.ident4, hnow1]; simpa [Whole.State.owe] using hinv_eff.sent4Ids
      heldNone := by exact hinv.heldNone
      routes4Len := by rw [hcore.routes4_len]; exact hinv.routes4Len
      routes4Take := by show h1.routes4.val.take h1.routes4_len.val = r4; rw [hroutes.1, hcore.routes4_len]; exact hinv.routes4Take
      routes6Len := by rw [hcore.routes6_len]; exact hinv.routes6Len
      routes6Take := by show h1.routes6.val.take h1.routes6_len.val = r6; rw [hroutes.2.1, hcore.routes6_len]; exact hinv.routes6Take
      expiry6Min := hinv.expiry6Min, expiry4Min := hinv.expiry4Min
      agedLe := by rw [hnow1]; simpa [Whole.State.owe] using hinv_eff.agedLe
      slotsFrozen := by show (q.owe q.paths owe).slots = r1.count.val; rw [hfree_post.count_eq]; simpa [Whole.State.owe] using hinv.slotsFrozen
      ringFrozen := by show (q.owe q.paths owe).ring = h1.icmp.count.val; rw [hcore.icmp_count]; simpa [Whole.State.owe] using hinv.ringFrozen
      dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20; rw [hfree_post.data_max_eq]; exact hinv.dataRoom
      reassemblyData4 := by show (q.owe q.paths owe).reassembly_data4 = some r1.data_max.val; rw [hfree_post.data_max_eq]; simpa [Whole.State.owe] using hinv.reassemblyData4
      sound := fun k0 r0 hm0 => hinv.sound k0 r0 (List.mem_filter.mp hm0).1
      v4Live := fun s0 d0 p0 i0 r0 hm0 => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1
      pmtu := by
        obtain ⟨entries, view, hcnt, hpa, htab⟩ := hinv.pmtu
        refine ⟨entries, { read := by rw [hcore.pmtu6]; exact view.read
                           fits := by rw [hcore.path_mtu_entries]; exact view.fits
                           empty := by rw [hcore.has_pmtu6, hcore.path_mtu_entries]; exact view.empty },
          by rw [hcore.path_mtu_entries]; simpa [Whole.State.owe] using hcnt,
          by rw [hcore.config]; simpa [Whole.State.owe] using hpa,
          by simpa [Whole.State.owe] using htab⟩
      pmtu4 := by
        obtain ⟨entries, view, hc4, hfl4, htm4⟩ := hinv.pmtu4
        refine ⟨entries, { read := by rw [hcore.pmtu4]; exact view.read
                           fits := by rw [hcore.path_mtu_entries]; exact view.fits
                           empty := by rw [hcore.has_pmtu4, hcore.path_mtu_entries]; exact view.empty
                           enabled := by rw [hcore.has_pmtu4, hcore.path_mtu_entries]; exact view.enabled },
          by rw [hcore.path_mtu_entries, hcore.config]; simpa [Whole.State.owe] using hc4,
          by rw [hcore.config]; exact hfl4,
          by rw [hcore.path_mtu_entries, hcore.config]; simpa [Whole.State.owe] using htm4⟩
      acquiring4 := by rw [hcore.link_mtu6_acquiring4.2]; simpa [Whole.State.owe] using hinv.acquiring4
      sixLen := by rw [hcore.six]; exact hinv.sixLen
      six := by
        show ConfiguredSix h1.six e6 c.gateway6 (min 4 h1.address_limits.2.val) _
        rw [hcore.six, hcore.address_limits]; simpa [Whole.State.owe] using hinv.six
      sixValid := by rw [hcore.six]; exact hinv.sixValid
      holdNone := by show r1.holding = r1.count; rw [hfree_post.holding_eq, hfree_post.count_eq]; exact hinv.holdNone }
  let b1 : Bool := match sl.phase with | .Free => false | .Gathering => true | .Abandoned => false | .Held => false
  have hb1_ok : (match sl.phase with
      | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false) = ok b1 := by
    dsimp only [b1]; cases sl.phase <;> rfl
  have hend_body : Ip.end_slot (ipMem R MB) s atIdx eff =
      (if (b1 && (sl.head > 0#usize)) = true then do
         let h1 ← v6.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff
         ok { s with host := h1, reasm := r1 }
       else ok { s with host := { s.host with now := eff }, reasm := r1 }) := by
    unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
    refine step_bindE hslot_ok (step_bindE hb1_ok ?_)
    by_cases hcond : (b1 && (sl.head > 0#usize)) = true
    · have hv6_sl : sl.key.version = .V6 := hv6
      simp only [hcond, ↓reduceIte, hv6_sl]
      cases hto : v6.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff <;> simp [hfree_ok]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfree_ok, bind_ok]
  have mkStep6 : ∀ (owe : Option StackBoundary.Frame),
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 eff.val k owe)
        { q.owe q.paths owe with reasm := qr', errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList } →
      IpNativeEvolvedStep c₀ st (.normal (.expireReasm6 eff.val k owe))
        { st with q := { q.owe q.paths owe with reasm := qr', errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList } } :=
    fun owe hS => ⟨_, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
      change Whole.Step (st.hostConfig c₀) ipChoices q _ _; rw [hHost]; exact hS), rfl⟩
  have hnoneStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 eff.val k none)
      { q.owe q.paths none with reasm := qr', errors6 := q.errors6 ++ ((none : Option StackBoundary.Frame).map (fun _ => eff.val)).toList } :=
    StepExpireReasm6Facts.step (r := r_ent) {
      mem := hmem, key_v6 := hk6, timed_out := hexp_rfc, unfinished := hunf, reply := trivial
      state_eq := by simp [q, qr', Whole.State.owe, hheld_eq] }
  by_cases hsend : (b1 && (sl.head > 0#usize)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsend
    obtain ⟨hb1_t, hhd_pos⟩ := hsend
    have hgath : sl.phase = .Gathering := by cases hp : sl.phase <;> simp_all [b1]
    have hhd_pos_n : 0 < sl.head.val := by scalar_tac
    have hr_nab : r_ent.abandoned = false := by
      rcases hmatch.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
      · exact hab
      · rw [hgath] at hab; cases hab
    have hG := hmatch.gathering hgath
    obtain ⟨z, hz⟩ : ∃ z, r_ent.zero = some z := by
      cases hz0 : r_ent.zero with
      | none => have h0 : sl.head.val = 0 := hG.head_zero_iff.mpr hz0; omega
      | some z => exact ⟨z, rfl⟩
    have hzok := (hinv6 k r_ent hmem hk6).1 z hz
    obtain ⟨_, hhd128, hlg_eq, hv6_m⟩ := hG.zero_kept z hz
    rw [hv6] at hv6_m
    obtain ⟨_, hnext_eq, _, hzh_eq, hinv_eq, _, _⟩ := hv6_m
    have hnf_sl : ∀ ss0, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
        ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
      intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
      change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
    obtain ⟨hvl2, unit, hunit_post⟩ := reasm_unit_spec (ipMem R MB) s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
    have hunit := hunit_post.ok_eq; have hunit_app := hunit_post.val_append; have hunit_len := hunit_post.len_eq
    have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl; rw [hsl2] at hunit_app hunit_len
    have hswf := hswfs atIdx.val hat
    have hhz_le_u : sl.head.val + sl.zero.val ≤ unit.length := by
      have h1 : sl.zero.val ≤ sl.reach.val := hswf.zeroBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
      have h2 : sl.reach.val ≤ s.reasm.data_max.val := hswf.reachBound
      split_ifs at hunit_len with hu
      · omega
      · rcases hswf.totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu' | ⟨hge, _⟩
        · exact absurd hu' hu
        · have hge' : sl.reach.val ≤ sl.total.val := hge; omega
    obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit (by show sl.head.val ≤ unit.length; omega))
    dsimp only at hinv_v hinv_l
    have hun_le_max : unit.length ≤ Usize.max := by scalar_tac
    obtain ⟨hz_end, hhz_ok, hhz_v⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := sl.zero) (by omega))
    obtain ⟨tail, htail_ok, htail_v, htail_l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sl.head, «end» := hz_end } unit
        (by show sl.head.val ≤ hz_end.val; omega) (by show hz_end.val ≤ unit.length; omega))
    dsimp only at htail_v htail_l
    have hhd_len : (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = sl.head.val := by
      unfold slotHeadBytes; rw [List.slice_length]
      have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
      have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hreasm.wf.dataMaxAligned; omega
      have h128 : sl.head.val ≤ 128 := hhd128
      unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
      simp only [Slice.length] at hsb; omega
    have hinv_eq_hd : inv.val = slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val := by
      rw [hinv_v, hunit_app]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have htail_eq_dat : tail.val = slotDataBytes bs s.reasm.data_max.val atIdx.val sl.zero.val := by
      rw [htail_v, hunit_app, hhz_v]; unfold List.slice
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hhd_len]), List.nil_append, hhd_len, Nat.sub_self, List.drop_zero,
        show sl.head.val + sl.zero.val - sl.head.val = sl.zero.val by omega]
      unfold slotDataBytes List.slice; rw [List.take_take]
      have hmin : min sl.zero.val (slotBase s.reasm.data_max.val atIdx.val + 128 +
          (if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val) -
          (slotBase s.reasm.data_max.val atIdx.val + 128)) = sl.zero.val := by
        have h1 : sl.zero.val ≤ sl.reach.val := hswf.zeroBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
        split_ifs with hu
        · omega
        · rcases hswf.totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu' | ⟨hge, _⟩
          · exact absurd hu' hu
          · have hge' : sl.reach.val ≤ sl.total.val := hge; omega
      rw [hmin, show slotBase s.reasm.data_max.val atIdx.val + 128 + sl.zero.val - (slotBase s.reasm.data_max.val atIdx.val + 128) = sl.zero.val by omega]
    have hzh_len : z.header.length = sl.head.val := by
      have := congrArg List.length hzh_eq; rw [List.length_set, wire_length, hhd_len] at this; exact this.symm
    have hfrag_len : (wire sl.zero_quote.val).length = 8 := by rw [wire_length]; simp
    have hzq_sl : (Array.to_slice sl.zero_quote).val = sl.zero_quote.val := by simp [Array.to_slice]
    have hzinv_cat : wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val) = z.invoking := by
      rw [wire_append, wire_append, hinv_eq_hd, hzq_sl, htail_eq_dat, hinv_eq]
    have hinv_40 : 40 ≤ inv.length := by rw [hinv_l, ← hzh_len]; exact hzok.head40
    have hinv_v6_sd : v6Version (wire inv.val) = 6 ∧ v6Src (wire inv.val) = v6Src z.invoking ∧
        v6Dst (wire inv.val) = v6Dst z.invoking := by
      have hpre : z.invoking.take inv.length = wire inv.val := by
        rw [← hzinv_cat, List.append_assoc, wire_append, List.take_append_of_le_length (by rw [wire_length]),
          List.take_of_length_le (by rw [wire_length])]
      have hfix := v6_fixed_header_prefix z.invoking inv.length hinv_40
      have hv := hfix.version; have hs := hfix.source; have hd := hfix.destination
      rw [hpre] at hv hs hd; exact ⟨hv.trans hzok.invV6, hs, hd⟩
    obtain ⟨hdst_nl, hdst_nsc0⟩ := hzok.invDestination
    have htail_drop : wire tail.val = z.invoking.drop (z.header.length + 8) := by
      rw [← hzinv_cat, List.append_assoc, wire_append, wire_append,
        List.drop_append, List.drop_eq_nil_of_le (by rw [wire_length, show inv.val.length = inv.length from rfl, hinv_l, hzh_len]; omega),
        List.nil_append, wire_length, show inv.val.length = inv.length from rfl, hinv_l, hzh_len,
        show sl.head.val + 8 - sl.head.val = 8 by omega,
        List.drop_append, List.drop_eq_nil_of_le (by rw [hzq_sl, hfrag_len]),
        List.nil_append, hzq_sl, hfrag_len, Nat.sub_self, List.drop_zero]
    obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper tail sl.next 0#usize (tail.length + 1) (by omega))
    have hqu_eq : quotedUpper (tail.length + 1) (wire tail.val) sl.next.val 0 =
        chainUpperAt z.nextHeader 0 (z.invoking.drop (z.header.length + 8)) := by
      rw [hnext_eq, htail_drop]
      simpa [List.drop_zero] using quotedUpper_eq_chainUpperAt (z.invoking.drop (z.header.length + 8))
        (tail.length + 1) z.nextHeader 0
        (by rw [← htail_drop, wire_length]; show tail.val.length < tail.length + 1; simp [Slice.length]) (Nat.zero_le _)
    have hqu_eq' : quotedUpper (tail.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) tail.val)
        sl.next.val (0#usize : Usize).val = chainUpperAt z.nextHeader 0 (z.invoking.drop (z.header.length + 8)) := hqu_eq
    rw [hqu_eq'] at hou_eq
    have hmono : s.host.limit.last.val / 100 ≤ eff.val / 100 :=
      Nat.div_le_div_right (hinv.limitLeNow.trans heff_ge)
    have mkSilent6 : v6.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff = ok { s.host with now := eff } →
        ∃ h1' r1' owe', NativeEndSlot6Post (times := times) c₀ c e4 e6 r4 r6 g4 g6 s st atIdx eff ss hvl h1' r1' owe' := fun hto =>
      ⟨{ s.host with now := eff }, r1, none, {
        run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hto, bind_ok]
        step := mkStep6 none hnoneStep
        inv := hmk_inv { s.host with now := eff } none (hostSameCore_refl _) ⟨rfl, rfl, rfl⟩ (by simpa using hinv.owed) rfl
          (by simpa using hinv.limit) (hinv.limitLeNow.trans heff_ge) (fun _ h => by cases h)
        count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
        core := hostSameCore_refl _, last6_until_eq := rfl
        icmp_len := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega
        owe_size := fun _ h => (nomatch h), slots_free := hslices }⟩
    let rep : v6.Report6 := { error := .V6TimeExceeded 1#u8, group := false }
    have hcall_report : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ →
        v6.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff =
          v6.report (ipMem R MB) { s.host with now := eff } eff sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep →
        ∃ h1' r1' owe', NativeEndSlot6Post (times := times) c₀ c e4 e6 r4 r6 g4 g6 s st atIdx eff ss hvl h1' r1' owe' := by
      intro hncar hto_eq
      obtain ⟨h1, owe, hrep_ok, hcore', hroutes', hlast', howes', _, hsz', hlim', hpost'⟩ :=
        native_v6_report_time_exceeded_3_within { s.host with now := eff } q eff sl.cast
          hinv.memLaws hinv.stored hinv.cfgOk hinv.addr6 hinv.owed hinv.icmpSizeMtu hinv.icmpCountHalf
          hinv.limit hmono inv (Array.to_slice sl.zero_quote) tail hinv_40 hinv_v6_sd.1
          (by rw [hinv_v6_sd.2.2]; exact hdst_nl)
      rw [← hto_eq] at hrep_ok
      have hlast_le : h1.limit.last.val ≤ eff.val := hlast'.trans (max_le (hinv.limitLeNow.trans heff_ge) le_rfl)
      have hlen_le : h1.icmp.len.val ≤ s.host.icmp.len.val + 1 := by
        have h1l := howes'.frames_len
        have h2l : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
        cases owe <;> simp at h1l <;> omega
      cases howe : owe with
      | none =>
        rw [howe] at howes' hlim' hpost'
        exact ⟨h1, r1, none, {
          run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hrep_ok, bind_ok]
          step := mkStep6 none hnoneStep
          inv := hmk_inv h1 none hcore' hroutes' howes' hsz' hlim' hlast_le (fun _ h => by cases h)
          count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
          core := hcore', last6_until_eq := hroutes'.2.2, icmp_len := hlen_le
          owe_size := fun _ h => (nomatch h), slots_free := hslices }⟩
      | some f =>
        rw [howe] at howes' hlim' hpost'
        obtain ⟨hs_nz, hs_nl, hs_nm, ⟨hdst_nm, huni_cast⟩, hrl', hflen1280, hflen_mtu, hftos, hftc,
          hfdst_f, hsrc_a, pk, x, hx_eq, henc, hmay, hexts, htail_pk, hi_enc⟩ := hpost' f rfl
        rw [hinv_v6_sd.2.1] at hs_nz hs_nl hs_nm hfdst_f
        rw [hinv_v6_sd.2.2] at hdst_nm hsrc_a
        have hlg_f : z.linkGroup = false := by rw [hlg_eq, huni_cast]; rfl
        have hnforb : ¬ Icmp6ErrorForbidden
            ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ false := by
          unfold Icmp6ErrorForbidden
          rintro (hcar | hsc0 | ⟨_, hm | hlg⟩ | hs0 | hsm | hany | ⟨_, hs1⟩)
          · exact hncar hcar
          · exact hdst_nsc0 hsc0
          · rw [hdst_nm] at hm; cases hm
          · rw [hlg_f] at hlg; cases hlg
          · exact hs_nz hs0
          · rw [hs_nm] at hsm; cases hsm
          · simp [hostOf, RfcFormIpReading.ipHostOf] at hany
          · exact hs_nl hs1
        have hquote : Icmp6Quote (40 - 40) (z.invoking.take (v6ErrorInspectLength z.invoking))
            ((wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232) := by
          unfold Icmp6Quote ipv6MinMtu; rw [hzinv_cat, hzok.invInspect, List.take_of_length_le (le_refl _)]; exact ⟨by omega, rfl⟩
        have herr_for : Icmp6ErrorFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) z.invoking .reassemblyTimeout x :=
          ⟨hzok.invFragExt, (wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232, by rw [hx_eq]; rfl⟩
        have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
            ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
            .reassemblyTimeout f.bytes x := by
          refine ⟨hzok.inv40, hzok.invV6, by rw [hx_eq]; exact hnforb, (fun h => by cases h), herr_for,
            ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail_pk, hi_enc, ?_⟩, hfdst_f, hsrc_a⟩
          rw [hx_eq]; exact hquote
        have hpast_le : ∀ t ∈ q.errors6.map (· / 100), t ≤ eff.val / 100 := by
          intro t ht; simp only [List.mem_map] at ht; obtain ⟨x0, hx0, rfl⟩ := ht
          exact le_trans (hinv.limit.past_le_last x0 hx0) hmono
        have hrep_for : Icmp6ReportFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
            ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
            .reassemblyTimeout False ipChoices.burst ipChoices.perSecond (eff.val / ipChoices.tickMs)
            (q.errors6.map (· / ipChoices.tickMs)) (some (f.bytes, x)) :=
          ⟨by decide, by decide, hpast_le, hinv.limit.rate_limited,
            by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl', hresp⟩
        have hStep6 : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 eff.val k (some f))
            { q.owe q.paths (some f) with reasm := qr', errors6 := q.errors6 ++ ((some f).map (fun _ => eff.val)).toList } :=
          StepExpireReasm6Facts.step (r := r_ent) {
            mem := hmem, key_v6 := hk6, timed_out := hexp_rfc, unfinished := hunf
            reply := ⟨z, some (f.bytes, x), f.bytes, x, hz, hr_nab, hrep_for, rfl, rfl, by rw [hftos, hftc]⟩
            state_eq := by simp [q, qr', Whole.State.owe, hheld_eq] }
        exact ⟨h1, r1, some f, {
          run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hrep_ok, bind_ok]
          step := mkStep6 (some f) hStep6
          inv := hmk_inv h1 (some f) hcore' hroutes' howes' hsz' hlim' hlast_le (fun g hg => by cases hg; exact ⟨hflen_mtu, hftos⟩)
          count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
          core := hcore', last6_until_eq := hroutes'.2.2, icmp_len := hlen_le
          owe_size := fun g hg => by cases hg; exact hflen1280, slots_free := hslices }⟩
    have hto_eval : v6.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff =
        match ou with
        | none => v6.report (ipMem R MB) { s.host with now := eff } eff sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
        | some (pr_u, up_u) =>
          if pr_u = 58#u8 then
            if up_u < Slice.len tail then do
              let b_up ← Slice.index_usize tail up_u
              if (b_up < 128#u8) || (b_up = 137#u8) then ok { s.host with now := eff }
              else v6.report (ipMem R MB) { s.host with now := eff } eff sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
            else v6.report (ipMem R MB) { s.host with now := eff } eff sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
          else v6.report (ipMem R MB) { s.host with now := eff } eff sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep := by
      unfold v6.timed_out; simp only [core.slice.index.Slice.index]
      refine step_bindE hslot_ok (step_bindE hunit (step_bindE hinv_ok (step_bindE hhz_ok (step_bindE htail_ok (step_bindE hou_ok ?_)))))
      cases ou with
      | none => simp [lift, bind_ok, rep]
      | some pr_up =>
        rcases pr_up with ⟨pr_u, up_u⟩; dsimp only
        by_cases h58 : pr_u = 58#u8
        · subst h58; rw [ite_eq_left rfl]
          change (if up_u < Slice.len tail then do
              let i3 ← tail.index_usize up_u
              if (decide (i3 < 128#u8) || decide (i3 = 137#u8)) = true then ok { s.host with now := eff }
              else do let s_1 ← lift (Array.to_slice sl.zero_quote)
                      v6.report (ipMem R MB) { s.host with now := eff } eff sl.cast (Array.make 3#usize [inv, s_1, tail]) rep
            else do let s_1 ← lift (Array.to_slice sl.zero_quote)
                    v6.report (ipMem R MB) { s.host with now := eff } eff sl.cast (Array.make 3#usize [inv, s_1, tail]) rep) = _
          by_cases hlt : up_u < Slice.len tail
          · rw [ite_eq_left hlt, ite_eq_left hlt]; congr 1; funext b_up
            by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true <;> simp [lift, rep]
          · rw [ite_eq_right hlt, ite_eq_right hlt]; simp [lift, bind_ok, rep]
        · rw [ite_eq_right h58]
          change (match pr_u with
            | UScalar.mk (58#8) => _
            | _ => do let s_1 ← lift (Array.to_slice sl.zero_quote)
                      v6.report (ipMem R MB) { s.host with now := eff } eff sl.cast (Array.make 3#usize [inv, s_1, tail]) rep) = _
          split
          · exact absurd rfl h58
          · simp [lift, rep]
    cases ou with
    | none =>
      have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
        rintro ⟨off, hcu, _⟩; rw [hzok.invUpperShift, ← hou_eq] at hcu; simp at hcu
      exact hcall_report hncar hto_eval
    | some pr_up =>
      rcases pr_up with ⟨pr_u, up_u⟩; dsimp only at hto_eval
      by_cases h58 : pr_u = 58#u8
      · subst h58; rw [ite_eq_left rfl] at hto_eval
        by_cases hlt : up_u < Slice.len tail
        · rw [ite_eq_left hlt] at hto_eval
          have hlt_v : up_u.val < tail.length := hlt
          obtain ⟨b_up, hb_ok, hb_v⟩ := ok_of_spec (Slice.index_usize_spec tail up_u hlt_v)
          rw [hb_ok, bind_ok] at hto_eval
          have hb_byte : b_up.val = byteAt z.invoking (up_u.val + (z.header.length + 8)) := by
            have h1 : (wire tail.val)[up_u.val]? = some (UInt8.ofBitVec b_up.bv) := by
              unfold wire; rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [Slice.length] using hlt_v), ← hb_v]; rfl
            have h2 : byteAt (wire tail.val) up_u.val = b_up.val := by unfold byteAt; rw [h1]; rfl
            rw [← h2, htail_drop]; unfold byteAt; rw [List.getElem?_drop, Nat.add_comm]
          by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true
          · rw [ite_eq_left hb] at hto_eval; exact mkSilent6 hto_eval
          · rw [ite_eq_right hb] at hto_eval
            have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
              rintro ⟨off, hcu, _, _, hb_bad⟩
              rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
              obtain ⟨_, hoff_eq⟩ := hcu; subst hoff_eq
              dsimp only at hb_bad; rw [Nat.add_assoc, ← hb_byte] at hb_bad
              apply hb; simp only [Bool.or_eq_true, decide_eq_true_eq]
              rcases hb_bad with h1 | h2
              · exact Or.inl (by show b_up.val < (128#u8 : U8).val; exact h1)
              · exact Or.inr (UScalar.eq_of_val_eq h2)
            exact hcall_report hncar hto_eval
        · rw [ite_eq_right hlt] at hto_eval
          have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
            rintro ⟨off, hcu, _, hlt_off, _⟩
            rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
            obtain ⟨_, hoff_eq⟩ := hcu; subst hoff_eq
            have hzinv_l : z.invoking.length = z.header.length + 8 + tail.length := by
              rw [← hzinv_cat, wire_length, List.length_append, List.length_append,
                show inv.val.length = inv.length from rfl, hinv_l, hzh_len, hzq_sl]
              have h8 : sl.zero_quote.val.length = 8 := by simp
              have htl : tail.val.length = tail.length := rfl
              omega
            have hge_tail : tail.length ≤ up_u.val := by
              change ¬ (up_u.val < tail.length) at hlt; omega
            dsimp only at hlt_off; omega
          exact hcall_report hncar hto_eval
      · rw [ite_eq_right h58] at hto_eval
        have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
          rintro ⟨off, hcu, _, _, _⟩
          rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
          exact h58 (UScalar.eq_of_val_eq hcu.1)
        exact hcall_report hncar hto_eval
  · exact ⟨{ s.host with now := eff }, r1, none, {
      run := by rw [hend_body, ite_eq_right hsend]
      step := mkStep6 none hnoneStep
      inv := hmk_inv { s.host with now := eff } none (hostSameCore_refl _) ⟨rfl, rfl, rfl⟩ (by simpa using hinv.owed) rfl
        (by simpa using hinv.limit) (hinv.limitLeNow.trans heff_ge) (fun _ h => by cases h)
      count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
      core := hostSameCore_refl _, last6_until_eq := rfl
      icmp_len := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega
      owe_size := fun _ h => (nomatch h), slots_free := hslices }⟩


end NativePrepareExpire6

#print axioms ipNativeEvolvedInv_end_slot6

end StackGlue.Poll
