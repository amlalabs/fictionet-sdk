import StackProofs.Top.Glue.PollEntryIpConfiguredV6Error
import IpLayer.Lemmas.Expire

/-! Exact configured IPv6 `Ip.end_slot` (`ipConfiguredSendInv_end_slot6`) and
unified `Ip.expire` loop (`ipConfiguredSendInv_expire`) on `IpConfiguredSendInv`
with nonempty live static routes `r4`/`r6` and arbitrary legacy IPv4
reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredExpire6

variable {R MB : Usize}

private theorem step_bindE {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- Postcondition of `Ip.end_slot` on an expired IPv6 slot under `IpConfiguredSendInv`
with live static routes `r4`/`r6`. -/
structure ConfiguredEndSlot6Post
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (atIdx : Usize) (eff : U64) (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length)
    (h1 : Host (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (r1 : reasm.Reassembly (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (owe : Option StackBoundary.Frame) : Prop where
  run : Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 }
  inv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)),
          errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  core : HostSameCore { s.host with now := eff } h1
  last6_until_eq : h1.last6_until = s.host.last6_until
  icmp_len : h1.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f, owe = some f → f.bytes.length ≤ 1280
  slots_free : ∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }

/-- Exact `Ip.end_slot` on an expired IPv6 slot under `IpConfiguredSendInv` with
nonempty live static routes `r4`/`r6`. -/
theorem ipConfiguredSendInv_end_slot6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    {rcfg : HostConfig}
    (hrcfg_to : ∀ k, FictionetSpec.Ip.Host.timeout rcfg k = FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) k)
    (hreasm : ReasmInv (ipMem R MB) rcfg s.reasm q.reasm)
    (hmatch : SlotMatches rcfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent) :
    ∃ h1 r1 owe, ConfiguredEndSlot6Post c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe := by
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec (ipMem R MB) s.reasm atIdx hreasm.wf hat ss hss
  have hsl_slot_eq : ss.val[atIdx.val]'hvl_slot = sl := rfl; rw [hsl_slot_eq] at hslot_ok
  have hinv_eff := hinv.with_now eff heff_ge heff_lt
  obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
  obtain ⟨hss0, hbs0, hcnt_le, hblen, hswfs, hheld_m, huniq⟩ := hsl0
  have hss0_eq : ss0 = ss := Result.ok_injective (hss0.symm.trans hss); subst ss0
  have hbs0_eq : bs0 = bs := Result.ok_injective (hbs0.symm.trans hbs); subst bs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq
    have hh : sl.phase = .Held := (hheld_m atIdx.val hat).mpr heq.symm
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
  have hmk_inv : ∀ (h1 : _) (owe : Option StackBoundary.Frame),
      HostSameCore { s.host with now := eff } h1 →
      (h1.routes4 = s.host.routes4 ∧ h1.routes6 = s.host.routes6 ∧ h1.last6_until = s.host.last6_until) →
      Owes (ipMem R MB) h1.icmp (q.owed ++ owe.toList) →
      h1.icmp.size = s.host.icmp.size →
      LimitInv h1.limit (q.errors6 ++ (owe.map (fun _ => eff.val)).toList) →
      h1.limit.last.val ≤ eff.val →
      (∀ f, owe = some f → f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
        (r6 = [] → OwedFrameOk c e4 e6 g4 g6 (redirOf { s.host with now := eff }) f)) →
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { q.owe q.paths owe with
          reasm := qr', errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList } := by
    intro h1 owe hcore hroutes howes' hsz' hlim' hlast' hfok
    let q' := { q.owe q.paths owe with reasm := qr', errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
    have hnow1 : h1.now = eff := hcore.now
    have hcfg6_eq : q'.cfg6 (hostOf c e4 e6 g4 g6) = q.cfg6 (hostOf c e4 e6 g4 g6) := rfl
    exact {
      memLaws := hinv_eff.memLaws, cfgEq := hcore.config.trans hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk
      pmax := {
        payload4 := by show h1.payload_max.1.val = _; rw [hcore.payload_max]; exact hinv_eff.pmax.payload4
        payload6 := by show h1.payload_max.2.val = _; rw [hcore.payload_max]; exact hinv_eff.pmax.payload6
        mtu6_eq := by
          show (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = IpLayerPmtu.hostMtu6 h1
          rw [hcfg6_eq]; simp only [IpLayerPmtu.hostMtu6, hcore.link_mtu6_acquiring4.1, hcore.config]
          exact hinv_eff.pmax.mtu6_eq
        mtu6_floor := by rw [hcfg6_eq]; exact hinv_eff.pmax.mtu6_floor
        mtu6_le := by rw [hcfg6_eq]; exact hinv_eff.pmax.mtu6_le }
      addr4 := by rw [hcore.v4, hcore.v4_len]; exact hinv_eff.addr4
      addr6 := by rw [hcore.v6, hcore.v6_len]; exact hinv_eff.addr6
      groups4Len := by show h1.groups4_len.val ≤ 8; rw [hcore.groups4_len]; exact hinv_eff.groups4Len
      groups4Take := by show h1.groups4.val.take h1.groups4_len.val = g4; rw [hcore.groups4, hcore.groups4_len]; exact hinv_eff.groups4Take
      groups6Len := by show h1.groups6_len.val ≤ 8; rw [hcore.groups6_len]; exact hinv_eff.groups6Len
      groups6Take := by show h1.groups6.val.take h1.groups6_len.val = g6; rw [hcore.groups6, hcore.groups6_len]; exact hinv_eff.groups6Take
      cache := {
        last4Cache := fun d nh heq => by
          rw [hcore.last4] at heq; rw [hcore.redirect4_set]; exact hinv_eff.cache.last4Cache d nh heq
        last6Cache := fun src dst nh heq => by
          rw [hcore.last6] at heq; rw [hnow1, hroutes.2.2]; exact hinv_eff.cache.last6Cache src dst nh heq }
      last4Redir := by rw [hcore.redirect4_set, hcore.last4]; exact hinv_eff.last4Redir
      redirGateway := by rw [hcore.redirect4_set, hcore.redirect4_gw]; exact hinv_eff.redirGateway
      reasm := ⟨rcfg, hrcfg_to, hrinv1⟩
      owed := by simpa [q', Whole.State.owe] using howes'
      icmpCountHalf := by show h1.icmp.count.val + h1.icmp.count.val ≤ Usize.max; rw [hcore.icmp_count]; exact hinv_eff.icmpCountHalf
      icmpSizeMtu := by show c.mtu.val ≤ h1.icmp.size.val; rw [hsz']; exact hinv_eff.icmpSizeMtu
      icmpSizeMax := by show h1.icmp.size.val ≤ 65535; rw [hsz']; exact hinv_eff.icmpSizeMax
      owedWire := fun g hg => by
        simp only [Whole.State.owe, List.mem_append] at hg
        rcases hg with hg | hg
        · exact hinv_eff.owedWire g hg
        · cases owe with
          | none => simp at hg
          | some f => simp only [Option.toList, List.mem_singleton] at hg; subst g; exact ⟨(hfok f rfl).1, (hfok f rfl).2.1⟩
      owedOk6 := fun hr6 g hg hne => by
        rw [hostSameCore_redirOf hcore]
        simp only [Whole.State.owe, List.mem_append] at hg
        rcases hg with hg | hg
        · exact hinv_eff.owedOk6 hr6 g hg hne
        · cases owe with
          | none => simp at hg
          | some f => simp only [Option.toList, List.mem_singleton] at hg; subst g; exact (hfok f rfl).2.2 hr6
      limit := hlim', limit4 := by show h1.limit4.tokens.val ≤ 10; rw [hcore.limit4]; exact hinv_eff.limit4
      limitLeNow := by rw [hnow1]; exact hlast'
      nowBelowMax := by rw [hnow1]; exact heff_lt
      paths := by rw [hostSameCore_redirOf hcore]; simpa [q', Whole.State.owe] using hinv_eff.paths
      ident4Valid := by rw [hcore.ident4]; exact hinv_eff.ident4Valid
      ident4Clock := by rw [hcore.ident4, hnow1]; exact hinv_eff.ident4Clock
      ident4Deadline := by show h1.ident4_wake.val ≤ _; rw [hcore.ident4_wake, hnow1]; exact hinv_eff.ident4Deadline
      sent4Ids := by rw [hcore.ident4, hnow1]; simpa [q', Whole.State.owe] using hinv_eff.sent4Ids
      heldNone := by simpa [q', Whole.State.owe] using hinv_eff.heldNone
      anyIpOff := hinv_eff.anyIpOff
      routes4Len := by show h1.routes4_len.val ≤ 8; rw [hcore.routes4_len]; exact hinv_eff.routes4Len
      routes4Take := by show liveRoutes4 { s with host := h1, reasm := r1 } = r4; simp only [liveRoutes4, hroutes.1, hcore.routes4_len]; exact hinv_eff.routes4Take
      routes6Len := by show h1.routes6_len.val ≤ 8; rw [hcore.routes6_len]; exact hinv_eff.routes6Len
      routes6Take := by show liveRoutes6 { s with host := h1, reasm := r1 } = r6; simp only [liveRoutes6, hroutes.2.1, hcore.routes6_len]; exact hinv_eff.routes6Take
      expiry6Min := hinv_eff.expiry6Min, expiry4Min := hinv_eff.expiry4Min
      agedLe := by show q'.aged ≤ h1.now.val; rw [hnow1]; simpa [q', Whole.State.owe] using hinv_eff.agedLe
      slotsFrozen := by show q'.slots = r1.count.val; rw [hfree_post.count_eq]; simpa [q', Whole.State.owe] using hinv_eff.slotsFrozen
      ringFrozen := by show q'.ring = h1.icmp.count.val; rw [hcore.icmp_count]; simpa [q', Whole.State.owe] using hinv_eff.ringFrozen
      dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20; rw [hfree_post.data_max_eq]; exact hinv_eff.dataRoom
      reassemblyData4 := by show q'.reassembly_data4 = some r1.data_max.val; rw [hfree_post.data_max_eq]; simpa [q', Whole.State.owe] using hinv_eff.reassemblyData4
      sound := fun k0 r0 hm0 => hinv_eff.sound k0 r0 (List.mem_filter.mp hm0).1
      v4Live := fun s0 d0 p0 i0 r0 hm0 => hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1
      pmtu := by
        show Pmtu6Related (ipMem R MB) h1 q'.pmtu6Slots c.mtu.val q'.aged q'.paths.paths
        simpa only [Pmtu6Related, IpLayerPmtu.Pmtu6View, q', Whole.State.owe,
          hcore.pmtu6, hcore.path_mtu_entries, hcore.has_pmtu6, hcore.config] using hinv_eff.pmtu
      pmtu4 := by
        show Pmtu4Related (ipMem R MB) h1 q'.aged q'.pmtu4
        simpa only [Pmtu4Related, IpLayerPmtu.Pmtu4View, q', Whole.State.owe,
          hcore.pmtu4, hcore.path_mtu_entries, hcore.has_pmtu4, hcore.config] using hinv_eff.pmtu4
      acquiring4 := by show q'.acquiring4 = _; rw [hcore.link_mtu6_acquiring4.2]; simpa [q', Whole.State.owe] using hinv_eff.acquiring4
      sixLen := by show h1.six.len.val ≤ 8; rw [hcore.six]; exact hinv_eff.sixLen
      six := by show SixRel h1.six e6 c.gateway6 q'.six; rw [hcore.six]; simpa [q', Whole.State.owe] using hinv_eff.six
      sixValid := by rw [hcore.six]; exact hinv_eff.sixValid
      holdNone := by show r1.holding = r1.count; rw [hfree_post.holding_eq, hfree_post.count_eq]; exact hinv_eff.holdNone }
  let b1 : Bool := match sl.phase with | .Free => false | .Gathering => true | .Abandoned => false | .Held => false
  have hb1_ok : (match sl.phase with
      | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false) = ok b1 := by
    dsimp only [b1]; cases sl.phase <;> rfl
  have hend_body : Ip.end_slot (ipMem R MB) s atIdx eff =
      (if (b1 && (sl.head > 0#usize)) = true then do
         let h1 ← v6.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff
         ok { s with host := h1, reasm := r1 }
       else ok { s with host := { s.host with now := eff }, reasm := r1 }) := by
    unfold Ip.end_slot
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt]
    refine step_bindE hslot_ok ?_; refine step_bindE hb1_ok ?_
    by_cases hcond : (b1 && (sl.head > 0#usize)) = true
    · have hv6' : sl.key.version = .V6 := hv6
      simp only [hcond, ↓reduceIte, hv6']
      congr 1; funext h1; rw [hfree_ok, bind_ok]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfree_ok, bind_ok]
  have hk6 : ∃ sv dv iv, k = .v6 sv dv iv := by dsimp only [k]; unfold keyOf; rw [hv6]; exact ⟨_, _, _, rfl⟩
  by_cases hsend : (b1 && (sl.head > 0#usize)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsend
    obtain ⟨hb1_t, hhd_pos⟩ := hsend
    have hgath : sl.phase = .Gathering := by cases hp : sl.phase <;> simp [b1, hp] at hb1_t ⊢
    have hhd_pos_n : 0 < sl.head.val := by scalar_tac
    have hG := hmatch.gathering hgath
    obtain ⟨z, hz⟩ : ∃ z, r_ent.zero = some z := by
      cases hz0 : r_ent.zero with
      | none =>
        have h0 : sl.head.val = 0 := hG.head_zero_iff.mpr hz0
        omega
      | some z => exact ⟨z, rfl⟩
    have hzok := (hinv6 k r_ent hmem hk6).1 z hz
    obtain ⟨_, hhd128, _, hv6_m⟩ := hG.zero_kept z hz
    rw [hv6] at hv6_m
    obtain ⟨_, _, _, hzh_eq, hinv_eq, _, _⟩ := hv6_m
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
    obtain ⟨tail, htail_ok, htail_v, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sl.head, «end» := hz_end } unit
        (by show sl.head.val ≤ hz_end.val; omega) (by show hz_end.val ≤ unit.length; omega))
    dsimp only at htail_v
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
    have hzh_len : z.header.length = sl.head.val := by
      have := congrArg List.length hzh_eq; rw [List.length_set, wire_length, hhd_len] at this; exact this.symm
    have hinv_40 : 40 ≤ inv.length := by rw [hinv_l, ← hzh_len]; exact hzok.head40
    have hinv_v6 : v6Version (wire inv.val) = 6 := by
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
      have hzq_sl : (Array.to_slice sl.zero_quote).val = sl.zero_quote.val := by simp [Array.to_slice]
      have hzinv_cat : wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val) = z.invoking := by
        rw [wire_append, wire_append, hinv_eq_hd, hzq_sl, htail_eq_dat, hinv_eq]
      have hpre : z.invoking.take inv.length = wire inv.val := by
        rw [← hzinv_cat, List.append_assoc, wire_append, List.take_append_of_le_length (by rw [wire_length]),
          List.take_of_length_le (by rw [wire_length])]
      have hfix := (v6_fixed_header_prefix z.invoking inv.length hinv_40).version
      rw [hpre] at hfix; exact hfix.trans hzok.invV6
    obtain ⟨ou, hou_ok, _⟩ := ok_of_spec (Ipv6Upper.ipv6_upper tail sl.next 0#usize (tail.length + 1) (by omega))
    have hmono : s.host.limit.last.val / 100 ≤ eff.val / 100 :=
      Nat.div_le_div_right (hinv.limitLeNow.trans heff_ge)
    obtain ⟨h1, owe, hrep_ok, hcore', hroutes', hlast', howes', _, hsz', hlim', hpost'⟩ :=
      v6_report_time_exceeded_static_spec_3 { s.host with now := eff } q eff sl.cast
        hinv.memLaws hinv.cfgEq hinv.cfgOk hinv.addr6 hinv.routes6Len hinv.routes6Take
        hinv.owed hinv.icmpSizeMtu hinv.icmpCountHalf hinv.limit hmono inv (Array.to_slice sl.zero_quote) tail
        hinv_40 hinv_v6
    have hlast_le : h1.limit.last.val ≤ eff.val := hlast'.trans (max_le (hinv.limitLeNow.trans heff_ge) le_rfl)
    have hlen_le : h1.icmp.len.val ≤ s.host.icmp.len.val + 1 := by
      have h1l := howes'.frames_len; have h2l := hinv.owed.frames_len
      cases owe <;> simp at h1l <;> omega
    have mkReport : v6.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff = ok h1 →
        ∃ h1' r1' owe', ConfiguredEndSlot6Post c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1' r1' owe' := fun hto =>
      ⟨h1, r1, owe, {
        run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hto, bind_ok]
        inv := hmk_inv h1 owe hcore' hroutes' howes' hsz' hlim' hlast_le (fun f hf => ⟨(hpost' f hf).2.1, (hpost' f hf).2.2.1, (hpost' f hf).2.2.2⟩)
        count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
        core := hcore', last6_until_eq := hroutes'.2.2, icmp_len := hlen_le, owe_size := fun f hf => (hpost' f hf).1, slots_free := hslices }⟩
    have mkSilent6 : v6.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff = ok { s.host with now := eff } →
        ∃ h1' r1' owe', ConfiguredEndSlot6Post c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1' r1' owe' := fun hto =>
      ⟨{ s.host with now := eff }, r1, none, {
        run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hto, bind_ok]
        inv := hmk_inv { s.host with now := eff } none (hostSameCore_refl _) ⟨rfl, rfl, rfl⟩ (by simpa using hinv.owed) rfl
          (by simpa using hinv.limit) (hinv.limitLeNow.trans heff_ge) (fun _ h => by cases h)
        count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
        core := hostSameCore_refl _, last6_until_eq := rfl, icmp_len := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega, owe_size := fun _ h => (nomatch h), slots_free := hslices }⟩
    let rep : v6.Report6 := { error := .V6TimeExceeded 1#u8, group := false }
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
      refine step_bindE hslot_ok ?_; refine step_bindE hunit ?_; refine step_bindE hinv_ok ?_
      refine step_bindE hhz_ok ?_; refine step_bindE htail_ok ?_; refine step_bindE hou_ok ?_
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
    | none => exact mkReport (by rw [hto_eval]; exact hrep_ok)
    | some pr_up =>
      rcases pr_up with ⟨pr_u, up_u⟩; dsimp only at hto_eval
      by_cases h58 : pr_u = 58#u8
      · subst h58; rw [ite_eq_left rfl] at hto_eval
        by_cases hlt : up_u < Slice.len tail
        · rw [ite_eq_left hlt] at hto_eval
          obtain ⟨b_up, hb_ok, _⟩ := ok_of_spec (Slice.index_usize_spec tail up_u hlt)
          rw [hb_ok, bind_ok] at hto_eval
          by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true
          · rw [ite_eq_left hb] at hto_eval; exact mkSilent6 hto_eval
          · rw [ite_eq_right hb] at hto_eval; exact mkReport (hto_eval.trans hrep_ok)
        · rw [ite_eq_right hlt] at hto_eval; exact mkReport (hto_eval.trans hrep_ok)
      · rw [ite_eq_right h58] at hto_eval; exact mkReport (hto_eval.trans hrep_ok)
  · exact ⟨{ s.host with now := eff }, r1, none, {
      run := by rw [hend_body, ite_eq_right hsend]
      inv := hmk_inv { s.host with now := eff } none (hostSameCore_refl _) ⟨rfl, rfl, rfl⟩ (by simpa using hinv.owed) rfl
        (by simpa using hinv.limit) (hinv.limitLeNow.trans heff_ge) (fun _ h => by cases h)
      count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
      core := hostSameCore_refl _, last6_until_eq := rfl, icmp_len := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega, owe_size := fun _ h => (nomatch h), slots_free := hslices }⟩

end ConfiguredExpire6

#print axioms ipConfiguredSendInv_end_slot6

end StackGlue.Poll
