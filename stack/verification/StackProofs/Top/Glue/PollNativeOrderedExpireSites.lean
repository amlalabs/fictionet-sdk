import StackProofs.Top.Glue.PollNativeOrderedExpireTimedOut
import IpLayer.Top.LaterClock

/-! All three native IPv4 expiry call sites wired to the single shared ordered
`v4.timed_out` witness (`native_v4_timed_out_ordered`) with zero
`Routes4NoBcastTie`:
1. Prepare expiry (`ipNativeEvolvedInv_end_slot4_ordered` +
   `ipNativeEvolvedInv_end_slot4_ordered_of_cacheClean`),
2. Evolved `≥ 576` expiry (`end_slot4_evolved_ordered`,
   `expire_key4_evolved_ordered`),
3. Low-MTU `68..575` fragment expiry (`end_slot4_native_ordered`,
   `expire_key4_native_ordered`),
plus exact empty-route (`r4 = []`) and `Routes4NoBcastTie` legacy projections. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section OrderedExpireSites

variable {R MB : Usize}

private abbrev IpReasmOrdV4 (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

private theorem ord_site_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- Shared native `Ip.end_slot` on an expired active IPv4 slot across all
`68..65535` device MTUs (serving both the prepare expiry site and the low-MTU
fragment expiry site) with zero `Routes4NoBcastTie`. -/
theorem ipNativeEvolvedInv_end_slot4_ordered
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hmtu0 : c.mtu = c₀.mtu) (htimeout0 : c.reassembly_timeout_ms = c₀.reassembly_timeout_ms)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig}
    (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl)
      (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h1 r1 owe ev, NativeOrderedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe ev := by
  let mem := ipMem R MB
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  have hk_v4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv := by unfold k keyOf; rw [hv4]; exact ⟨_, _, _, _, rfl⟩
  have hev_to : evolvedTimeout c₀ k = timeout (hostOf c e4 e6 g4 g6) k := by
    obtain ⟨sv, dv, pv, iv, hk⟩ := hk_v4
    rw [hk]; simp [evolvedTimeout, timeout, hostOf, RfcFormIpReading.ipHostOf, htimeout0]
  have hexp_ev : r_ent.first + evolvedTimeout c₀ k ≤ eff.val := by rw [hev_to]; exact hexp
  obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl_slot_eq : ss.val[atIdx.val]'hvl_slot = sl := rfl
  rw [hsl_slot_eq] at hslot_ok
  have hinv_eff := hinv.with_now heff_ge heff_lt
  obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
  obtain ⟨hss0, hbs0, hcnt_le, hblen, hswfs, hheld_m, huniq⟩ := hsl0
  have hss0_eq : ss0 = ss := Result.ok_injective (hss0.symm.trans hss); subst ss0
  have hbs0_eq : bs0 = bs := Result.ok_injective (hbs0.symm.trans hbs); subst bs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq; have hh : sl.phase = .Held := (hheld_m atIdx.val hat).mpr heq.symm
    change sl.phase.isActive = true at hsl_act; rw [hh] at hsl_act; cases hsl_act
  obtain ⟨hvl_f, r1, hfree_post⟩ := reasm_free_spec mem rCfg s.reasm q.reasm atIdx hreasm hat hhold_ne ss hss
  obtain ⟨r1', hfwf⟩ := reasm_free_wf_spec mem s.reasm atIdx hreasm.wf.laws hreasm.wf.dataMaxBound
    hreasm.wf.dataMaxAligned hreasm.wf.holdingBound hat hhold_ne
    ⟨ss, bs, hss, hbs, hcnt_le, hblen, hswfs, fun i hi _ => hheld_m i hi, huniq⟩
  have hr1_eq : r1' = r1 := Result.ok_injective (hfwf.ok_eq.symm.trans hfree_post.ok_eq); subst r1'
  obtain ⟨ss1, bs1, hsl1⟩ := hfwf.wf.memSlices
  obtain ⟨_, _, _, hss1_set, _⟩ := hfwf.slices_after ss bs ss1 bs1 hss hbs hsl1.slots_ref hsl1.memory_ref
  have hslices : ∀ ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
      ss'.val = ss.val.set atIdx.val { sl with phase := .Free } := by
    intro ss' h'; rw [hsl1.slots_ref, Result.ok.injEq] at h'; subst h'; exact hss1_set hvl
  have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
      q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) = qr' := by
    have : ss.val[atIdx.val]'hvl_f = sl := rfl; rw [this, hsl_act]; rfl
  have hrinv1 : ReasmInv mem rCfg r1 qr' := by rw [← hqr'_eq]; exact hfree_post.inv
  have hhold1_cnt : r1.holding = r1.count := by rw [hfree_post.holding_eq, hfree_post.count_eq]; exact hinv.holdNone
  have hheld_eq : (if q.held = some k then none else q.held) = q.held := by rw [hinv.heldNone]; simp
  let b1 : Bool := match sl.phase with | .Gathering => true | _ => false
  have hb1_ok : (match sl.phase with | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false) = ok b1 := by
    dsimp only [b1]; cases sl.phase <;> rfl
  by_cases hsend : (b1 && (sl.head > 0#usize)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsend
    obtain ⟨hb1_t, hhd_pos⟩ := hsend
    have hgath : sl.phase = .Gathering := by cases hp : sl.phase <;> simp [b1, hp] at hb1_t ⊢
    obtain ⟨h1, owe, hto_post⟩ := native_v4_timed_out_ordered (plain4 := plain4) hinv_eff hmtu0 (by simpa [redirOf] using hns)
      hreasm atIdx eff hat ss bs hss hbs hvl hgath (by scalar_tac) hv4 k r_ent hmatch
    have hinv1 := hto_post.inv.with_reasm_filter4 hto hrinv1 hfree_post.count_eq hfree_post.data_max_eq hhold1_cnt
    have hrun_end : Ip.end_slot mem s atIdx eff = ok { s with host := h1, reasm := r1 } := by
      have hto_run : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok h1 := hto_post.run
      have hv4' : sl.key.version = .V4 := hv4
      unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
      refine ord_site_bind hslot_ok (ord_site_bind hb1_ok ?_)
      have hcond : (b1 && (sl.head > 0#usize)) = true := by simp [hb1_t, hhd_pos]
      simp only [hcond, ↓reduceIte, hv4']
      exact ord_site_bind hto_run (ord_site_bind hfree_post.ok_eq rfl)
    by_cases hown_case : owe = [] ∧ ∃ z, r_ent.zero = some z ∧
        (hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true
    · obtain ⟨rfl, z, hz, hown⟩ := hown_case
      refine ⟨h1, r1, [], .normal (.expireReasm4 eff.val k []), {
        run := hrun_end, ev_kind := Or.inr ⟨rfl, rfl⟩
        silent := ⟨rfl, rfl, rfl, rfl, rfl⟩
        step := fun st hhc _ _ hq => by
          subst hq
          refine ⟨{ st.q with owed := st.q.owed ++ [], reasm := qr' },
            (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
          change Whole.Step (st.hostConfig c₀) ipChoices st.q (.expireReasm4 eff.val k []) _
          rw [hhc]
          exact ⟨r_ent, hmem, hk_v4, hexp, hunf,
            Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl (Or.inr hown)⟩))⟩, by simp [qr', hheld_eq]⟩
        inv := hinv1, count := hfree_post.count_eq, data_max := hfree_post.data_max_eq
        holding := hfree_post.holding_eq, now_eq := hto_post.now_eq
        want_wake := hto_post.want_wake, ident4_wake := hto_post.ident4_wake
        limit_last := hto_post.limit_last, last6_eq := hto_post.last6_eq
        last6_until_eq := hto_post.last6_until_eq, pmtu6_eq := hto_post.pmtu6_eq
        has_pmtu6_eq := hto_post.has_pmtu6_eq, path_mtu_entries_eq := hto_post.path_mtu_entries_eq
        payload_max_eq := hto_post.payload_max_eq, config_eq := hto_post.config_eq
        redir_eq := hto_post.redir_eq, icmp_count := hto_post.icmp_count
        icmp_len := hto_post.icmp_len, owe_size := hto_post.owe_size
        slots_free := hslices }⟩
    · refine ⟨h1, r1, owe, .configuredExpire4 eff.val k owe, {
        run := hrun_end, ev_kind := Or.inl rfl
        silent := ⟨rfl, rfl, rfl, rfl, rfl⟩
        step := fun st hhc hr4 hr6 hq => by
          subst hq hr4 hr6
          show ∃ r0, (k, r0) ∈ st.q.reasm ∧ (∃ sv dv pv iv, k = .v4 sv dv pv iv) ∧
            r0.first + evolvedTimeout (st.settings c₀) k ≤ eff.val ∧
              (¬ ∃ n z, Finished r0 n z) ∧ _ ∧ _
          have expired : r_ent.first + evolvedTimeout (st.settings c₀) k ≤ eff.val := by
            rwa [← st.timeout_eq, hhc, ← hev_to]
          refine ⟨r_ent, hmem, hk_v4, expired, hunf, ?_, by dsimp only [qr']; rw [hheld_eq]⟩
          rw [hhc]
          rcases hto_post.reply with ⟨rfl, hsil⟩ | hrep
          · left; refine ⟨rfl, ?_⟩
            rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hown | hnsil | hnoexp⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
            · exact False.elim (hown_case ⟨rfl, z, hz, hown⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl hnsil)⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr hnoexp)⟩))
          · exact Or.inr hrep
        inv := hinv1, count := hfree_post.count_eq, data_max := hfree_post.data_max_eq
        holding := hfree_post.holding_eq, now_eq := hto_post.now_eq
        want_wake := hto_post.want_wake, ident4_wake := hto_post.ident4_wake
        limit_last := hto_post.limit_last, last6_eq := hto_post.last6_eq
        last6_until_eq := hto_post.last6_until_eq, pmtu6_eq := hto_post.pmtu6_eq
        has_pmtu6_eq := hto_post.has_pmtu6_eq, path_mtu_entries_eq := hto_post.path_mtu_entries_eq
        payload_max_eq := hto_post.payload_max_eq, config_eq := hto_post.config_eq
        redir_eq := hto_post.redir_eq, icmp_count := hto_post.icmp_count
        icmp_len := hto_post.icmp_len, owe_size := hto_post.owe_size
        slots_free := hslices }⟩
  · have hcond_f : (b1 && (sl.head > 0#usize)) = false := Bool.eq_false_iff.mpr hsend
    let h1 : StackHost R MB := { s.host with now := eff }
    have hinv1 : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { q with owed := q.owed ++ [], reasm := qr' } := by
      simpa only [List.append_nil] using
        hinv_eff.with_reasm_filter4 hto hrinv1 hfree_post.count_eq hfree_post.data_max_eq hhold1_cnt
    have hno_reply : r_ent.zero = none ∨ r_ent.abandoned = true := by
      rcases hmatch.phaseMatch with ⟨hgath, _⟩ | ⟨hab, hrab⟩
      · have hhd0 : sl.head.val = 0 := by
          have hb1t : b1 = true := by dsimp only [b1]; rw [hgath]
          rw [hb1t, Bool.true_and] at hcond_f
          have : ¬ (0 < sl.head.val) := by simpa [decide_eq_false_iff_not] using hcond_f
          omega
        exact Or.inl ((hmatch.gathering hgath).head_zero_iff.mp hhd0)
      · exact Or.inr hrab
    refine ⟨h1, r1, [], .configuredExpire4 eff.val k [], {
      run := by
        unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
        refine ord_site_bind hslot_ok (ord_site_bind hb1_ok ?_)
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact ord_site_bind hfree_post.ok_eq rfl
      ev_kind := Or.inl rfl
      silent := ⟨rfl, rfl, rfl, rfl, rfl⟩
      step := fun st hhc hr4 hr6 hq => by
        subst hq hr4 hr6
        have expired : r_ent.first + evolvedTimeout (st.settings c₀) k ≤ eff.val := by
          rwa [← st.timeout_eq, hhc, ← hev_to]
        exact ⟨r_ent, hmem, hk_v4, expired, hunf, Or.inl ⟨rfl, hno_reply.imp id Or.inl⟩,
          by dsimp only [qr']; rw [hheld_eq]⟩
      inv := hinv1, count := hfree_post.count_eq, data_max := hfree_post.data_max_eq
      holding := hfree_post.holding_eq, now_eq := rfl, want_wake := rfl, ident4_wake := rfl
      limit_last := rfl, last6_eq := rfl, last6_until_eq := rfl, pmtu6_eq := rfl
      has_pmtu6_eq := rfl, path_mtu_entries_eq := rfl, payload_max_eq := rfl, config_eq := rfl
      redir_eq := rfl, icmp_count := rfl, icmp_len := Nat.le_succ _
      owe_size := fun _ hf => (nomatch hf)
      slots_free := hslices }⟩

/-- Site 1 (Prepare expiry) wrapper taking Redirect-only cleanliness
`IpNativeStaticRoutes4CacheClean` (zero `Routes4NoBcastTie`). -/
theorem ipNativeEvolvedInv_end_slot4_ordered_of_cacheClean
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hmtu0 : c.mtu = c₀.mtu) (htimeout0 : c.reassembly_timeout_ms = c₀.reassembly_timeout_ms)
    (hClean : IpNativeStaticRoutes4CacheClean r4 s q.paths)
    {rCfg : HostConfig}
    (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl)
      (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h1 r1 owe ev, NativeOrderedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe ev :=
  ipNativeEvolvedInv_end_slot4_ordered (plain4 := plain4) hinv hmtu0 htimeout0 hClean.noStaleRoute4 hto hreasm atIdx eff
    heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv4 r_ent hmem hunf hexp hmatch

/-- Shared ordered postcondition of `Ip.expire_key` on a `.V4` key across all
`68..65535` device MTUs, emitting `IpNativeOrderedEvolvedStep`. -/
structure NativeOrderedExpireKey4Post
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (key : reasm.Key) (eff : U64)
    (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List IpEvolvedEv) : Prop where
  run : Ip.expire_key (ipMem R MB) s key eff = ok s1
  pre_cases :
    (pre = [] ∧ s1 = s ∧ q0 = q) ∨
    (∃ owe ev, pre = [ev] ∧
      (ev = .configuredExpire4 eff.val (keyOf key) owe ∨ (owe = [] ∧ ev = .normal (.expireReasm4 eff.val (keyOf key) []))) ∧
      (∀ (st : IpEvolvedState),
        st.hostConfig c₀ = hostOf c e4 e6 g4 g6 →
        st.routes4 = r4 → st.routes6 = r6 → st.q = q →
        IpNativeOrderedEvolvedStep c₀ st ev { st with q := q0 }) ∧
      s1.host.now = eff ∧ q0.sent4 = q.sent4 ∧ q0.paths = q.paths ∧ redirOf s1.host = redirOf s.host)
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q0
  v6_entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  now_ge : s.host.now.val ≤ s1.host.now.val
  now_le : s1.host.now.val ≤ eff.val
  limit_last : s1.host.limit.last = s.host.limit.last
  sent4 : q0.sent4 = q.sent4
  paths_eq : q0.paths = q.paths
  redir_eq : redirOf s1.host = redirOf s.host
  unexpired : ∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.first + timeout (hostOf c e4 e6 g4 g6) (keyOf key)
  reasm_subset : ∀ e ∈ q0.reasm, e ∈ q.reasm

/-- Site 3 (Low-MTU / full-range `Ip.expire_key`) ordered theorem with zero
`Routes4NoBcastTie`. -/
theorem expire_key4_native_ordered
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hmtu0 : c.mtu = c₀.mtu) (htimeout0 : c.reassembly_timeout_ms = c₀.reassembly_timeout_ms)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv4 : key.version = .V4)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ s1 q0 pre, NativeOrderedExpireKey4Post c₀ c e4 e6 r4 r6 g4 g6 s q key eff s1 q0 pre := by
  let mem := ipMem R MB
  obtain ⟨rCfg, hto, hreasm⟩ := hinv.reasm
  obtain ⟨ss, bs, idx, hfind⟩ := reasm_find_spec mem rCfg s.reasm q.reasm key hreasm hcanon
  by_cases hlt : idx.val < s.reasm.count.val
  · obtain ⟨hvl, r_ent, hact, hkey, hmemq, hmatch⟩ := hfind.found hlt
    obtain ⟨ss', bs', hvl', b, hexp⟩ := reasm_expired_spec mem rCfg s.reasm q.reasm idx eff hreasm hlt
    have hss_eq : ss = ss' := Result.ok_injective (hfind.slots_ref.symm.trans hexp.slots_ref)
    have hbs_eq : bs = bs' := Result.ok_injective (hfind.memory_ref.symm.trans hexp.memory_ref)
    subst hss_eq; subst hbs_eq
    cases b with
    | false =>
      have hnot : ¬ ((ss.val[idx.val]'hvl').phase.isActive = true ∧
          (ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
        fun h => by have := hexp.expired_iff.mpr h; cases this
      refine ⟨s, q, [], {
        run := by
          unfold Ip.expire_key; refine ord_site_bind hfind.ok_eq ?_
          simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
          exact ord_site_bind hexp.ok_eq (by simp)
        pre_cases := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, v6_entries := hinv6
        count := rfl, data_max := rfl, holding := rfl, now_ge := le_refl _, now_le := heff_ge
        limit_last := rfl, sent4 := rfl, paths_eq := rfl, redir_eq := rfl
        unexpired := fun r hr => by
          have hq_eq : r = r_ent := pairwise_unique_val hreasm.pairwise hr hmemq; subst hq_eq
          have h1 := hmatch.firstEq; have h2 := hmatch.timeoutEq; rw [hto (keyOf key)] at h2
          have hn2 : ¬ ((ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
            fun h => hnot ⟨hact, h⟩
          omega
        reasm_subset := fun _ h => h }⟩
    | true =>
      obtain ⟨hsl_act, hdead_le⟩ := hexp.expired_iff.mp rfl
      have hv4' : (ss.val[idx.val]'hvl').key.version = .V4 := by rw [hkey]; exact hv4
      have hmatch' : SlotMatches rCfg s.reasm.data_max.val bs idx.val (ss.val[idx.val]'hvl')
          (keyOf (ss.val[idx.val]'hvl').key) r_ent := by simpa [hkey] using hmatch
      have hexp_r : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[idx.val]'hvl').key) ≤ eff.val := by
        have h1 := hmatch'.firstEq; have h2 := hmatch'.timeoutEq; rw [hto] at h2; omega
      obtain ⟨h1, r1, owe, ev, hend⟩ := ipNativeEvolvedInv_end_slot4_ordered (plain4 := plain4) hinv hmtu0 htimeout0 hns hto hreasm idx eff
        heff_ge heff_lt hlt ss bs hfind.slots_ref hfind.memory_ref hvl' hsl_act hv4' r_ent
        (by rw [hkey]; exact hmemq) (hunf _ hmemq) hexp_r hmatch'
      let qr' := q.reasm.filter (fun p => decide (p.1 ≠ keyOf key))
      have hqr'_eq : q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[idx.val]'hvl').key)) = qr' := by rw [hkey]
      refine ⟨{ s with host := h1, reasm := r1 }, { q with owed := q.owed ++ owe, reasm := qr' }, [ev], {
        run := by
          unfold Ip.expire_key; refine ord_site_bind hfind.ok_eq ?_
          simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
          refine ord_site_bind hexp.ok_eq ?_; simp only [↓reduceIte]; exact hend.run
        pre_cases := Or.inr ⟨owe, ev, rfl, by rw [← hkey]; exact hend.ev_kind, fun st hhc hr4 hr6 hq => by
          have hst := hend.step st hhc hr4 hr6 hq; rw [hqr'_eq] at hst; exact hst,
          hend.now_eq, rfl, rfl, hend.redir_eq⟩
        inv := by rw [← hqr'_eq]; exact hend.inv
        v6_entries := fun k0 r0 hm hk0 => hinv6 k0 r0 (List.mem_filter.mp hm).1 hk0
        count := hend.count, data_max := hend.data_max, holding := hend.holding
        now_ge := by rw [hend.now_eq]; exact heff_ge, now_le := by rw [hend.now_eq]
        limit_last := hend.limit_last, sent4 := rfl, paths_eq := rfl, redir_eq := hend.redir_eq
        unexpired := fun r hr => by simp only [qr', List.mem_filter, decide_eq_true_eq] at hr; exact absurd rfl hr.2
        reasm_subset := fun _ he => (List.mem_filter.mp he).1 }⟩
  · have hge : s.reasm.count.val ≤ idx.val := Nat.le_of_not_lt hlt
    have hlt_f : ¬ (idx < s.reasm.count) := by scalar_tac
    refine ⟨s, q, [], {
      run := by unfold Ip.expire_key; refine ord_site_bind hfind.ok_eq ?_; simp [hlt_f]
      pre_cases := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, v6_entries := hinv6
      count := rfl, data_max := rfl, holding := rfl, now_ge := le_refl _, now_le := heff_ge
      limit_last := rfl, sent4 := rfl, paths_eq := rfl, redir_eq := rfl
      unexpired := fun r hr => False.elim (hfind.missing (UScalar.eq_of_val_eq (Nat.le_antisymm hfind.le_count hge)) r hr)
      reasm_subset := fun _ h => h }⟩

/-- Site 2 (`≥ 576` evolved) postcondition of `Ip.end_slot` emitting
`IpOrderedEvolvedStep` with zero `Routes4NoBcastTie`. -/
structure EvolvedOrderedEndSlot4Post
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (atIdx : Usize) (eff : U64) (k : Key)
    (h1 : StackHost R MB) (r1 : IpReasmOrdV4 R MB) (owe : List StackBoundary.Frame) (ev : IpEvolvedEv) : Prop where
  run : Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 }
  ev_kind : ev = .configuredExpire4 eff.val k owe ∨ (owe = [] ∧ ev = .normal (.expireReasm4 eff.val k []))
  step : ∀ (st : IpEvolvedState),
    st.hostConfig c₀ = hostOf c e4 e6 g4 g6 →
    st.routes4 = r4 → st.routes6 = r6 → st.q = q →
    IpOrderedEvolvedStep c₀ st ev
      { st with q := { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) } }
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
    { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  now_eq : h1.now = eff
  limit_last : h1.limit.last = s.host.limit.last
  config_eq : h1.config = s.host.config
  redir_eq : redirOf h1 = redirOf s.host

/-- Site 2 (`≥ 576` evolved) `Ip.end_slot` ordered theorem derived directly from
the shared `ipNativeEvolvedInv_end_slot4_ordered` witness (zero `Routes4NoBcastTie`). -/
theorem end_slot4_evolved_ordered
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hmtu0 : c.mtu = c₀.mtu) (htimeout0 : c.reassembly_timeout_ms = c₀.reassembly_timeout_ms)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig}
    (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl)
      (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h1 r1 owe ev, EvolvedOrderedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s q atIdx eff
      (keyOf (ss.val[atIdx.val]'hvl).key) h1 r1 owe ev := by
  have h576 : 576 ≤ c.mtu.val := by have hge := hinv.cfgOk.mtu_ge; split at hge <;> omega
  have h96 : 96 ≤ c₀.mtu.val := by rw [← hmtu0]; omega
  obtain ⟨h1, r1, owe, ev, p⟩ := ipNativeEvolvedInv_end_slot4_ordered (plain4 := plain4) hinv.toNative hmtu0 htimeout0 hns
    hto hreasm atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv4 r_ent hmem hunf hexp hmatch
  exact ⟨h1, r1, owe, ev, {
    run := p.run, ev_kind := p.ev_kind
    step := fun st hhc hr4 hr6 hq =>
      (ipNativeOrderedEvolvedStep_iff_ordered_of_ge_96 h96 _ _ _).mp (p.step st hhc hr4 hr6 hq)
    inv := p.inv.toEvolved (Or.inl h576), count := p.count, data_max := p.data_max
    holding := p.holding, now_eq := p.now_eq, limit_last := p.limit_last
    config_eq := p.config_eq, redir_eq := p.redir_eq }⟩

/-- Site 2 (`≥ 576` evolved) postcondition of `Ip.expire_key` emitting
`IpOrderedEvolvedStep` with zero `Routes4NoBcastTie`. -/
structure EvolvedOrderedExpireKey4Post
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (key : reasm.Key) (eff : U64)
    (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List IpEvolvedEv) : Prop where
  run : Ip.expire_key (ipMem R MB) s key eff = ok s1
  pre_cases :
    (pre = [] ∧ s1 = s ∧ q0 = q) ∨
    (∃ owe ev, pre = [ev] ∧
      (ev = .configuredExpire4 eff.val (keyOf key) owe ∨ (owe = [] ∧ ev = .normal (.expireReasm4 eff.val (keyOf key) []))) ∧
      (∀ (st : IpEvolvedState),
        st.hostConfig c₀ = hostOf c e4 e6 g4 g6 →
        st.routes4 = r4 → st.routes6 = r6 → st.q = q →
        IpOrderedEvolvedStep c₀ st ev { st with q := q0 }) ∧
      s1.host.now = eff ∧ q0.sent4 = q.sent4 ∧ q0.paths = q.paths ∧ redirOf s1.host = redirOf s.host)
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q0
  v6_entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  now_ge : s.host.now.val ≤ s1.host.now.val
  now_le : s1.host.now.val ≤ eff.val
  limit_last : s1.host.limit.last = s.host.limit.last
  sent4 : q0.sent4 = q.sent4
  paths_eq : q0.paths = q.paths
  redir_eq : redirOf s1.host = redirOf s.host
  unexpired : ∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.first + timeout (hostOf c e4 e6 g4 g6) (keyOf key)
  reasm_subset : ∀ e ∈ q0.reasm, e ∈ q.reasm

/-- Site 2 (`≥ 576` evolved) `Ip.expire_key` ordered theorem derived directly
from `expire_key4_native_ordered` (zero `Routes4NoBcastTie`). -/
theorem expire_key4_evolved_ordered
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hmtu0 : c.mtu = c₀.mtu) (htimeout0 : c.reassembly_timeout_ms = c₀.reassembly_timeout_ms)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv4 : key.version = .V4)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ s1 q0 pre, EvolvedOrderedExpireKey4Post c₀ c e4 e6 r4 r6 g4 g6 s q key eff s1 q0 pre := by
  have h576 : 576 ≤ c.mtu.val := by have hge := hinv.cfgOk.mtu_ge; split at hge <;> omega
  have h96 : 96 ≤ c₀.mtu.val := by rw [← hmtu0]; omega
  obtain ⟨s1, q0, pre, p⟩ := expire_key4_native_ordered (plain4 := plain4) hinv.toNative hinv6 hunf hmtu0 htimeout0 hns
    key hcanon hv4 eff heff_ge heff_lt
  refine ⟨s1, q0, pre, {
    run := p.run, inv := p.inv.toEvolved (Or.inl h576), v6_entries := p.v6_entries
    count := p.count, data_max := p.data_max, holding := p.holding
    now_ge := p.now_ge, now_le := p.now_le, limit_last := p.limit_last
    sent4 := p.sent4, paths_eq := p.paths_eq, redir_eq := p.redir_eq
    unexpired := p.unexpired, reasm_subset := p.reasm_subset
    pre_cases := ?_ }⟩
  rcases p.pre_cases with hnil | ⟨owe, ev, hpre, hkind, hstep, hrest⟩
  · exact Or.inl hnil
  · exact Or.inr ⟨owe, ev, hpre, hkind, fun st hhc hr4 hr6 hq =>
      (ipNativeOrderedEvolvedStep_iff_ordered_of_ge_96 h96 _ _ _).mp (hstep st hhc hr4 hr6 hq), hrest⟩

/-- Empty-route (`r4 = []`) legacy projection from `NativeOrderedEndSlot4Post`
to `IpNativeEvolvedStep`. -/
theorem NativeOrderedEndSlot4Post.to_legacy_step_of_empty_r4
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {atIdx : Usize} {eff : U64} {ss : Slice reasm.Slot} {hvl : atIdx.val < ss.val.length}
    {h1 : StackHost R MB} {r1 : IpReasmOrdV4 R MB} {owe : List StackBoundary.Frame} {ev : IpEvolvedEv}
    (p : NativeOrderedEndSlot4Post c₀ c e4 e6 [] r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe ev)
    (st : IpEvolvedState)
    (hhc : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hr4 : st.routes4 = []) (hr6 : st.routes6 = r6) (hq : st.q = q) :
    IpNativeEvolvedStep c₀ st ev
      { st with q := { q with
          owed := q.owed ++ owe,
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } } :=
  (ipNativeOrderedEvolvedStep_nil_iff hr4).mp (p.step st hhc hr4 hr6 hq)

/-- `Routes4NoBcastTie` legacy projection from `NativeOrderedEndSlot4Post` to
`IpNativeEvolvedStep`. -/
theorem NativeOrderedEndSlot4Post.to_legacy_step_of_noBcastTie
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {atIdx : Usize} {eff : U64} {ss : Slice reasm.Slot} {hvl : atIdx.val < ss.val.length}
    {h1 : StackHost R MB} {r1 : IpReasmOrdV4 R MB} {owe : List StackBoundary.Frame} {ev : IpEvolvedEv}
    (p : NativeOrderedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe ev)
    (st : IpEvolvedState)
    (hhc : st.hostConfig c₀ = hostOf c st.addrs4 e6 g4 g6)
    (he4 : st.addrs4 = e4) (hr4 : st.routes4 = r4) (hr6 : st.routes6 = r6) (hq : st.q = q)
    (htie : Routes4NoBcastTie e4 r4) :
    IpNativeEvolvedStep c₀ st ev
      { st with q := { q with
          owed := q.owed ++ owe,
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } } :=
  ipNativeOrderedEvolvedStep_to_native_of_noBcastTie hhc (by rw [he4, hr4]; exact htie)
    (p.step st (by rw [hhc, he4]) hr4 hr6 hq)

end OrderedExpireSites

#print axioms ipNativeEvolvedInv_end_slot4_ordered
#print axioms ipNativeEvolvedInv_end_slot4_ordered_of_cacheClean
#print axioms expire_key4_native_ordered
#print axioms end_slot4_evolved_ordered
#print axioms expire_key4_evolved_ordered
#print axioms NativeOrderedEndSlot4Post.to_legacy_step_of_empty_r4
#print axioms NativeOrderedEndSlot4Post.to_legacy_step_of_noBcastTie

end StackGlue.Poll
