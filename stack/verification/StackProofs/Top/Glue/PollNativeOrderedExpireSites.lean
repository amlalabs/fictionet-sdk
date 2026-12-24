import StackProofs.Top.Glue.PollNativeOrderedExpireTimedOut
import IpLayer.Top.LaterClock

/-! The native IPv4 expiry call sites wired to the single shared ordered
`v4.timed_out` witness (`native_v4_timed_out_ordered`) with zero
`Routes4NoBcastTie`:
1. Prepare expiry (`ipNativeEvolvedInv_end_slot4_ordered` +
   `ipNativeEvolvedInv_end_slot4_ordered_of_cacheClean`),
2. Evolved `≥ 576` expiry (`end_slot4_evolved_ordered`),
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
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig}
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
    (hexp : r_ent.deadline ≤ eff.val)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl)
      (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h1 r1 owe ev, NativeOrderedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe ev := by
  let mem := ipMem R MB
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  have hk_v4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv := by unfold k keyOf; rw [hv4]; exact ⟨_, _, _, _, rfl⟩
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
    have hinv1 := hto_post.inv.with_reasm_filter4 hrinv1 hfree_post.count_eq hfree_post.data_max_eq hhold1_cnt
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
          refine (IpEvolvedStep.normal id { st.q with owed := st.q.owed ++ [], reasm := qr' } (by simp [Whole.Ev.Reconfig]) ?_)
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
            r0.deadline ≤ eff.val ∧
              (¬ ∃ n z, Finished r0 n z) ∧ _ ∧ _
          have expired : r_ent.deadline ≤ eff.val := hexp
          refine ⟨r_ent, hmem, hk_v4, expired, hunf, ?_, by dsimp only [qr']; rw [hheld_eq]⟩
          rw [hhc]
          rcases hto_post.reply with ⟨rfl, hsil⟩ | hrep
          · left; refine ⟨rfl, ?_⟩
            rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hown | hnoexp⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
            · exact False.elim (hown_case ⟨rfl, z, hz, hown⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr hnoexp⟩))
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
        hinv_eff.with_reasm_filter4 hrinv1 hfree_post.count_eq hfree_post.data_max_eq hhold1_cnt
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
        have expired : r_ent.deadline ≤ eff.val := hexp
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
    (hmtu0 : c.mtu = c₀.mtu)
    (hClean : IpNativeStaticRoutes4CacheClean r4 s q.paths)
    {rCfg : HostConfig}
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
    (hexp : r_ent.deadline ≤ eff.val)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl)
      (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h1 r1 owe ev, NativeOrderedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe ev :=
  ipNativeEvolvedInv_end_slot4_ordered (plain4 := plain4) hinv hmtu0 hClean.noStaleRoute4 hreasm atIdx eff
    heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv4 r_ent hmem hunf hexp hmatch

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
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig}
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
    (hexp : r_ent.deadline ≤ eff.val)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl)
      (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h1 r1 owe ev, EvolvedOrderedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s q atIdx eff
      (keyOf (ss.val[atIdx.val]'hvl).key) h1 r1 owe ev := by
  have h576 : 576 ≤ c.mtu.val := by have hge := hinv.cfgOk.mtu_ge; split at hge <;> omega
  obtain ⟨h1, r1, owe, ev, p⟩ := ipNativeEvolvedInv_end_slot4_ordered (plain4 := plain4) hinv.toNative hmtu0 hns
    hreasm atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv4 r_ent hmem hunf hexp hmatch
  exact ⟨h1, r1, owe, ev, {
    run := p.run, ev_kind := p.ev_kind
    step := fun st hhc hr4 hr6 hq =>
      p.step st hhc hr4 hr6 hq
    inv := p.inv.toEvolved (Or.inl h576), count := p.count, data_max := p.data_max
    holding := p.holding, now_eq := p.now_eq, limit_last := p.limit_last
    config_eq := p.config_eq, redir_eq := p.redir_eq }⟩

/-- Empty-route (`r4 = []`) legacy projection from `NativeOrderedEndSlot4Post`
to `IpEvolvedStep`. -/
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
    IpEvolvedStep c₀ st ev
      { st with q := { q with
          owed := q.owed ++ owe,
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } } :=
  (ipOrderedEvolvedStep_nil_iff hr4).mp (p.step st hhc hr4 hr6 hq)

/-- `Routes4NoBcastTie` legacy projection from `NativeOrderedEndSlot4Post` to
`IpEvolvedStep`. -/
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
    IpEvolvedStep c₀ st ev
      { st with q := { q with
          owed := q.owed ++ owe,
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } } :=
  ipOrderedEvolvedStep_to_evolved_of_noBcastTie hhc (by rw [he4, hr4]; exact htie)
    (p.step st (by rw [hhc, he4]) hr4 hr6 hq)

end OrderedExpireSites

#print axioms ipNativeEvolvedInv_end_slot4_ordered
#print axioms ipNativeEvolvedInv_end_slot4_ordered_of_cacheClean
#print axioms end_slot4_evolved_ordered
#print axioms NativeOrderedEndSlot4Post.to_legacy_step_of_empty_r4
#print axioms NativeOrderedEndSlot4Post.to_legacy_step_of_noBcastTie

end StackGlue.Poll
