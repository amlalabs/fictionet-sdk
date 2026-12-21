import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragExpire
import IpLayer.Top.LaterClock

/-! Native `Ip.end_slot` and `Ip.expire_key` for IPv4 reassembly keys directly
on `IpNativeEvolvedInv` across all `68..65535` device MTUs, producing exact
`IpNativeEvolvedStep.configuredExpire4` transitions under `NoStaleRoute4` and
`Routes4NoBcastTie`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeLowMtuV4FragExpireKey

variable {R MB : Usize}

private abbrev IpReasmLowV4 (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

private theorem ek4_low_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- Postcondition of `Ip.end_slot` on an expired active IPv4 slot in
`IpNativeEvolvedInv`, directly producing an `IpNativeEvolvedStep.configuredExpire4` step. -/
structure EndSlot4NativePost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (atIdx : Usize) (eff : U64) (k : Key)
    (h1 : StackHost R MB) (r1 : IpReasmLowV4 R MB) (owe : List StackBoundary.Frame) (ev : IpEvolvedEv) : Prop where
  run : Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 }
  ev_kind : ev = .configuredExpire4 eff.val k owe ∨ (owe = [] ∧ ev = .normal (.expireReasm4 eff.val k []))
  step : ∀ (st : IpEvolvedState),
    st.hostConfig c₀ = hostOf c e4 e6 g4 g6 →
    st.routes4 = r4 → st.routes6 = r6 → st.q = q →
    IpNativeEvolvedStep c₀ st ev
      { st with q := { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) } }
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
    { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  now_eq : h1.now = eff
  limit_last : h1.limit.last = s.host.limit.last
  config_eq : h1.config = s.host.config
  redir_eq : redirOf h1 = redirOf s.host

/-- Native `Ip.end_slot` on an expired active IPv4 slot in `IpNativeEvolvedInv`. -/
theorem end_slot4_native
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (htie : Routes4NoBcastTie e4 r4)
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
    ∃ h1 r1 owe ev, EndSlot4NativePost c₀ c e4 e6 r4 r6 g4 g6 s q atIdx eff (keyOf (ss.val[atIdx.val]'hvl).key) h1 r1 owe ev := by
  let mem := ipMem R MB
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  have hk_v4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv := by unfold k keyOf; rw [hv4]; exact ⟨_, _, _, _, rfl⟩
  have hexp_ev : ∀ st : IpEvolvedState, st.hostConfig c₀ = hostOf c e4 e6 g4 g6 →
      r_ent.first + evolvedTimeout (st.settings c₀) k ≤ eff.val := fun st same => by
    rw [← st.timeout_eq c₀ k, same]; exact hexp
  obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl_slot_eq : ss.val[atIdx.val]'hvl_slot = sl := rfl
  rw [hsl_slot_eq] at hslot_ok
  have hinv_eff := hinv.with_now heff_ge heff_lt
  obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
  have hss0 := hsl0.slots_ref; rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hbs0 := hsl0.memory_ref; rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq; have hh : sl.phase = .Held := (hsl0.held_iff atIdx.val hat).mpr heq.symm
    change sl.phase.isActive = true at hsl_act; rw [hh] at hsl_act; cases hsl_act
  obtain ⟨hvl_f, r1, hfree_post⟩ := reasm_free_spec mem rCfg s.reasm q.reasm atIdx hreasm hat hhold_ne ss hss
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
    obtain ⟨h1, owe, hto_post⟩ := v4_timed_out_native (plain4 := plain4) hinv_eff hmtu0 (by simpa [redirOf] using hns) htie
      hreasm atIdx eff hat ss bs hss hbs hvl hgath (by scalar_tac) hv4 k r_ent hmatch
    have hinv1 := hto_post.inv.with_reasm_filter4 hto hrinv1 hfree_post.count_eq hfree_post.data_max_eq hhold1_cnt
    have hrun_end : Ip.end_slot mem s atIdx eff = ok { s with host := h1, reasm := r1 } := by
      have hto_run : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok h1 := hto_post.run
      have hv4' : sl.key.version = .V4 := hv4
      unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
      refine ek4_low_bind hslot_ok (ek4_low_bind hb1_ok ?_)
      have hcond : (b1 && (sl.head > 0#usize)) = true := by simp [hb1_t, hhd_pos]
      simp only [hcond, ↓reduceIte, hv4']
      exact ek4_low_bind hto_run (ek4_low_bind hfree_post.ok_eq rfl)
    by_cases hown_case : owe = [] ∧ ∃ z, r_ent.zero = some z ∧
        (hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true
    · obtain ⟨rfl, z, hz, hown⟩ := hown_case
      refine ⟨h1, r1, [], .normal (.expireReasm4 eff.val k []), {
        run := hrun_end, ev_kind := Or.inr ⟨rfl, rfl⟩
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
        limit_last := hto_post.limit_last, config_eq := hto_post.config_eq
        redir_eq := hto_post.redir_eq }⟩
    · refine ⟨h1, r1, owe, .configuredExpire4 eff.val k owe, {
        run := hrun_end, ev_kind := Or.inl rfl
        step := fun st hhc hr4 hr6 hq => by
          subst hq hr4 hr6
          show ∃ r0, (k, r0) ∈ st.q.reasm ∧ (∃ sv dv pv iv, k = .v4 sv dv pv iv) ∧
            r0.first + evolvedTimeout (st.settings c₀) k ≤ eff.val ∧ (¬ ∃ n z, Finished r0 n z) ∧ _ ∧ _
          refine ⟨r_ent, hmem, hk_v4, hexp_ev _ hhc, hunf, ?_, by dsimp only [qr']; rw [hheld_eq]⟩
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
        limit_last := hto_post.limit_last, config_eq := hto_post.config_eq
        redir_eq := hto_post.redir_eq }⟩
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
        refine ek4_low_bind hslot_ok (ek4_low_bind hb1_ok ?_)
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact ek4_low_bind hfree_post.ok_eq rfl
      ev_kind := Or.inl rfl
      step := fun st hhc hr4 hr6 hq => by
        subst hq hr4 hr6
        exact ⟨r_ent, hmem, hk_v4, hexp_ev _ hhc, hunf, Or.inl ⟨rfl, hno_reply.imp id Or.inl⟩, by dsimp only [qr']; rw [hheld_eq]⟩
      inv := hinv1, count := hfree_post.count_eq, data_max := hfree_post.data_max_eq
      holding := hfree_post.holding_eq, now_eq := rfl, limit_last := rfl, config_eq := rfl, redir_eq := rfl }⟩

/-- Postcondition of `Ip.expire_key` on a `.V4` key in `IpNativeEvolvedInv`, producing
either `pre = []` or a single silent IPv4 reassembly expiry event at `eff.val`. -/
structure ExpireKey4NativePost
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
        IpNativeEvolvedStep c₀ st ev { st with q := q0 }) ∧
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

/-- Native `Ip.expire_key` on any `.V4` key in `IpNativeEvolvedInv` across all
`68..65535` device MTUs. -/
theorem expire_key4_native
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (htie : Routes4NoBcastTie e4 r4)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv4 : key.version = .V4)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ s1 q0 pre, ExpireKey4NativePost c₀ c e4 e6 r4 r6 g4 g6 s q key eff s1 q0 pre := by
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
          unfold Ip.expire_key; refine ek4_low_bind hfind.ok_eq ?_
          simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
          exact ek4_low_bind hexp.ok_eq (by simp)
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
      obtain ⟨h1, r1, owe, ev, hend⟩ := end_slot4_native (plain4 := plain4) hinv hmtu0 hns htie hto hreasm idx eff heff_ge heff_lt
        hlt ss bs hfind.slots_ref hfind.memory_ref hvl' hsl_act hv4' r_ent
        (by rw [hkey]; exact hmemq) (hunf _ hmemq) hexp_r hmatch'
      let qr' := q.reasm.filter (fun p => decide (p.1 ≠ keyOf key))
      have hqr'_eq : q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[idx.val]'hvl').key)) = qr' := by rw [hkey]
      refine ⟨{ s with host := h1, reasm := r1 }, { q with owed := q.owed ++ owe, reasm := qr' },
        [ev], {
        run := by
          unfold Ip.expire_key; refine ek4_low_bind hfind.ok_eq ?_
          simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
          refine ek4_low_bind hexp.ok_eq ?_; simp only [↓reduceIte]; exact hend.run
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
      run := by unfold Ip.expire_key; refine ek4_low_bind hfind.ok_eq ?_; simp [hlt_f]
      pre_cases := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, v6_entries := hinv6
      count := rfl, data_max := rfl, holding := rfl, now_ge := le_refl _, now_le := heff_ge
      limit_last := rfl, sent4 := rfl, paths_eq := rfl, redir_eq := rfl
      unexpired := fun r hr => False.elim (hfind.missing (UScalar.eq_of_val_eq (Nat.le_antisymm hfind.le_count hge)) r hr)
      reasm_subset := fun _ h => h }⟩

end NativeLowMtuV4FragExpireKey

#print axioms end_slot4_native
#print axioms expire_key4_native

end StackGlue.Poll
