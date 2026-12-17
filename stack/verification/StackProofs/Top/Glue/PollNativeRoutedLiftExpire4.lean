import StackProofs.Top.Glue.PollNativeRoutedLiftSend4
import StackProofs.Top.Glue.PollEntryIpNativePrepareExpire4
import StackProofs.Top.Glue.PollAnyIpV4Expire
import StackProofs.Top.Glue.PollAnyIpV4ErrorSource

/-! Native `Ip.end_slot` specification on expired IPv4 reassembly slots over
`IpNativeRoutedInv` across the full `68..65535` device MTU range, emitting
exact `.orderedExpire4` / `.timed (.own (.expireReasm4 ...) ..)` steps with
ZERO `Routes4NoBcastTie`, ZERO `redirGw4`, and ZERO `noRedir4`. Each reassembly ends by the
timeout it was opened under, whatever was set since. The timed step names the address the host
takes in for the fragment at the clock of the expiry, if there is one.
Also the exact projection to `.evolved (.configuredExpire4 ...)` under `Routes4NoBcastTie`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftExpire4

variable {R MB : Usize}

private def cast4IsOursR : v4.Cast4 → Bool
  | .Ours => true
  | _ => false

private theorem step_bindR4 {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by rw [hx, bind_ok, hf]

/-- Postcondition of `Ip.end_slot` on an expired IPv4 slot over `IpNativeRoutedInv`,
paired with its exact silent timed `IpNativeRoutedStep`. -/
structure RoutedEndSlot4Post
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
    (owe : List StackBoundary.Frame) (ev : IpNativeRoutedEv) : Prop where
  run : Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 }
  step : IpNativeRoutedStep c₀ st ev
        { st with q := { st.q with
          owed := st.q.owed ++ owe
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } }
  silent : ipNativeRoutedBelow c₀ ev = [] ∧ ipNativeRoutedAbove c₀ ev = [] ∧
    ipNativeRoutedUp c₀ ev = [] ∧ ipNativeRoutedDown c₀ ev = [] ∧ ipNativeRoutedTime c₀ ev = some eff.val
  inv : IpNativeRoutedInv (times := st.times) c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { st.q with owed := st.q.owed ++ owe,
                    reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  now_eq : h1.now = eff
  limit_last : h1.limit.last = s.host.limit.last
  want_wake : h1.want_wake = s.host.want_wake
  ident4_wake : h1.ident4_wake = s.host.ident4_wake
  last6_eq : h1.last6 = s.host.last6
  last6_until_eq : h1.last6_until = s.host.last6_until
  pmtu6_eq : h1.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : h1.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : h1.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : h1.payload_max = s.host.payload_max
  config_eq : h1.config = s.host.config
  redir_eq : redirOf h1 = redirOf s.host
  icmp_count : h1.icmp.count = s.host.icmp.count
  icmp_len : h1.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 1280
  /-- The error goes to the RFC first hop of the host, with the address it takes in, if any,
  and the live static router. -/
  hops : ∀ f ∈ owe, ∃ address router,
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) router none) address) st.q.paths
      (Whole.key4 f.bytes) f.nextHop ∧
    (address = {} ∨ st.Taking c₀ eff address none) ∧
    ∀ gw, router = some gw → ∃ dst, LongestPrefixRoute4 (r4.map toSpecRoute4) dst eff.val (some gw.bv)
  slots_free : ∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }

/-- Exact `Ip.end_slot` on an expired IPv4 slot over `IpNativeRoutedInv` across
the full `68..65535` device MTU range, targeting `.orderedExpire4` with ZERO
`Routes4NoBcastTie`, ZERO `redirGw4`, and ZERO `noRedir4`. -/
theorem ipNativeRoutedInv_end_slot4_ordered
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hMtu : c.mtu = c₀.mtu)
    (hAny : st.anyIp = c.any_ip) (hA4 : st.addrs4 = e4)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeRoutedInv (times := st.times) c e4 e6 r4 r6 g4 g6 s st.q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ st.q.reasm)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp_rfc : r_ent.first + st.lifetime (keyOf (ss.val[atIdx.val]'hvl).key) r_ent.first ≤ eff.val)
    {rcfg : HostConfig}
    {life : Key → Nat} (hown : ∀ k r, (k, r) ∈ st.q.reasm → life k = st.lifetime k r.first)
    (hreasm : ReasmInv (life := life) (ipMem R MB) rcfg s.reasm st.q.reasm)
    (hmatch : SlotMatches (life := life) rcfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent) :
    ∃ h1 r1 owe ev, RoutedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s st atIdx eff ss hvl h1 r1 owe ev := by
  let q := st.q
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  let c576 : Config := { c with mtu := 1280#usize }
  have hok576 : ConfigOk c576 e4 e6 g4 g6 := hinv.cfgOk.toConfigOkWithMtu1280
  have hk_v4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv := by dsimp only [k]; unfold keyOf; rw [hv4]; exact ⟨_, _, _, _, rfl⟩
  have hexp_c0 : r_ent.first + st.lifetime k r_ent.first ≤ eff.val := hexp_rfc
  have halone : ∀ r', (k, r') ∈ st.q.reasm → r' = r_ent := fun r' inside =>
    pairwise_unique_val hreasm.pairwise inside hmem
  -- the host that goes by the timeout this reassembly was opened under
  let own : HostConfig := { hostOf c e4 e6 g4 g6 with timeout4 := st.lifetime k r_ent.first }
  have hexp_own : r_ent.first + timeout own k ≤ eff.val := by
    have reads : ∀ (key : Key) (limit : Nat), (∃ a b p i, key = .v4 a b p i) →
        timeout { hostOf c e4 e6 g4 g6 with timeout4 := limit } key = limit := by
      rintro _ _ ⟨_, _, _, _, rfl⟩; rfl
    rw [show timeout own k = _ from reads k _ hk_v4]; exact hexp_c0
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
  obtain ⟨hvl_f, r1, hfree_post⟩ := reasm_free_spec (ipMem R MB) rcfg s.reasm q.reasm atIdx hreasm hat hhold_ne ss hss
  have hfree_ok := hfree_post.ok_eq; have hrinv1 := hfree_post.inv
  have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
      q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) = qr' := by
    have : ss.val[atIdx.val]'hvl_f = sl := rfl; rw [this, hsl_act]; rfl
  rw [hqr'_eq] at hrinv1
  obtain ⟨r1', hfwf⟩ := reasm_free_wf_spec (ipMem R MB) s.reasm atIdx hreasm.wf.laws hreasm.wf.dataMaxBound
    hreasm.wf.dataMaxAligned hreasm.wf.holdingBound hat hhold_ne
    ⟨ss, bs, hss, hbs, hcnt_le, hblen, hswfs, fun i hi _ => hheld_m i hi, huniq⟩
  have hr1_eq : r1' = r1 := Result.ok_injective (hfwf.ok_eq.symm.trans hfree_ok); subst r1'
  obtain ⟨ss1, bs1, hsl1⟩ := hfwf.wf.memSlices
  obtain ⟨_, _, _, hss1_set, _⟩ := hfwf.slices_after ss bs ss1 bs1 hss hbs hsl1.slots_ref hsl1.memory_ref
  have hslices : ∀ ss', (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
      ss'.val = ss.val.set atIdx.val { sl with phase := .Free } := by
    intro ss' h'; rw [hsl1.slots_ref, Result.ok.injEq] at h'; subst h'; exact hss1_set hvl
  have hmk_inv : ∀ (h1 : StackHost R MB) (q_mid : Whole.State),
      IpNativeRoutedInv (times := st.times) c e4 e6 r4 r6 g4 g6 { s with host := h1 } q_mid → q_mid.reasm = q.reasm →
      IpNativeRoutedInv (times := st.times) c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 } { q_mid with reasm := qr' } := by
    intro h1 q_mid hm hqm
    exact {
      hm with
      pmax := hm.pmax.frame rfl rfl rfl
      routeCache := ⟨hm.routeCache.last4_empty, hm.routeCache.last6_valid⟩
      slots := ⟨rcfg, life, fun k0 r0 hm0 => hown k0 r0 (List.mem_filter.mp hm0).1, hrinv1⟩
      slotsFrozen := by show q_mid.slots = r1.count.val; rw [hfree_post.count_eq]; exact hm.slotsFrozen
      dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20; rw [hfree_post.data_max_eq]; exact hm.dataRoom
      reassemblyData4 := by show q_mid.reassembly_data4 = some r1.data_max.val; rw [hfree_post.data_max_eq]; exact hm.reassemblyData4
      sound := fun k0 r0 hm0 => hm.sound k0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1)
      v4Live := fun s0 d0 p0 i0 r0 hm0 => hm.v4Live s0 d0 p0 i0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1)
      holdNone := by show r1.holding = r1.count; rw [hfree_post.holding_eq, hfree_post.count_eq]; exact hm.holdNone }
  let b1 : Bool := match sl.phase with | .Free => false | .Gathering => true | .Abandoned => false | .Held => false
  have hb1_ok : (match sl.phase with
      | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false) = ok b1 := by
    dsimp only [b1]; cases sl.phase <;> rfl
  have hend_body : Ip.end_slot (ipMem R MB) s atIdx eff =
      (if (b1 && (sl.head > 0#usize)) = true then do
         let h1 ← v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff
         ok { s with host := h1, reasm := r1 }
       else ok { s with host := { s.host with now := eff }, reasm := r1 }) := by
    unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt]
    refine step_bindR4 hslot_ok (step_bindR4 hb1_ok ?_)
    by_cases hcond : (b1 && (sl.head > 0#usize)) = true
    · have hv4_sl : sl.key.version = .V4 := hv4
      simp only [hcond, ↓reduceIte, hv4_sl]
      cases hto : v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff <;> simp [hfree_ok]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfree_ok, bind_ok]
  have mkNormalStep : ∀ (hStep : Whole.Step own ipChoices q (.expireReasm4 eff.val k [])
        { q with owed := q.owed ++ [], reasm := qr' }),
      IpNativeRoutedStep c₀ st (.timed (.own (.expireReasm4 eff.val k []) eff {} none none))
        { st with q := { q with owed := q.owed ++ [], reasm := qr' } } := fun hStep =>
    expire4_own_step hHost hmem halone
      ⟨fun _ no => (nomatch no), fun _ no => (nomatch no), fun no => (nomatch no)⟩ (fun _ no => (nomatch no))
      (by rw [hostConfigTaking_none]; exact hStep)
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
    obtain ⟨_, _, hlg_eq, hv4_m⟩ := hG.zero_kept z hz
    rw [hv4] at hv4_m
    obtain ⟨hsh_w, h20, h60, hinv_len, hinv_take, hzq_eq, htrust, hfo0, hmf1, hhl_inv, htl_inv,
      hsrc_inv, hdst_inv, hdest_inv, hpr_inv, _⟩ := hv4_m
    have hcanon := hmatch.keyCanon; unfold KeyCanonical at hcanon; rw [hv4] at hcanon
    have hdst_hdr : destination4 z.header = destination4 z.invoking := by
      rw [← hinv_take]; unfold destination4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have mkSilent : ∀ (ev : IpNativeRoutedEv),
        v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff = ok { s.host with now := eff } →
        IpNativeRoutedStep c₀ st ev { st with q := { q with owed := q.owed ++ [], reasm := qr' } } →
        (ipNativeRoutedBelow c₀ ev = [] ∧ ipNativeRoutedAbove c₀ ev = [] ∧
          ipNativeRoutedUp c₀ ev = [] ∧ ipNativeRoutedDown c₀ ev = [] ∧ ipNativeRoutedTime c₀ ev = some eff.val) →
        ∃ h1 r1 owe ev', RoutedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s st atIdx eff ss hvl h1 r1 owe ev' :=
      fun ev hto hst_step hsil =>
      ⟨{ s.host with now := eff }, r1, [], ev, {
        run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hto, bind_ok]
        step := hst_step, silent := hsil
        inv := by
          have hqeq : ({ q with owed := q.owed ++ [], reasm := qr' } : Whole.State) = { q with reasm := qr' } := by simp only [List.append_nil]
          rw [hqeq]; exact hmk_inv { s.host with now := eff } q hinv_eff rfl
        count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
        now_eq := rfl, limit_last := rfl, want_wake := rfl, ident4_wake := rfl
        last6_eq := rfl, last6_until_eq := rfl, pmtu6_eq := rfl, has_pmtu6_eq := rfl
        path_mtu_entries_eq := rfl, payload_max_eq := rfl, config_eq := rfl, redir_eq := rfl
        icmp_count := rfl, icmp_len := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega
        owe_size := fun _ h => (nomatch h), hops := fun _ h => (nomatch h), slots_free := hslices }⟩
    cases hcast : sl.cast with
    | Multicast | Broadcast =>
      have hto : v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff = ok { s.host with now := eff } := by
        unfold v4.timed_out; rw [hslot_ok, bind_ok, hcast]; simp
      have hlg_t : z.linkGroup = true := by rw [hlg_eq, hcast]; rfl
      have hsupp : Icmp4ErrorSuppressed false (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
          ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
            broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
        unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
        left; right; right; right; right; right; left; simp only [hlg_t, ↓reduceIte]; rfl
      exact mkSilent (.timed (.own (.expireReasm4 eff.val k []) eff {} none none)) hto (mkNormalStep (StepExpireReasm4Facts.step (cfg := own) (ch := ipChoices) {
        mem := hmem, key_v4 := hk_v4, timed_out := hexp_own, unfinished := hunf
        reply := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl (Or.inl hsupp)⟩))⟩
        state_eq := by simp [q, qr', hheld_eq] })) ⟨rfl, rfl, rfl, rfl, rfl⟩
    | Unicast =>
      have hlg_f : z.linkGroup = false := by rw [hlg_eq, hcast]; rfl
      have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
      have hnot_bad_hd : ((sl.head < v4.HEADER) || (sl.head > 60#usize)) = false := by
        rw [hhdr4]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
      have hnf_sl : ∀ ss0, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
          ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
        intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0; change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
      obtain ⟨hvl2, unit, hunit_post⟩ := reasm_unit_spec (ipMem R MB) s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
      have hunit := hunit_post.ok_eq; have hunit_app := hunit_post.val_append; have hunit_len := hunit_post.len_eq
      have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl; rw [hsl2] at hunit_app hunit_len
      have hnot_short : ¬ (Slice.len unit < sl.head) := by change ¬ (unit.length < sl.head.val); omega
      let qlenU : Usize := if sl.zero < 8#usize then sl.zero else 8#usize
      have hqlen_ok : (if sl.zero < 8#usize then ok sl.zero else ok 8#usize) = ok qlenU := by dsimp only [qlenU]; split_ifs <;> rfl
      have hqlen_val : qlenU.val = min sl.zero.val 8 := by dsimp only [qlenU]; split_ifs with h <;> scalar_tac
      have h96_max : (96 : Nat) ≤ Usize.max := by clear * -; scalar_tac
      have h20' : 20 ≤ sl.head.val := h20; have h60' : sl.head.val ≤ 60 := h60
      have hinv_len' : z.invoking.length = sl.head.val + sl.zero.val := hinv_len
      obtain ⟨totU, htot_op, htot_val⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := qlenU) (by omega))
      let buf0 := Array.repeat 68#usize 0#u8
      have hbuf0_len : buf0.length = 68 := by simp [buf0]
      obtain ⟨s_a, back_a, hs_a, hwin_a⟩ := array_to_mut_ok buf0 { «end» := sl.head } (by scalar_tac)
      obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit (by show sl.head.val ≤ unit.length; omega))
      obtain ⟨s2, hs2, hs2eq⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s_a s1 (by rw [hwin_a.length_eq, hs1l]))
      let buf1 := back_a s2
      obtain ⟨s3, back_b, hs3, hwin_b⟩ := array_range_mut_ok buf1 { start := sl.head, «end» := totU }
        (by show sl.head.val ≤ totU.val; omega) (by show totU.val ≤ (68#usize : Usize).val; change totU.val ≤ 68; omega)
      have hs3l := hwin_b.length_eq; dsimp only at hs3l
      obtain ⟨s4_q, hs4_q, hs4_qv, hs4_ql⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := qlenU } sl.zero_quote.to_slice
          (by show qlenU.val ≤ sl.zero_quote.to_slice.length; simp [Array.to_slice, Slice.length]; omega))
      dsimp only [Array.to_slice] at hs4_qv hs4_ql
      obtain ⟨s5, hs5, hs5eq⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 s4_q (by rw [hs3l, hs4_ql, htot_val]; omega))
      let buf2 := back_b s5
      obtain ⟨quote, hquote, hquote_v, hquote_l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := totU } buf2.to_slice
          (by show totU.val ≤ buf2.to_slice.length; simp [Array.to_slice, Slice.length]; omega))
      dsimp only at hquote_v hquote_l
      have hquote_len : 20 ≤ quote.length ∧ quote.length ≤ 68 := by rw [hquote_l, htot_val]; omega
      have hhl_sl : sl.head.val = v4HeaderLen z.invoking := hhl_inv.symm
      have hquote_w : wire quote.val = z.invoking.take (sl.head.val + min sl.zero.val 8) := by
        have hhl_b : (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = sl.head.val := by
          have hsh_w' : wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val) = z.header := hsh_w
          have h1 := congrArg List.length hsh_w'; rw [wire_length] at h1
          have h2 : z.header.length = sl.head.val := by
            rw [← hinv_take, List.length_take]; change min sl.head.val z.invoking.length = sl.head.val; omega
          exact h1.trans h2
        have hs1_eq : s1.val = slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val := by
          rw [hs1v, hunit_app, List.slice]; simp [List.take_append_of_le_length (le_of_eq hhl_b.symm), hhl_b]
        have hs4q_eq : s4_q.val = sl.zero_quote.val.take (min sl.zero.val 8) := by
          rw [hs4_qv, List.slice, hqlen_val]; simp
        have hbuf1_val : buf1.val = buf0.val.setSlice! 0 s1.val := by show (back_a s2).val = _; rw [hwin_a.back_eq s2, hs2eq]
        have hbuf2_val : buf2.val = buf1.val.setSlice! sl.head.val s4_q.val := by show (back_b s5).val = _; rw [hwin_b.back_eq s5, hs5eq]
        have hqv : quote.val = s1.val ++ s4_q.val := by
          have hlen1 : s1.val.length = sl.head.val := hs1l
          have hlen2 : s4_q.val.length = qlenU.val := hs4_ql
          have hb0l : buf0.val.length = 68 := hbuf0_len
          have hb1l : buf1.val.length = 68 := by rw [hbuf1_val, List.length_setSlice!, hb0l]
          have hb2l : buf2.val.length = 68 := by rw [hbuf2_val, List.length_setSlice!, hb1l]
          apply List.ext_getElem
          · rw [List.length_append, hlen1, hlen2]; show quote.length = _; rw [hquote_l, htot_val]
          · intro idx hi1 hi2
            have hidx_tot : idx < totU.val := by have : quote.val.length = totU.val := hquote_l; omega
            have hquote_v' : quote.val = buf2.val.slice 0 totU.val := by simpa using hquote_v
            have hq_opt : quote.val[idx]? = buf2.val[idx]? := by
              rw [hquote_v', List.getElem?_eq_getElem (by rw [← hquote_v']; exact hi1),
                List.getElem_slice 0 totU.val idx buf2.val ⟨by omega, by omega⟩]; simp
            have hq_eq : quote.val[idx]'hi1 = buf2.val[idx]'(by omega) := by
              rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (by omega)] at hq_opt; exact Option.some.inj hq_opt
            rw [hq_eq]
            by_cases hlt_h : idx < sl.head.val
            · rw [List.getElem_append_left (by omega)]
              have hget2 : buf2.val[idx]? = buf1.val[idx]? := by
                rw [hbuf2_val]; exact List.setSlice!_getElem?_prefix buf1.val s4_q.val sl.head.val idx hlt_h
              have hget1 : buf1.val[idx]? = s1.val[idx]? := by
                rw [hbuf1_val]; simpa using List.setSlice!_getElem?_middle buf0.val s1.val 0 idx ⟨Nat.zero_le _, by omega, by omega⟩
              have := hget2.trans hget1
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
              exact Option.some.inj this
            · rw [List.getElem_append_right (by omega)]
              have hget2 : buf2.val[idx]? = s4_q.val[idx - sl.head.val]? := by
                rw [hbuf2_val]; exact List.setSlice!_getElem?_middle buf1.val s4_q.val sl.head.val idx ⟨by omega, by omega, by omega⟩
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget2
              simpa [hlen1] using Option.some.inj hget2
        rw [hqv, wire_append, hs1_eq, hsh_w, hs4q_eq, hzq_eq, ← hinv_take, List.take_add]
      have hquote_w_8 : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8) := by
        rw [hquote_w, hhl_inv]
        by_cases hle8 : sl.zero.val ≤ 8
        · rw [Nat.min_eq_left hle8, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        · rw [Nat.min_eq_right (by omega)]
      let srcU : U32 := UScalar.cast .U32 sl.key.source
      let dstU : U32 := UScalar.cast .U32 sl.key.destination
      have hsrc_val : srcU.val = sl.key.source.val := by
        change (UScalar.cast .U32 sl.key.source).val = _; rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hcanon.1
      have hdst_val : dstU.val = sl.key.destination.val := by
        change (UScalar.cast .U32 sl.key.destination).val = _; rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hcanon.2.1
      have hsrc_inv_u : source4 z.invoking = natBytes 4 srcU.val := by rw [hsrc_inv, hsrc_val, Nat.mod_eq_of_lt hcanon.1]
      have hdst_inv_u : destination4 z.invoking = natBytes 4 dstU.val := by rw [hdst_inv, hdst_val, Nat.mod_eq_of_lt hcanon.2.1]
      have hsrc_v4 : srcU.val = v4Src z.invoking := by
        have := congrArg (fun b => beNat b 0 4) hsrc_inv_u
        rw [beNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt (u32_lt srcU)] at this
        unfold source4 at this; rw [beNat_slice4] at this; exact this.symm
      have hdst_v4 : dstU.val = v4Dst z.invoking := by
        have := congrArg (fun b => beNat b 0 4) hdst_inv_u
        rw [beNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt (u32_lt dstU)] at this
        unfold destination4 at this; rw [beNat_slice4] at this; exact this.symm
      have hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hsrc_v4, Nat.mod_eq_of_lt (u32_lt srcU)]; rfl)
      have hdst_bv : BitVec.ofNat 32 (v4Dst z.invoking) = dstU.bv :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hdst_v4, Nat.mod_eq_of_lt (u32_lt dstU)]; rfl)
      let se : StackDriven.IpState R MB := { s with host := { s.host with now := eff } }
      let address := takenFor4 se.host z.invoking
      obtain ⟨ac, hac, hnacq, hne_w, hours, hbc_w, hmc_w⟩ :=
        class4_words (s := se) hinv_eff htrust.1 hsrc_v4 hdst_v4 .Unicast
      have hplain (none_ : address.v4 = none) : hostTaking4 c e4 e6 g4 g6 se.host z.invoking = hostOf c e4 e6 g4 g6 := by
        show hostConfigTaking (hostOf c e4 e6 g4 g6) address = _
        rw [show address = {} from takenFor4_named.2.1 none_, hostConfigTaking_none]
      obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show srcU >>> 24#i32 ⦃ r => r.val = srcU.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      let isOurs : Bool := cast4IsOursR ac
      have hmay_eval : v4.may_report4 srcU ac .Unicast = ok (isOurs && (s24 != 0#u32)) := by
        unfold v4.may_report4; cases ac <;> simp [isOurs, cast4IsOursR, hs24, bind_ok]
      have hto_prefix : v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff =
          (if (isOurs && (s24 != 0#u32)) then
             if sl.key.protocol = v4.ICMP then do
               let s6 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) quote { start := sl.head }
               let b2 ← v4.is_icmp_error s6
               if b2 then ok { s.host with now := eff }
               else do
                 let from_ ← v4.source_for_error4 (ipMem R MB) { s.host with now := eff } dstU srcU
                 v4.send (ipMem R MB) { s.host with now := eff } (from_, srcU) (.V4TimeExceeded 1#u8) quote
             else do
               let from_ ← v4.source_for_error4 (ipMem R MB) { s.host with now := eff } dstU srcU
               v4.send (ipMem R MB) { s.host with now := eff } (from_, srcU) (.V4TimeExceeded 1#u8) quote
           else ok { s.host with now := eff }) := by
        unfold v4.timed_out
        refine step_bindR4 hslot_ok ?_; rw [hcast]
        refine step_bindR4 (a := (.Unicast, true)) rfl ?_
        simp only [↓reduceIte, hnot_bad_hd, Bool.false_eq_true]
        refine step_bindR4 hunit ?_; simp only [hnot_short, ↓reduceIte]
        refine step_bindR4 hqlen_ok (step_bindR4 htot_op (step_bindR4 hs_a (step_bindR4 hs1 (step_bindR4 hs2
          (step_bindR4 hs3 (step_bindR4 hs4_q (step_bindR4 hs5 (step_bindR4 hquote ?_))))))))
        simp only [lift, bind_ok]
        change (do let addr_cast ← v4.Host.addressed4 (ipMem R MB) { s.host with now := eff } srcU dstU .Unicast; _) = _
        exact step_bindR4 hac (step_bindR4 hmay_eval rfl)
      by_cases hmay : (isOurs && (s24 != 0#u32)) = false
      · have hto_sil : v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff = ok { s.host with now := eff } := by
          rw [hto_prefix, hmay]; rfl
        by_cases hloc_dst : (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = false
        · exact mkSilent (.orderedExpire4 eff.val k []) hto_sil
            ⟨r_ent, hmem, hk_v4, hexp_c0, hunf,
              Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl (by rw [hHost]; exact hloc_dst)⟩))⟩,
              by simp [q, qr', hheld_eq]⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have hloc_dst_t : (hostOf c576 e4 e6 g4 g6).local4 (destination4 z.invoking) = true := by
            rw [← hdst_hdr]; exact Bool.eq_true_of_not_eq_false hloc_dst
          have hnone : address.v4 = none := by
            refine Option.eq_none_iff_forall_ne_some.mpr fun d named => ?_
            obtain ⟨is, _, free, _⟩ := takenFor4_named.2.2 d named
            have word : d = dstU := is.trans (UScalar.eq_of_val_eq (congrArg BitVec.toNat hdst_bv))
            rw [hdst_inv_u, show (hostOf c576 e4 e6 g4 g6).local4 (natBytes 4 dstU.val) = true ↔ _ from
              local4_hostOf_iff c576 e4 e6 g4 g6 dstU] at hloc_dst_t
            obtain ⟨cidr, inside, value⟩ := hloc_dst_t
            rw [IpAdmissionView.holds4, hinv_eff.reading.2.2.1, List.any_eq_false] at free
            exact free cidr inside (decide_eq_true (by rw [word]; exact UScalar.eq_of_val_eq value))
          rw [hplain hnone] at hne_w hbc_w hmc_w
          have hne_not : ac ≠ .Not ↔ Addressed4 (hostOf c576 e4 e6 g4 g6) z.invoking .unicast := hne_w
          have hbc := hbc_w; have hmc := hmc_w
          have hsupp : Icmp4ErrorSuppressed false (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
                broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ ∨
              ((hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true) := by
            by_cases own : (hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true
            · exact Or.inr own
            · left; unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden; left
              by_cases h0 : s24 = 0#u32
              · have hs0 : srcU.val / 2 ^ 24 = 0 := by rw [← hs24v, h0]; rfl
                right; right; right; right; right; right; right; left; unfold v4IsThisNetwork; rw [hsrc_bv]; simpa using hs0
              · have hne0 : (s24 != 0#u32) = true := bne_iff_ne.mpr h0
                rw [hne0, Bool.and_true] at hmay
                cases hac_c : ac with
                | Ours => simp [isOurs, cast4IsOursR, hac_c] at hmay
                | Acquiring => exact absurd hac_c hnacq
                | Broadcast =>
                  obtain ⟨_, hbi, _⟩ := hbc.mp hac_c
                  rcases hbi with h1 | h2 | ⟨e, he, hp, hd⟩
                  · right; right; right; left; unfold v4IsLimitedBroadcast; rw [hdst_bv]; simpa using h1
                  · right; right; right; right; left; unfold v4IsThisNetwork; rw [hdst_bv]; show dstU.bv.toNat / 2 ^ 24 = 0; simp [h2]
                  · right; left; rw [hdst_hdr, hdst_inv_u, broadcastTo4_hostOf_iff]; exact Or.inr (Or.inr ⟨e, he, hp, hd⟩)
                | Multicast =>
                  obtain ⟨_, hgrp_d, _⟩ := hmc.mp hac_c
                  have hmc_d : dstU.val / 2 ^ 28 = 14 := by
                    rcases hgrp_d with h1 | hmem_g
                    · omega
                    · exact (hinv.cfgOk.groups4_ok dstU hmem_g).1
                  right; right; left; unfold v4IsMulticast; rw [hdst_bv]; simpa using hmc_d
                | Not =>
                  have hna : ¬ Addressed4 (hostOf c576 e4 e6 g4 g6) z.invoking .unicast := fun h => hne_not.mpr h hac_c
                  have hvs_f : validSource4 (hostOf c576 e4 e6 g4 g6) (source4 z.invoking) = false := by
                    by_contra hvs
                    have hvst : validSource4 (hostOf c576 e4 e6 g4 g6) (source4 z.invoking) = true := Bool.eq_true_of_not_eq_false hvs
                    apply hna
                    have hnlb_d : loopback4 (destination4 z.invoking) = false := by
                      unfold destined4 at hdest_inv; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdest_inv; exact hdest_inv.1
                    have permitted : ((hostOf c576 e4 e6 g4 g6).rejectOwnSource4 &&
                        (hostOf c576 e4 e6 g4 g6).local4 (source4 z.invoking)) = false :=
                      Bool.eq_false_iff.mpr (mt Bool.and_eq_true_iff.mp own)
                    exact ⟨by unfold destined4; simp [hnlb_d, hloc_dst_t], by simp [validSource4InProfile, hvst, permitted], by simp⟩
                  have hvs_n : ¬ validSource4 (hostOf c576 e4 e6 g4 g6) (natBytes 4 srcU.val) = true := by rw [← hsrc_inv_u, hvs_f]; simp
                  rw [validSource4_hostOf_iff] at hvs_n
                  by_cases hloop : srcU.val / 2 ^ 24 = 127
                  · right; right; right; right; right; right; right; right; left; unfold v4IsLoopback; rw [hsrc_bv]; simpa using hloop
                  · by_cases hmc_s : srcU.val / 2 ^ 28 = 14
                    · right; right; right; right; right; right; right; right; right; right; right; left
                      unfold v4IsMulticast; rw [hsrc_bv]; simpa using hmc_s
                    · by_cases hlim_s : srcU = core.num.U32.MAX
                      · right; right; right; right; right; right; right; right; right; right; left
                        unfold v4IsLimitedBroadcast; rw [hsrc_bv]; simpa [core.num.U32.MAX, U32.rMax] using congrArg UScalar.val hlim_s
                      · by_cases hce_s : 15 ≤ srcU.val / 2 ^ 28
                        · right; right; right; right; right; right; right; right; right; right; right; right
                          unfold v4IsClassE; rw [hsrc_bv]; have hlt32 := u32_lt srcU
                          refine ⟨by change srcU.val / 2 ^ 28 = 15; omega, fun hlim =>
                            hlim_s (UScalar.eq_of_val_eq (by unfold v4IsLimitedBroadcast at hlim; simpa [core.num.U32.MAX, U32.rMax] using hlim))⟩
                        · right; right; right; right; right; right; right; right; right; left
                          dsimp only; rw [hsrc_bv, show srcU.bv.toNat = srcU.val from rfl, broadcast4_hostOf_iff]
                          by_contra hnb; apply hvs_n; rintro (hge14 | h127 | hbc) <;> [omega; omega; exact hnb hbc]
          exact mkSilent (.timed (.own (.expireReasm4 eff.val k []) eff {} none none)) hto_sil (mkNormalStep (StepExpireReasm4Facts.step (cfg := own) (ch := ipChoices) {
            mem := hmem, key_v4 := hk_v4, timed_out := hexp_own, unfinished := hunf
            reply := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hsupp⟩))⟩
            state_eq := by simp [q, qr', hheld_eq] })) ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have hmay_t : (isOurs && (s24 != 0#u32)) = true := Bool.eq_true_of_not_eq_false hmay
        have hac_ours : ac = .Ours := by cases ac <;> simp [isOurs, cast4IsOursR] at hmay_t ⊢
        have hs24_nz : srcU.val / 2 ^ 24 ≠ 0 := by
          have hio : isOurs = true := by simp [isOurs, cast4IsOursR, hac_ours]
          rw [hio] at hmay_t; simp only [Bool.true_and, bne_iff_ne] at hmay_t
          intro e; apply hmay_t; exact UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl)
        obtain ⟨haddr_w, hloc_w, _⟩ := hours.mp hac_ours
        have hq_ok : (wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧
            v4Ihl (wire quote.val) ≥ 5 ∧ (wire quote.val).length ≥ v4HeaderLen (wire quote.val) := by
          have hv4q : v4Version (wire quote.val) = 4 := by
            rw [hquote_w_8]; unfold v4Version byteAt; simp [show 0 < v4HeaderLen z.invoking + 8 by omega]; exact htrust.2.1
          have hihlq : v4Ihl (wire quote.val) = v4Ihl z.invoking := by
            rw [hquote_w_8]; unfold v4Ihl byteAt; simp [show 0 < v4HeaderLen z.invoking + 8 by omega]
          refine ⟨by rw [wire_length]; exact hquote_len.1, hv4q, by rw [hihlq]; exact htrust.2.2.1, ?_⟩
          unfold v4HeaderLen; rw [hihlq, wire_length]; show quote.length ≥ v4Ihl z.invoking * 4
          rw [hquote_l, htot_val]; unfold v4HeaderLen at hhl_sl; omega
        have finish {from_ : U32} {hop : Option U32} {h1 : StackHost R MB} {owe : List StackBoundary.Frame}
            {ev : IpNativeRoutedEv}
            (hsp : NativeV4IcmpSendHopPost (times := st.times) c e4 e6 r4 r6 g4 g6 se q from_ srcU (.V4TimeExceeded 1#u8) quote
              (.timeExceeded 1 (wire quote.val)) hop h1 owe)
            (hto : v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff = ok h1)
            (hstep_ev : IpNativeRoutedStep c₀ st ev { st with q := { q with owed := q.owed ++ owe, reasm := qr' } })
            (silent : ipNativeRoutedBelow c₀ ev = [] ∧ ipNativeRoutedAbove c₀ ev = [] ∧
              ipNativeRoutedUp c₀ ev = [] ∧ ipNativeRoutedDown c₀ ev = [] ∧ ipNativeRoutedTime c₀ ev = some eff.val)
            (hops : ∀ f ∈ owe, ∃ address router,
              FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) router none) address) st.q.paths
                (Whole.key4 f.bytes) f.nextHop ∧
              (address = {} ∨ st.Taking c₀ eff address none) ∧
              ∀ gw, router = some gw → ∃ dst, LongestPrefixRoute4 (r4.map toSpecRoute4) dst eff.val (some gw.bv)) :
            ∃ h1' r1' owe' ev', RoutedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s st atIdx eff ss hvl h1' r1' owe' ev' :=
          ⟨h1, r1, owe, ev, {
            run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hto, bind_ok]
            step := hstep_ev, silent := silent, hops := hops
            inv := hmk_inv h1 { q with owed := q.owed ++ owe } hsp.inv rfl
            count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
            now_eq := hsp.now_eq, limit_last := congrArg icmp.Limit.last hsp.limit_eq
            want_wake := hsp.want_wake_eq, ident4_wake := hsp.ident4_wake_eq
            last6_eq := hsp.last6_eq, last6_until_eq := hsp.last6_until_eq
            pmtu6_eq := hsp.pmtu6_eq, has_pmtu6_eq := hsp.has_pmtu6_eq
            path_mtu_entries_eq := hsp.path_mtu_entries_eq, payload_max_eq := hsp.payload_max_eq
            config_eq := hsp.config_eq, redir_eq := hsp.redir_eq
            icmp_count := hsp.icmp_count_eq, icmp_len := hsp.icmp_len_le
            owe_size := fun f hf => Nat.le_trans (hsp.owe_size f hf) (by omega)
            slots_free := hslices }⟩
        obtain ⟨h1, htail_run, mkSent⟩ : ∃ h1,
            (do
              let f0 ← v4.source_for_error4 (ipMem R MB) { s.host with now := eff } dstU srcU
              v4.send (ipMem R MB) { s.host with now := eff } (f0, srcU) (.V4TimeExceeded 1#u8) quote) = ok h1 ∧
            ((v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
                icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false) →
              v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff = ok h1 →
              ∃ h1' r1' owe' ev', RoutedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s st atIdx eff ss hvl h1' r1' owe' ev') := by
          cases named : address.v4 with
          | none =>
            rw [hplain named] at haddr_w hloc_w
            have haddr_z : Addressed4 (hostOf c576 e4 e6 g4 g6) z.invoking .unicast := haddr_w
            have hloc_d : IsLocal4 e4 dstU := by
              rw [hdst_inv_u, local4_hostOf_iff] at hloc_w; exact hloc_w
            obtain ⟨from_, hfrom, hloc_f, hall_none⟩ := native_v4_source_for_error4_ordered_routed hinv_eff dstU srcU hloc_d
            obtain ⟨sel, _, hord, lookup⟩ := ipNativeRouted_next_hop4_at_ordered_lookup hinv_eff from_ srcU 0#u8 eff
              (own_source4_of_held hinv_eff.addr4 hloc_f)
            obtain ⟨h1, owe, hsp⟩ := native_v4_icmp_send_hop (s := se) hinv_eff from_ srcU (.V4TimeExceeded 1#u8) quote
              (.timeExceeded 1 (wire quote.val)) ⟨rfl, rfl⟩ hq_ok (by omega) lookup
            refine ⟨h1, by rw [hfrom, bind_ok]; exact hsp.run, fun hno_icmp_err hto =>
              finish (ev := .orderedExpire4 eff.val k owe) hsp hto ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_⟩
            · refine ⟨r_ent, hmem, hk_v4, hexp_c0, hunf, ?_, by simp [q, qr', hheld_eq]⟩
              rcases hsp.outcome with ⟨rfl, hbig | hnh_none | hfull⟩ |
                ⟨nh, f, out, rfl, hhop, hfnh, hflen, hftos, hcar, hwh, htos_o, httl_o, hpr_o, hsrc_o, hdst_o, hx_o, _, _⟩
              · left; refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl ?_)⟩))⟩
                unfold Expire4NativeSilence; rw [← hMtu, ← hquote_w_8, wire_length]; exact hbig
              · left; refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr ?_)⟩))⟩
                exact routed_no_orderedExpire4ReplyOk_of_all_none hHost hR4Eq hR6Eq hinv_eff noStale hsrc_bv (hall_none hnh_none)
              · left; refine ⟨rfl, Or.inr (Or.inr (Or.inl ?_))⟩
                change s.host.icmp.len.val = s.host.icmp.count.val at hfull; have hlen_o := hinv.owed.frames_len; rw [hinv.ringFrozen, hlen_o]; omega
              · right
                have hlen_lt : q.owed.length < q.ring := by
                  have hlen1 : (q.owed ++ [f]).length = h1.icmp.len.val := hsp.inv.owed.frames_len
                  have h3 : h1.icmp.len.val ≤ h1.icmp.count.val := hsp.inv.owed.len_le
                  have hcnt : h1.icmp.count.val = s.host.icmp.count.val := congrArg UScalar.val hsp.icmp_count_eq
                  simp only [List.length_append, List.length_singleton] at hlen1; rw [hinv.ringFrozen, ← hcnt]; omega
                have hflen_le_mtu : f.bytes.length ≤ c.mtu.val := (hsp.inv.owedWire f (by simp)).1
                exact ⟨z, hz, hr_nab, hlen_lt, by rw [hHost, hdst_hdr, hdst_inv_u, local4_hostOf_iff]; exact hloc_d,
                  routed_orderedExpire4ReplyOk_of_queued_te hHost hMtu hR4Eq hR6Eq hinv_eff noStale hloc_f hloc_d haddr_z
                    htrust hfo0 hmf1 hlg_f hdst_hdr hsrc_inv_u hdst_inv_u hsrc_bv hdst_bv hs24_nz
                    hno_icmp_err hquote_w_8 hord hhop hfnh hftos hflen_le_mtu hcar hwh htos_o httl_o hpr_o
                    hsrc_o hdst_o hx_o⟩
            · intro f member
              rcases hsp.outcome with ⟨rfl, _⟩ | ⟨nh, f, out, rfl, hhop, hfnh, _, _, hcar, _, htos_o, _, _, hsrc_o, hdst_o, _⟩
              · cases member
              · obtain rfl := List.mem_singleton.mp member
                refine ⟨{}, sel, ?_, .inl rfl, fun gw chosen => ⟨srcU.bv, by
                  have longest := hord.toLongestPrefixRoute4; rw [chosen] at longest; exact longest⟩⟩
                have hkey : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 srcU.val, (0#u8 : U8).val⟩ := by
                  rw [key4_of_carries4 hcar]; unfold Whole.key4Datagram
                  rw [hsrc_o, hdst_o, htos_o]; rfl
                rw [hostConfigTaking_none, hkey, hfnh]
                exact (firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed hinv_eff.paths hinv_eff.redirUsable noStale sel
                  (fun none_ => by
                    cases sel with
                    | none => rfl
                    | some _ =>
                      have longest := hord.toLongestPrefixRoute4
                      rw [none_] at longest; obtain ⟨_, inside, _⟩ := longest; cases inside) _ _ _ _).mpr ⟨nh, hhop, rfl⟩
          | some d =>
            obtain ⟨is, _, free, _⟩ := takenFor4_named.2.2 d named
            obtain rfl : d = dstU := is.trans (UScalar.eq_of_val_eq (congrArg BitVec.toNat hdst_bv))
            obtain ⟨reads, config, held_, listed⟩ := hinv_eff.reading
            obtain ⟨from_, hfrom, which⟩ := reads.source_for_error4_run dstU srcU
            have which_ : from_ = dstU ∨ IsLocal4 e4 from_ := by
              refine which.imp id fun holds => ?_
              rw [IpAdmissionView.holds4, held_, List.any_eq_true] at holds
              obtain ⟨cidr, inside, same⟩ := holds
              exact ⟨cidr, inside, congrArg UScalar.val (of_decide_eq_true same)⟩
            have hfar : (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = false := by
              rw [hdst_hdr, hdst_inv_u, Bool.eq_false_iff, ne_eq, local4_hostOf_iff]
              rintro ⟨cidr, inside, value⟩
              rw [IpAdmissionView.holds4, held_, List.any_eq_false] at free
              exact free cidr inside (decide_eq_true (UScalar.eq_of_val_eq value))
            obtain ⟨h1, owe, hsp⟩ := native_v4_icmp_send_hop (s := se) hinv_eff from_ srcU (.V4TimeExceeded 1#u8) quote
              (.timeExceeded 1 (wire quote.val)) ⟨rfl, rfl⟩ hq_ok (by omega) (reads.next_hop4_run from_ srcU 0#u8 eff)
            refine ⟨h1, by rw [hfrom, bind_ok]; exact hsp.run, fun hno_icmp_err hto => ?_⟩
            rcases hsp.outcome with ⟨rfl, _⟩ |
              ⟨nh, f, out, rfl, hhop, hfnh, hflen, hftos, hcar, hwh, htos_o, httl_o, hpr_o, hsrc_o, hdst_o, hx_o, _, _⟩
            · exact finish hsp hto (ev := .orderedExpire4 eff.val k [])
                ⟨r_ent, hmem, hk_v4, hexp_c0, hunf,
                  Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl (by rw [hHost]; exact hfar)⟩))⟩,
                  by simp [q, qr', hheld_eq]⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ h => nomatch h)
            · have hflen_le_mtu : f.bytes.length ≤ c.mtu.val := (hsp.inv.owedWire f (by simp)).1
              obtain ⟨step, first⟩ := expire4_taken_step (s := se) hHost hAny hA4 hR4Eq hinv_eff noStale named haddr_w hmem hk_v4
                halone hexp_rfc hunf hz hr_nab htrust hfo0 hmf1 hlg_f hdst_hdr hsrc_inv_u hdst_inv_u hsrc_bv hdst_bv hs24_nz
                hno_icmp_err hquote_w_8 which_ hhop hfnh hflen_le_mtu hcar hwh htos_o httl_o hpr_o hsrc_o hdst_o hx_o
              refine finish hsp hto
                (ev := .timed (.own (.expireReasm4 eff.val k [f]) eff address (selectRoute4 r4 srcU eff) none)) ?_
                ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
              · rw [hheld_eq] at step; exact step
              · intro f' member
                obtain rfl := List.mem_singleton.mp member
                refine ⟨address, selectRoute4 r4 srcU eff, first, .inr (takenFor4_taking (s := se) hinv_eff hHost hAny hA4 hR4Eq
                  none (fun _ no => by cases no)), fun gw chosen => ⟨srcU.bv, ?_⟩⟩
                have longest := selectRoute4_longest_prefix s.host.routes4.to_slice s.host.routes4_len srcU eff
                have listed_ : s.host.routes4.to_slice.val.take s.host.routes4_len.val = r4 := by
                  simpa [liveRoutes4] using hinv.routes4Take
                rw [listed_, chosen] at longest
                exact longest
        have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
        by_cases hicmp : sl.key.protocol = 1#u8
        · obtain ⟨s6, hs6, hs6v, hs6l⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := sl.head } quote
              (by show sl.head.val ≤ quote.length; rw [hquote_l, htot_val]; omega))
          dsimp only at hs6v hs6l
          let b2 : Bool := decide (0 < s6.length ∧
            (byteAt (wire s6.val) 0 = 3 ∨ byteAt (wire s6.val) 0 = 4 ∨
             byteAt (wire s6.val) 0 = 5 ∨ byteAt (wire s6.val) 0 = 11 ∨ byteAt (wire s6.val) 0 = 12))
          have hb2 : v4.is_icmp_error s6 = ok b2 := v4_is_icmp_error_spec s6
          have hb2_iff : b2 = true ↔ 0 < s6.length ∧ icmp4IsErrorType (byteAt (wire s6.val) 0) = true := by
            simp only [b2, decide_eq_true_eq, icmp4IsErrorType]
          have hs6_w : wire s6.val = (z.invoking.drop sl.head.val).take (min sl.zero.val 8) := by
            rw [hs6v, wire_drop, hquote_w, List.drop_take]; congr 1; omega
          cases hb2_eq : b2 with
          | true =>
            rw [hb2_eq] at hb2
            obtain ⟨hs6_pos, hs6_err⟩ := hb2_iff.mp hb2_eq
            have hlen_gt : z.invoking.length > v4HeaderLen z.invoking := by
              have : (wire s6.val).length = s6.length := wire_length s6.val
              rw [hs6_w, List.length_take, List.length_drop, hinv_len'] at this; omega
            have hb_at : byteAt z.invoking (v4HeaderLen z.invoking) = byteAt (wire s6.val) 0 := by
              rw [hs6_w, ← hhl_sl]; unfold byteAt
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            have hsupp : Icmp4ErrorSuppressed false (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
                ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
                  broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
              left; left; exact ⟨by rw [hpr_inv, hicmp]; rfl, hlen_gt, by rw [hb_at]; exact hs6_err⟩
            exact mkSilent (.timed (.own (.expireReasm4 eff.val k []) eff {} none none))
              (by rw [hto_prefix, hmay_t]; simp only [core.slice.index.Slice.index, ↓reduceIte, hicmp_n, hicmp, hs6, hb2, bind_ok])
              (mkNormalStep (StepExpireReasm4Facts.step (cfg := own) (ch := ipChoices) {
                mem := hmem, key_v4 := hk_v4, timed_out := hexp_own, unfinished := hunf
                reply := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl (Or.inl hsupp)⟩))⟩
                state_eq := by simp [q, qr', hheld_eq] })) ⟨rfl, rfl, rfl, rfl, rfl⟩
          | false =>
            rw [hb2_eq] at hb2
            have hno_err : v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
                icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false := by
              intro _ hgt
              have hs6_pos : 0 < s6.length := by rw [hs6l, hquote_l, htot_val]; rw [← hhl_sl, hinv_len'] at hgt; omega
              have hb_at : byteAt z.invoking (v4HeaderLen z.invoking) = byteAt (wire s6.val) 0 := by
                rw [hs6_w, ← hhl_sl]; unfold byteAt
                rw [List.getElem?_take_of_lt (by rw [← hhl_sl, hinv_len'] at hgt; omega), List.getElem?_drop, Nat.add_zero]
              rw [hb_at]; by_contra he
              have hbt := hb2_iff.mpr ⟨hs6_pos, Bool.eq_true_of_not_eq_false he⟩
              rw [hb2_eq] at hbt; cases hbt
            exact mkSent hno_err
              (by rw [hto_prefix, hmay_t]; simp only [core.slice.index.Slice.index, ↓reduceIte, hicmp_n, hicmp, hs6, hb2, Bool.false_eq_true, bind_ok, htail_run])
        · have hno_err : v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
              icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false := by
            intro hp1v _; exfalso; apply hicmp; exact UScalar.eq_of_val_eq (by rw [← hpr_inv, hp1v]; rfl)
          exact mkSent hno_err (by rw [hto_prefix, hmay_t]; simp only [↓reduceIte, hicmp_n, hicmp, htail_run])
  · have hcond_f : (b1 && (sl.head > 0#usize)) = false := Bool.eq_false_iff.mpr hsend
    have hab_or_z0 : r_ent.zero = none ∨ r_ent.abandoned = true := by
      cases hp : sl.phase with
      | Free => rw [hp] at hsl_act; cases hsl_act
      | Held => rw [hp] at hsl_act; cases hsl_act
      | Abandoned =>
        rcases hmatch.phaseMatch with ⟨hg, _⟩ | ⟨_, hab⟩
        · rw [hp] at hg; cases hg
        · exact Or.inr hab
      | Gathering =>
        have hb1_t : b1 = true := by dsimp only [b1]; rw [hp]
        have hhd0 : sl.head.val = 0 := by simp only [hb1_t, Bool.true_and, decide_eq_false_iff_not] at hcond_f; scalar_tac
        exact Or.inl ((hmatch.gathering hp).head_zero_iff.mp hhd0)
    exact ⟨{ s.host with now := eff }, r1, [], .timed (.own (.expireReasm4 eff.val k []) eff {} none none), {
      run := by rw [hend_body, ite_eq_right hsend]
      step := mkNormalStep (StepExpireReasm4Facts.step (cfg := own) (ch := ipChoices) {
        mem := hmem, key_v4 := hk_v4, timed_out := hexp_own, unfinished := hunf
        reply := Or.inl ⟨rfl, hab_or_z0.imp id Or.inl⟩
        state_eq := by simp [q, qr', hheld_eq] })
      silent := ⟨rfl, rfl, rfl, rfl, rfl⟩
      inv := by
        have hqeq : ({ q with owed := q.owed ++ [], reasm := qr' } : Whole.State) = { q with reasm := qr' } := by simp only [List.append_nil]
        rw [hqeq]; exact hmk_inv { s.host with now := eff } q hinv_eff rfl
      count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
      now_eq := rfl, limit_last := rfl, want_wake := rfl, ident4_wake := rfl
      last6_eq := rfl, last6_until_eq := rfl, pmtu6_eq := rfl, has_pmtu6_eq := rfl
      path_mtu_entries_eq := rfl, payload_max_eq := rfl, config_eq := rfl, redir_eq := rfl
      icmp_count := rfl, icmp_len := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega
      owe_size := fun _ h => (nomatch h), hops := fun _ h => (nomatch h), slots_free := hslices }⟩

/-- Exact projection of `RoutedEndSlot4Post` to `.evolved (.configuredExpire4 ...)`
whenever `Routes4NoBcastTie e4 r4` holds. -/
theorem RoutedEndSlot4Post.toEvolvedStep_of_noBcastTie
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    {atIdx : Usize} {eff : U64} {ss : Slice reasm.Slot} {hvl : atIdx.val < ss.val.length}
    {h1 : StackHost R MB} {r1} {owe : List StackBoundary.Frame} {ev : IpNativeRoutedEv}
    (post : RoutedEndSlot4Post c₀ c e4 e6 r4 r6 g4 g6 s st atIdx eff ss hvl h1 r1 owe ev)
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hR4Eq : st.routes4 = r4)
    (hNoTie : Routes4NoBcastTie e4 r4)
    (own : ∀ first, st.lifetime (keyOf (ss.val[atIdx.val]'hvl).key) first =
      evolvedTimeout (st.settings c₀) (keyOf (ss.val[atIdx.val]'hvl).key))
    (hEv : (∃ e, ev = .evolved e) ∨ ev = .orderedExpire4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe) :
    ∃ e : IpEvolvedEv,
      IpNativeEvolvedStep c₀ st e
        { st with q := { st.q with
          owed := st.q.owed ++ owe
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } } := by
  rcases hEv with ⟨e, rfl⟩ | rfl
  · exact ⟨e, post.step⟩
  · have noTie : Routes4NoBcastTie e4 st.routes4 := by rwa [hR4Eq]
    exact ⟨.configuredExpire4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe,
      ipNativeRoutedStep_orderedExpire4_to_evolved_of_noBcastTie_for_host hHost noTie own post.step⟩

end RoutedLiftExpire4

#print axioms ipNativeRoutedInv_end_slot4_ordered
#print axioms RoutedEndSlot4Post.toEvolvedStep_of_noBcastTie

end StackGlue.Poll
