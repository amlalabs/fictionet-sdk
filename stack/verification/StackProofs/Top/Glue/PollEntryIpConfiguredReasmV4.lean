import StackProofs.Top.Glue.PollEntryIpConfiguredArriveV4
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import IpLayer.Top.LaterClock

/-! Configured IPv4 reassembly expiry and held-datagram release specs directly
on `IpConfiguredInv` with live static routes (`r4`, `r6`), retained legacy IPv4
owed frames, and retained legacy IPv4 reassemblies:
- `end_slot4_configured` (native `Ip.end_slot` on an active IPv4 slot, using
  `v4_timed_out_configured` so current-address slots emit Time Exceeded over
  live `r4` while replaced-address legacy slots expire silently from native
  `addressed4`/`may_report4`),
- `expire_key4_configured` (native `Ip.expire_key` on any `.V4` key, preserving
  all non-matching legacy IPv4 and live IPv6 slots),
- `V4HeldConfigured`, `v4_held_configured_held`, `v4_held_configured_release`
  (native `held` and `release` with optional `v4.refused` over live `r4`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4ReasmExpiryConfigured

variable {R MB : Usize}

private abbrev IpHostR4 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

private abbrev IpReasmR4 (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- Replace `s.reasm` and filter one key out of `q.reasm` inside `IpConfiguredInv`. -/
theorem IpConfiguredInv.with_reasm_filter
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    {reasmCfg : HostConfig}
    (hto : ∀ k, timeout reasmCfg k = timeout (hostOf c e4 e6 g4 g6) k)
    {r1 : IpReasmR4 R MB} {k : FictionetSpec.Ip.Host.Key}
    (hr1 : ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg r1
      (q.reasm.filter (fun e => decide (e.1 ≠ k))))
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max)
    (hhold : r1.holding = r1.count) :
    IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } where
  memLaws := hinv.memLaws; cfgEq := hinv.cfgEq; cfgOk := hinv.cfgOk; pmax := hinv.pmax.frame rfl rfl rfl
  addr4 := hinv.addr4; addr6 := hinv.addr6
  groups4Len := hinv.groups4Len; groups4Take := hinv.groups4Take
  groups6Len := hinv.groups6Len; groups6Take := hinv.groups6Take
  last4 := hinv.last4; last4Redir := hinv.last4Redir; redirGateway := hinv.redirGateway; last6 := hinv.last6
  reasm := ⟨reasmCfg, hto, hr1⟩
  owed := hinv.owed; icmpCountHalf := hinv.icmpCountHalf
  icmpSizeMtu := hinv.icmpSizeMtu; icmpSizeMax := hinv.icmpSizeMax
  owedWire := hinv.owedWire; owedOk6 := hinv.owedOk6
  limit := hinv.limit; limit4 := hinv.limit4; limitLeNow := hinv.limitLeNow; nowBelowMax := hinv.nowBelowMax
  paths := hinv.paths; ident4Valid := hinv.ident4Valid; ident4Clock := hinv.ident4Clock
  ident4Deadline := hinv.ident4Deadline; sent4Ids := hinv.sent4Ids; heldNone := hinv.heldNone
  anyIpOff := hinv.anyIpOff
  routes4Len := hinv.routes4Len; routes4Take := hinv.routes4Take
  routes6Len := hinv.routes6Len; routes6Take := hinv.routes6Take
  expiry6Min := hinv.expiry6Min; expiry4Min := hinv.expiry4Min; agedLe := hinv.agedLe
  slotsFrozen := by show q.slots = r1.count.val; rw [hcnt]; exact hinv.slotsFrozen
  ringFrozen := hinv.ringFrozen
  dataRoom := by show FictionetSpec.Ip.Host.limit4 _ ≤ r1.data_max.val + 20; rw [hdm]; exact hinv.dataRoom
  reassemblyData4 := by show q.reassembly_data4 = some r1.data_max.val; rw [hdm]; exact hinv.reassemblyData4
  sound := fun k0 r0 hm => hinv.sound k0 r0 (List.mem_filter.mp hm).1
  v4Live := fun s0 d0 p0 i0 r0 hm => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm).1
  pmtu := hinv.pmtu; pmtu4 := hinv.pmtu4; acquiring4 := hinv.acquiring4
  sixLen := hinv.sixLen; six := hinv.six; sixValid := hinv.sixValid; holdNone := hhold

private theorem end_bind_r4 {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- Postcondition of native `Ip.end_slot` on an active IPv4 slot in `IpConfiguredInv`. -/
structure EndSlot4ConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (atIdx : Usize) (eff : U64) (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length)
    (h1 : IpHostR4 R MB) (r1 : IpReasmR4 R MB) (owe : List StackBoundary.Frame) : Prop where
  run : Ip.end_slot (StackEffect.Tx.ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 }
  inv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
    { q with owed := q.owed ++ owe,
             reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  now_eq : h1.now.val = eff.val
  limit_last : h1.limit.last = s.host.limit.last
  config_eq : h1.config = s.host.config
  slots_free : ∀ ss1,
    (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
      ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }
  outcome :
    owe = [] ∨
    ∃ (src dst nh : U32) (f : StackBoundary.Frame) (dg : Ipv4Datagram),
      owe = [f] ∧ IsLocal4 e4 dst ∧
      FirstHop4Static c e4 r4 (redirOf s.host) eff dst src 0#u8 nh ∧
      f.nextHop = natBytes 4 nh.val ∧ Carries4 dg f ∧ Ipv4Whole dg ∧
      dg.header.protocol.toNat = 1 ∧ dg.header.src.toNat = dst.val ∧
      dg.header.dst.toNat = src.val ∧ f.bytes.length ≤ c.mtu.val

/-- Native `Ip.end_slot` on an active IPv4 reassembly slot in `IpConfiguredInv`:
emits Time Exceeded over live `r4` when the slot has a fragment-zero header
addressed to a current `e4` address and the rate limit allows, or expires
silently (including replaced-address legacy IPv4 slots whose destination is no
longer in `e4`), freeing only slot `atIdx` and keeping all other slots and owed
frames intact. -/
theorem end_slot4_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    {reasmCfg : HostConfig}
    (hto : ∀ k, timeout reasmCfg k = timeout (hostOf c e4 e6 g4 g6) k)
    (hreasm : ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg s.reasm q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmatch : SlotMatches reasmCfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent) :
    ∃ h1 r1 owe, EndSlot4ConfiguredPost c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe := by
  let mem := StackEffect.Tx.ipMem R MB
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl_slot_eq : ss.val[atIdx.val]'hvl_slot = sl := rfl
  rw [hsl_slot_eq] at hslot_ok
  have hinv_eff : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff } } q :=
    hinv.with_now eff heff_ge heff_lt
  obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
  have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq
    have hh : sl.phase = .Held := (hsl0.held_iff atIdx.val hat).mpr heq.symm
    change sl.phase.isActive = true at hsl_act; rw [hh] at hsl_act; cases hsl_act
  obtain ⟨hvl_f, r1, hfree_post⟩ := reasm_free_spec mem reasmCfg s.reasm q.reasm atIdx hreasm hat hhold_ne ss hss
  have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
      q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) = qr' := by
    have : ss.val[atIdx.val]'hvl_f = sl := rfl
    rw [this, hsl_act]; rfl
  have hrinv1 : ReasmInv mem reasmCfg r1 qr' := by rw [← hqr'_eq]; exact hfree_post.inv
  obtain ⟨r1', hfree_wf⟩ := reasm_free_wf_spec mem s.reasm atIdx hreasm.wf.laws hreasm.wf.dataMaxBound
    hreasm.wf.dataMaxAligned hreasm.wf.holdingBound hat hhold_ne
    ⟨ss, bs, hss, hbs, hsl0.count_le, hsl0.memory_fit, hsl0.slot_wf, fun i hi _ => hsl0.held_iff i hi, hsl0.keys_distinct⟩
  have hr1_eq : r1 = r1' := Result.ok_injective (hfree_post.ok_eq.symm.trans hfree_wf.ok_eq)
  subst hr1_eq
  obtain ⟨ss1, bs1, hsl1⟩ := hfree_wf.wf.memSlices
  obtain ⟨_, _, _, hss1_set, _⟩ := hfree_wf.slices_after ss bs ss1 bs1 hss hbs hsl1.slots_ref hsl1.memory_ref
  have hslices : ∀ ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
      ss'.val = ss.val.set atIdx.val { sl with phase := .Free } := by
    intro ss' h'; rw [hsl1.slots_ref, Result.ok.injEq] at h'; subst h'; exact hss1_set hvl
  have hhold1_cnt : r1.holding = r1.count := by rw [hfree_post.holding_eq, hfree_post.count_eq]; exact hinv.holdNone
  let b1 : Bool := match sl.phase with | .Gathering => true | _ => false
  have hb1_ok : (match sl.phase with | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false) = ok b1 := by
    dsimp only [b1]; cases sl.phase <;> rfl
  by_cases hsend : (b1 && (sl.head > 0#usize)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsend
    obtain ⟨hb1_t, hhd_pos⟩ := hsend
    have hgath : sl.phase = .Gathering := by cases hp : sl.phase <;> simp [b1, hp] at hb1_t ⊢
    obtain ⟨h1, owe, hto_post⟩ := v4_timed_out_configured hinv_eff hreasm atIdx eff hat ss bs hss hbs hvl hgath
      (by scalar_tac) hv4 k r_ent hmatch
    have hinv1 := hto_post.inv.with_reasm_filter hto hrinv1 hfree_post.count_eq hfree_post.data_max_eq hhold1_cnt
    refine ⟨h1, r1, owe, ?_, hinv1, hfree_post.count_eq, hfree_post.data_max_eq, hfree_post.holding_eq,
      by rw [hto_post.same_non_icmp], by rw [hto_post.same_non_icmp], by rw [hto_post.same_non_icmp],
      hslices, ?_⟩
    · have hto_run : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok h1 := hto_post.run
      have hv4' : sl.key.version = .V4 := hv4
      unfold Ip.end_slot
      rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
      refine end_bind_r4 hslot_ok (end_bind_r4 hb1_ok ?_)
      have hcond_t : (b1 && (sl.head > 0#usize)) = true := by simp [hb1_t, hhd_pos]
      simp only [hcond_t, ↓reduceIte, hv4']
      exact end_bind_r4 hto_run (end_bind_r4 hfree_post.ok_eq rfl)
    · rcases hto_post.outcome with ⟨hnil, _, _⟩ | ⟨dst, nh, f, dg, heq, hloc, hhop, hnh, hcar, hwh, hpr, hsr, hds, _, hlen⟩
      · exact Or.inl hnil
      · exact Or.inr ⟨_, dst, nh, f, dg, heq, hloc, by simpa [redirOf] using hhop, hnh, hcar, hwh, hpr, hsr, hds, hlen⟩
  · have hcond_f : (b1 && (sl.head > 0#usize)) = false := Bool.eq_false_iff.mpr hsend
    let h1 : IpHostR4 R MB := { s.host with now := eff }
    have hinv1 : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { q with owed := q.owed ++ [], reasm := qr' } := by
      simpa only [List.append_nil] using
        hinv_eff.with_reasm_filter hto hrinv1 hfree_post.count_eq hfree_post.data_max_eq hhold1_cnt
    refine ⟨h1, r1, [], ?_, hinv1, hfree_post.count_eq, hfree_post.data_max_eq, hfree_post.holding_eq,
      rfl, rfl, rfl, hslices, Or.inl rfl⟩
    unfold Ip.end_slot
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
    refine end_bind_r4 hslot_ok (end_bind_r4 hb1_ok ?_)
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact end_bind_r4 hfree_post.ok_eq rfl

/-- Postcondition of native `Ip.expire_key` for an IPv4 key on `IpConfiguredInv`. -/
structure ExpireKey4ConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (key : reasm.Key) (eff : U64)
    (s1 : StackDriven.IpState R MB) (q0 : Whole.State) : Prop where
  run : Ip.expire_key (StackEffect.Tx.ipMem R MB) s key eff = ok s1
  inv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s1 q0
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  config : s1.host.config = s.host.config
  now_ge : s.host.now.val ≤ s1.host.now.val
  now_le : s1.host.now.val ≤ eff.val
  limit_last : s1.host.limit.last = s.host.limit.last
  sent4 : q0.sent4 = q.sent4
  errors6 : q0.errors6 = q.errors6
  unexpired : ∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.first + timeout (hostOf c e4 e6 g4 g6) (keyOf key)
  reasm_subset : ∀ e ∈ q0.reasm, e ∈ q.reasm
  other_kept : ∀ e ∈ q.reasm, e.1 ≠ keyOf key → e ∈ q0.reasm

/-- Native `Ip.expire_key` on any `.V4` key in `IpConfiguredInv`: expires only
that key when its deadline has passed, keeping every other reassembly slot
(including legacy IPv4 and live IPv6 slots) and all retained owed frames. -/
theorem expire_key4_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv4 : key.version = .V4)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0, ExpireKey4ConfiguredPost c e4 e6 r4 r6 g4 g6 s q key eff s1 q0 := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨reasmCfg, hto, hreasm⟩ := hinv.reasm
  obtain ⟨ss, bs, idx, hfind⟩ := reasm_find_spec mem reasmCfg s.reasm q.reasm key hreasm hcanon
  by_cases hlt : idx.val < s.reasm.count.val
  · obtain ⟨hvl, r_ent, hact, hkey, hmemq, hmatch⟩ := hfind.found hlt
    obtain ⟨ss', bs', hvl', b, hexp⟩ := reasm_expired_spec mem reasmCfg s.reasm q.reasm idx eff hreasm hlt
    have hss_eq : ss = ss' := Result.ok_injective (hfind.slots_ref.symm.trans hexp.slots_ref)
    have hbs_eq : bs = bs' := Result.ok_injective (hfind.memory_ref.symm.trans hexp.memory_ref)
    subst hss_eq; subst hbs_eq
    cases b with
    | false =>
      have hnot : ¬ ((ss.val[idx.val]'hvl').phase.isActive = true ∧
          (ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
        fun h => by have := hexp.expired_iff.mpr h; cases this
      refine ⟨s, q, ?_, hinv, rfl, rfl, rfl, rfl, Nat.le_refl _, heff_ge, rfl, rfl, rfl, ?_, fun _ h => h, fun _ h _ => h⟩
      · unfold Ip.expire_key
        refine end_bind_r4 hfind.ok_eq ?_
        simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
        exact end_bind_r4 hexp.ok_eq (by simp)
      · intro r hr
        have hq_eq : r = r_ent := pairwise_unique_val hreasm.pairwise hr hmemq
        subst hq_eq
        have h1 := hmatch.firstEq
        have h2 := hmatch.timeoutEq
        rw [hto (keyOf key)] at h2
        have hn2 : ¬ ((ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
          fun h => hnot ⟨hact, h⟩
        omega
    | true =>
      obtain ⟨hsl_act, _⟩ := hexp.expired_iff.mp rfl
      have hv4' : (ss.val[idx.val]'hvl').key.version = .V4 := by rw [hkey]; exact hv4
      have hmatch' : SlotMatches reasmCfg s.reasm.data_max.val bs idx.val (ss.val[idx.val]'hvl')
          (keyOf (ss.val[idx.val]'hvl').key) r_ent := by
        simpa [hkey] using hmatch
      obtain ⟨h1, r1, owe, hend⟩ := end_slot4_configured hinv hto hreasm idx eff heff_ge heff_lt hlt
        ss bs hfind.slots_ref hfind.memory_ref hvl' hsl_act hv4' r_ent hmatch'
      let qr' := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[idx.val]'hvl').key))
      refine ⟨{ s with host := h1, reasm := r1 }, { q with owed := q.owed ++ owe, reasm := qr' },
        ?_, hend.inv, hend.count, hend.data_max, hend.holding, hend.config_eq,
        by rw [hend.now_eq]; exact heff_ge, by rw [hend.now_eq], hend.limit_last, rfl, rfl, ?_, ?_, ?_⟩
      · unfold Ip.expire_key
        refine end_bind_r4 hfind.ok_eq ?_
        simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
        refine end_bind_r4 hexp.ok_eq ?_
        simp only [↓reduceIte]; exact hend.run
      · intro r hr
        simp only [qr', List.mem_filter, decide_eq_true_eq, hkey] at hr
        exact absurd rfl hr.2
      · intro e he; exact (List.mem_filter.mp he).1
      · intro e he hne; exact List.mem_filter.mpr ⟨he, decide_eq_true (by rw [hkey]; exact hne)⟩
  · have hge : s.reasm.count.val ≤ idx.val := Nat.le_of_not_lt hlt
    have hlt_f : ¬ (idx < s.reasm.count) := by scalar_tac
    refine ⟨s, q, ?_, hinv, rfl, rfl, rfl, rfl, Nat.le_refl _, heff_ge, rfl, rfl, rfl, ?_, fun _ h => h, fun _ h _ => h⟩
    · unfold Ip.expire_key
      refine end_bind_r4 hfind.ok_eq ?_; simp [hlt_f]
    · intro r hr
      exact False.elim (hfind.missing (UScalar.eq_of_val_eq (Nat.le_antisymm hfind.le_count hge)) r hr)

end V4ReasmExpiryConfigured

section V4HeldConfigured

variable {R MB : Usize}

private abbrev IpTakesInst (R MB : Usize) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    (StackEffect.Tx.ipMem R MB)

/-- Held-datagram invariant for a completed IPv4 reassembly directly on
`IpConfiguredInv` with live `r4`/`r6` and retained legacy reassemblies/owed frames. -/
structure V4HeldConfigured
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) where
  idx : Usize
  k : FictionetSpec.Ip.Host.Key
  r : FictionetSpec.Ip.Host.Reassembly
  n : Nat
  z : FictionetSpec.Ip.Host.Zero
  body : Bytes
  code : Nat
  cast : fictionet_interface_packets.LinkCast
  unit : Slice U8
  u : fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))
  reasmCfg : HostConfig
  timeoutEq : ∀ k0, timeout reasmCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0
  heldInv : ReasmHeldInv (StackEffect.Tx.ipMem R MB) reasmCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ k))) idx k
  idxLt : idx.val < s.reasm.count.val
  holdingEq : s.reasm.holding = idx
  slotV4 : ∀ ss, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V4 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit (StackEffect.Tx.ipMem R MB) s.reasm idx = ok unit
  heldOk : v4.held (StackEffect.Tx.ipMem R MB) s.host cast unit = ok (some u)
  memQ : (k, r) ∈ q.reasm
  heldEq : q.held = some k
  kV4 : ∃ sv dv pr i, k = .v4 sv dv pr i
  finished : Finished r n z
  fitLimit : FitsReassembly4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 z.header.length n
  reasmBody : Reassembles r.fragments n body
  reasmEcn : ReassemblyEcn r.fragments code
  fullEq : wire unit.val = reassembledEcn4 z.header n code ++ body
  linkEq : (castOf cast != .unicast) = z.linkGroup
  whole : Whole4 (wire unit.val)
  outcome :
    (v4Protocol (wire unit.val) ≠ 1 ∧
      ∃ out, Recv4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
        ∃ pr d, out = .transport pr d ∧ ReadUp4 u (.upward (.transport pr d))) ∨
    (v4Protocol (wire unit.val) = 1 ∧
      IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) ∧
      ∃ out, RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
        (∃ pr e, out = .error pr e ∧ ReadUp4 u (.upward (.error pr e))) ∧
        ∀ t st, ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t st (wire unit.val) (castOf cast) act [] st)
  transportEq : ∀ pr dg, u = .Upward (.Transport pr dg) →
    wire dg.packet.val = wire unit.val ∧ dg.link = cast
  invAfterRelease : ∀ r',
    ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg r' (q.reasm.filter (fun e => decide (e.1 ≠ k))) →
    r'.count = s.reasm.count → r'.data_max = s.reasm.data_max → r'.holding = r'.count →
    IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with reasm := r' }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }

/-- Native `Takes.held` on `V4HeldConfigured` returns `ok (some hd.u)`. -/
theorem v4_held_configured_held
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hd : V4HeldConfigured c e4 e6 r4 r6 g4 g6 s q) :
    (IpTakesInst R MB).held s = ok (some hd.u) := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv4, hcast⟩ := hd.slotV4 ss hsl.slots_ref
  have hge_f : ¬ (hd.idx ≥ s.reasm.count) := by have := hd.idxLt; scalar_tac
  obtain ⟨sl, hsl_ok, hsl_eq⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
  have hss' : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss := hsl.slots_ref
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s = _
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
  rw [hd.holdingEq]
  simp only [hge_f, ↓reduceIte, hss', bind_ok, hsl_ok, hunit']
  rw [hsl_eq, hv4, hcast]; exact hd.heldOk

/-- Native `Holds.release` on `V4HeldConfigured`: frees the held slot, keeps all
other slots (including legacy IPv4 and live IPv6 slots) and owed frames, and
when `refused = some (some which)` ticks monotonically and runs
`v4_refused_configured` over live `r4`. -/
theorem v4_held_configured_release
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hd : V4HeldConfigured c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (refused : Option (Option Refused)) :
    ∃ s' owe,
      (IpTakesInst R MB).HoldsInst.release s now refused = ok s' ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 s'
        { q with owed := q.owed ++ owe,
                 reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)),
                 held := none } ∧
      s'.host.limit.last = s.host.limit.last ∧
      s.host.now.val ≤ s'.host.now.val ∧
      ((refused = none ∨ refused = some none) → s'.host = s.host ∧ owe = []) := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨r', hrel⟩ := reasm_release_spec mem hd.reasmCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  have hinv_rel := hd.invAfterRelease r' hrel.inv hrel.count_eq hrel.data_max_eq hrel.holding_count
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv4, hcast⟩ := hd.slotV4 ss hsl.slots_ref
  obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem s.reasm hd.idx hd.heldInv.wf hd.idxLt ss hsl.slots_ref
  have hlt : hd.idx < s.reasm.count := by have := hd.idxLt; scalar_tac
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  cases refused with
  | none =>
    refine ⟨{ s with reasm := r' }, [], ?_, by simpa only [List.append_nil] using hinv_rel, rfl, Nat.le_refl _,
      fun _ => ⟨rfl, rfl⟩⟩
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [hd.holdingEq]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel.ok_eq]
  | some o =>
    cases o with
    | none =>
      refine ⟨{ s with reasm := r' }, [], ?_, by simpa only [List.append_nil] using hinv_rel, rfl, Nat.le_refl _,
        fun _ => ⟨rfl, rfl⟩⟩
      change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) = _
      unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
      rw [hd.holdingEq]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel.ok_eq]
    | some which =>
      obtain ⟨eff, h1, htp⟩ := host_tick_val mem s.host now
      have hnow_lt : s.host.now.val < U64.max := hinv_rel.nowBelowMax
      have heff_ge : s.host.now.val ≤ eff.val := by have := htp.eff_val; omega
      have heff_lt : eff.val < U64.max := by have := htp.eff_val; omega
      have hinv1 : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r' }
          { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none } := by
        rw [htp.host_eq]; exact hinv_rel.with_now eff heff_ge heff_lt
      obtain ⟨h2, owe, href⟩ := v4_refused_configured hinv1 eff hd.cast hd.unit which
      have hrun : (IpTakesInst R MB).HoldsInst.release s now (some (some which)) = ok { s with host := h2, reasm := r' } := by
        have hrr : v4.refused mem h1 eff hd.cast hd.unit which = ok h2 := href.run
        change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) = _
        unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
        rw [hd.holdingEq]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit']
        rw [hv4, hcast, htp.run, bind_ok]
        change (do
          let h ← v4.refused mem h1 eff hd.cast hd.unit which
          let r ← reasm.Reassembly.release mem s.reasm
          ok { s with host := h, reasm := r }) = _
        rw [hrr, bind_tc_ok, hrel.ok_eq, bind_tc_ok]
      refine ⟨{ s with host := h2, reasm := r' }, owe, hrun, href.inv,
        by rw [href.same_core, htp.host_eq], by rw [href.same_core, htp.host_eq]; exact heff_ge,
        fun h => by rcases h with h | h <;> cases h⟩

end V4HeldConfigured

#print axioms IpConfiguredInv.with_reasm_filter
#print axioms end_slot4_configured
#print axioms expire_key4_configured
#print axioms v4_held_configured_held
#print axioms v4_held_configured_release

end StackGlue.Poll
