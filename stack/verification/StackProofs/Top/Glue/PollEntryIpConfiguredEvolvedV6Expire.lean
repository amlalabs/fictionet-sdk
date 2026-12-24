import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollNativeExpireKey
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import StackProofs.Top.Glue.PollNativeEndOwed6
import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Top.LaterClock

/-! Evolved IPv6 reassembly expiry (`v6.timed_out`, `Ip.end_slot`, `Ip.expire_key`)
directly on `IpEvolvedInv` with arbitrary live static routes `r4`/`r6`, producing
exact `Whole.Step (hostConfigWithStatic ... none sg6)` witnesses for
`IpEvolvedStep.routed` (or `.normal`) while preserving retained legacy IPv4
reassemblies and owed frames. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6X (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

private abbrev IpReasmV6X (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6ExpireEvolved

variable {R MB : Usize}

private theorem exp_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : β}
    (hx : x = ok a) (hf : f a = ok y) : (x >>= f) = ok y := by
  rw [hx, bind_tc_ok, hf]

/-- Update `s.reasm` and `q.reasm` inside `IpEvolvedInv` when `count`, `data_max`,
and `holding` are preserved and every surviving entry keeps `sound` and `v4Live`. -/
theorem IpEvolvedInv.with_reasm_eq
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig}
    (r1 : IpReasmV6X R MB) (qr1 : List (Key × Reassembly))
    (hrinv : ReasmInv (StackEffect.Tx.ipMem R MB) rCfg r1 qr1)
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max)
    (hhold : r1.holding = s.reasm.holding)
    (hsound : ∀ k r, (k, r) ∈ qr1 → IpLayerRuns.Sound r)
    (hv4 : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ qr1 → r.abandoned = false) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qr1 } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl, routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    reasm := ⟨rCfg, hrinv⟩, slotsFrozen := by show q.slots = r1.count.val; rw [hcnt]; exact hinv.slotsFrozen
    dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20 ∧ (1280 ≤ c.mtu.val → 1460 ≤ r1.data_max.val); rw [hdm]; exact hinv.dataRoom
    reassemblyData4 := by show q.reassembly_data4 = some r1.data_max.val; rw [hdm]; exact hinv.reassemblyData4
    sound := hsound, v4Live := hv4, holdNone := by show r1.holding = r1.count; rw [hhold, hcnt]; exact hinv.holdNone }

/-- Postcondition of `v6.timed_out` on `IpEvolvedInv` with arbitrary live static routes `r6`. -/
structure V6TimedOutEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (atIdx : Usize) (now : U64)
    (k : Key) (h' : IpHostV6X R MB) (owe : Option StackBoundary.Frame) (sg6 : Option U128) : Prop where
  timed_out_ok : v6.timed_out (StackEffect.Tx.ipMem R MB) s.host s.reasm atIdx now = ok h'
  route_ok : ∀ gw, sg6 = some gw → ∃ dst6,
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 now.val (some gw.bv)
  step : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.expireReasm6 now.val k owe)
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ k))
          errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' }
        { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
  core : HostSameCore s.host h'
  routes4 : h'.routes4 = s.host.routes4
  routes6 : h'.routes6 = s.host.routes6
  last6_until : h'.last6_until = s.host.last6_until
  icmp_len_le : h'.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f, owe = some f → f.bytes.length ≤ 1280
  /-- With no message owed the reassembly that ends has a reason of `QuietEnd6`. -/
  silent : owe = none → ∃ r, (k, r) ∈ q.reasm ∧
    QuietEnd6 (hostOf c e4 e6 g4 g6) r4 r6 q now.val r
  /-- The message owed goes over the longest static route to its destination. -/
  routed : ∀ f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 (redirOf s.host) now.val sg6 f

/-- Native `v6.timed_out` on `IpEvolvedInv` with arbitrary live static routes `r4`/`r6`. -/
theorem v6_timed_out_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (atIdx : Usize) (now : U64) (hnow_eq : now.val = s.host.now.val)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : Key) (r : Reassembly) (hmem : (k, r) ∈ q.reasm)
    {rCfg : HostConfig}
    (hreasm : ReasmInv (StackEffect.Tx.ipMem R MB) rCfg s.reasm q.reasm)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (hexp : r.deadline ≤ now.val)
    (hunf : ¬ ∃ n z, Finished r n z)
    (stored : ∀ z, r.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z) :
    ∃ h' owe sg6, V6TimedOutEvolvedPost c e4 e6 r4 r6 g4 g6 s q atIdx now k h' owe sg6 := by
  let mem := StackEffect.Tx.ipMem R MB
  let sl := ss.val[atIdx.val]'hvl
  obtain ⟨hvl', hslot⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl' = sl := rfl; rw [hsl_eq] at hslot
  have hk_v6 : ∃ sv dv iv, k = .v6 sv dv iv := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv6_sl] at hk; exact ⟨_, _, _, hk⟩
  have hr_nab : r.abandoned = false := by
    rcases hmatch.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath] at hab; cases hab
  have hG := hmatch.gathering hgath
  obtain ⟨z, hz⟩ : ∃ z, r.zero = some z := by
    cases hz0 : r.zero with
    | none => exact absurd (hG.head_zero_iff.mpr hz0) (by omega)
    | some z => exact ⟨z, rfl⟩
  have hzok := stored z hz
  obtain ⟨_, hhd128, hlg_eq, hv6_m⟩ := hG.zero_kept z hz
  rw [hv6_sl] at hv6_m
  obtain ⟨_, hnext_eq, _, hzh_eq, hinv_eq, _, _⟩ := hv6_m
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl2, unit, hunit_post⟩ := reasm_unit_spec mem s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
  have hunit := hunit_post.ok_eq; have hunit_app := hunit_post.val_append; have hunit_len := hunit_post.len_eq
  have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl; rw [hsl2] at hunit_app hunit_len
  obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
  have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
  have hblen0 := hsl0.memory_fit; have hswfs0 := hsl0.slot_wf
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hswf := hswfs0 atIdx.val hat
  have hhz_le_u : sl.head.val + sl.zero.val ≤ unit.length := by
    have h1 : sl.zero.val ≤ sl.reach.val := hswf.zeroBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
    have h2 : sl.reach.val ≤ s.reasm.data_max.val := hswf.reachBound
    split_ifs at hunit_len with hu
    · omega
    · rcases hswf.totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu' | ⟨hge, _⟩
      · exact absurd hu' hu
      · have hge' : sl.reach.val ≤ sl.total.val := hge; omega
  obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit (by show sl.head.val ≤ unit.length; omega))
  dsimp only at hinv_v hinv_l
  have hun_le_max : unit.length ≤ Usize.max := by scalar_tac
  obtain ⟨hz_end, hhz_ok, hhz_v⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := sl.zero) (by omega))
  obtain ⟨tail, htail_ok, htail_v, htail_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sl.head, «end» := hz_end } unit
      (by show sl.head.val ≤ hz_end.val; omega) (by show hz_end.val ≤ unit.length; omega))
  dsimp only at htail_v htail_l
  have hhd_len : (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = sl.head.val := by
    unfold slotHeadBytes; rw [List.slice_length]
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen0
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by
      unfold ceilDiv8; have := hreasm.wf.dataMaxAligned; omega
    have h128 : sl.head.val ≤ 128 := hhd128
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simp only [Slice.length] at hsb; omega
  have hinv_eq_hd : inv.val = slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val := by
    rw [hinv_v, hunit_app]; unfold List.slice
    rw [List.drop_zero, Nat.sub_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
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
  have hzq_sl : (Array.to_slice sl.zero_quote).val = sl.zero_quote.val :=
    (fun a : Std.Array U8 8#usize => by simp only [Array.to_slice, Slice.from_val]) sl.zero_quote
  have hzinv_cat : wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val) = z.invoking := by
    rw [wire_append, wire_append, hinv_eq_hd, hzq_sl, htail_eq_dat, hinv_eq]
  have hinv_40 : 40 ≤ inv.length := by rw [hinv_l, ← hzh_len]; exact hzok.head40
  have hinv_v6_src_dst : v6Version (wire inv.val) = 6 ∧ v6Src (wire inv.val) = v6Src z.invoking ∧
      v6Dst (wire inv.val) = v6Dst z.invoking := by
    have hpre : z.invoking.take inv.length = wire inv.val := by
      rw [← hzinv_cat, List.append_assoc, wire_append, List.take_append_of_le_length (by rw [wire_length]),
        List.take_of_length_le (by rw [wire_length])]
    have hfix := v6_fixed_header_prefix z.invoking inv.length hinv_40
    have hv := hfix.version; have hs := hfix.source; have hd := hfix.destination
    rw [hpre] at hv hs hd; exact ⟨hv.trans hzok.invV6, hs, hd⟩
  obtain ⟨hdst_nl, hdst_nsc0⟩ := hzok.invDestination
  have hmono_ms : s.host.limit.last.val ≤ now.val := by rw [hnow_eq]; exact hinv.limitLeNow
  have hmono : s.host.limit.last.val / 100 ≤ now.val / 100 := Nat.div_le_div_right hmono_ms
  have htail_drop : wire tail.val = z.invoking.drop (z.header.length + 8) := by
    rw [← hzinv_cat, List.append_assoc, wire_append, wire_append,
      List.drop_append, List.drop_eq_nil_of_le (by rw [wire_length, show inv.val.length = inv.length from rfl, hinv_l, hzh_len]; omega),
      List.nil_append, wire_length, show inv.val.length = inv.length from rfl, hinv_l, hzh_len,
      show sl.head.val + 8 - sl.head.val = 8 by omega,
      List.drop_append, List.drop_eq_nil_of_le (by rw [hzq_sl, hfrag_len]),
      List.nil_append, hzq_sl, hfrag_len, Nat.sub_self, List.drop_zero]
  obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper_skipping_ah tail sl.next 0#usize (tail.length + 1) (by omega))
  have hqu_eq : quotedUpperBy true (tail.length + 1) (wire tail.val) sl.next.val 0 =
      chainUpperBy true z.nextHeader 0 (z.invoking.drop (z.header.length + 8)) := by
    rw [hnext_eq, htail_drop]
    have h1 := Ipv6Carries.quotedUpperBy_eq_chainUpperBy true (z.invoking.drop (z.header.length + 8)) (tail.length + 1) z.nextHeader 0
      (by rw [← htail_drop, wire_length]; show tail.val.length < tail.length + 1; simp [Slice.length]) (Nat.zero_le _)
    simpa [List.drop_zero] using h1
  have hqu_eq' : quotedUpperBy true (tail.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) tail.val) sl.next.val (0#usize : Usize).val =
      chainUpperBy true z.nextHeader 0 (z.invoking.drop (z.header.length + 8)) := hqu_eq
  rw [hqu_eq'] at hou_eq
  have hnone_done : ∀ (h' : IpHostV6X R MB) (hrun : v6.timed_out mem s.host s.reasm atIdx now = ok h')
      (hcore' : HostSameCore s.host h')
      (hr4' : h'.routes4 = s.host.routes4) (hr6' : h'.routes6 = s.host.routes6)
      (hl6u' : h'.last6_until = s.host.last6_until)
      (hlast : h'.limit.last.val ≤ max s.host.limit.last.val now.val)
      (howes' : Owes mem h'.icmp q.owed) (hcnt' : h'.icmp.count = s.host.icmp.count)
      (hsz' : h'.icmp.size = s.host.icmp.size) (hlim' : LimitInv h'.limit q.errors6)
      (hquiet : QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 q now.val z.invoking z.linkGroup),
      ∃ h'_ owe sg6, V6TimedOutEvolvedPost c e4 e6 r4 r6 g4 g6 s q atIdx now k h'_ owe sg6 := by
    intro h' hrun hcore' hr4' hr6' hl6u' hlast howes' hcnt' hsz' hlim' hquiet
    have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
    have hinv' := ipEvolvedInv_of_hostSameCore hinv h' hcore' hr4' hr6' hl6u' rfl
      howes' hcnt' hsz' hinv.owedWire hlim' hlimNow'
    have hlen' : h'.icmp.len.val = s.host.icmp.len.val := by
      have h1 := howes'.frames_len; have h2 := hinv.owed.frames_len; omega
    exact ⟨h', none, none,
      { timed_out_ok := hrun
        route_ok := fun _ h => by cases h
        step := ⟨r, hmem, hk_v6, hexp, hunf, trivial,
          by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, hhn]⟩
        inv := by simpa [Whole.State.owe] using hinv'
        core := hcore', routes4 := hr4', routes6 := hr6', last6_until := hl6u'
        icmp_len_le := by omega
        owe_size := (fun _ h => by cases h)
        silent := fun _ => ⟨r, hmem, .inr (.inr ⟨z, hz, hquiet⟩)⟩
        routed := fun _ h => by cases h }⟩
  let rep : v6.Report6 := { error := .V6TimeExceeded 1#u8, group := false }
  have hcall_report : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ →
      v6.timed_out mem s.host s.reasm atIdx now =
        v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep →
      ∃ h' owe sg6, V6TimedOutEvolvedPost c e4 e6 r4 r6 g4 g6 s q atIdx now k h' owe sg6 := by
    intro hncar hto_eq
    obtain ⟨h', owe, hrep_ok, hcore', hr4', hr6', hl6u', hlast, howes', hcnt', hsz', hlim', hroute, hpost⟩ :=
      v6_report_evolved_3 s q now sl.cast hinv hmono inv (Array.to_slice sl.zero_quote) tail
        hinv_40 hinv_v6_src_dst.1 (by rw [hinv_v6_src_dst.2.2]; exact hdst_nl) rep
        (Or.inr (Or.inl ⟨1#u8, by decide, rfl⟩))
    rw [← hto_eq] at hrep_ok
    cases owe with
    | none =>
      exact hnone_done h' hrep_ok hcore' hr4' hr6' hl6u' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim') (by
        rw [hlg_eq]
        refine .of_report hinv hnow_eq hzok.inv40 (cast := sl.cast) ?_
        rw [hinv_v6_src_dst.2.1, hinv_v6_src_dst.2.2] at hpost
        rcases hpost with h | h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨src_, value, none, -⟩ | ⟨h, -⟩ | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · have same : src_ = ⟨BitVec.ofNat 128 (v6Src z.invoking)⟩ := UScalar.eq_of_val_eq
            (value.trans (Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)).symm)
          rw [same] at none
          exact .inr (.inr (.inr (.inr (.inr (.inl none)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
    | some f =>
      obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', hflen1280, hflenMtu, hftos, hftc, hfdst_f, howed, hsrc_a,
        pk, x, hx_eq, henc, hmay, hexts, htail_pk, hi_enc⟩ := hpost
      have hrouted : RoutedFrame6 c e4 e6 r6 g4 g6 (redirOf s.host) s.host.now.val
          (selectRoute6 r6 ⟨BitVec.ofNat 128 (v6Src (wire inv.val))⟩ s.host.now) f :=
        .of_encodes hinv (henc Ipv6Walk.C (fun _ => rfl)) (hfdst_f.trans
          (Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)).symm) howed
      rw [hinv_v6_src_dst.2.1] at hs_nz hs_nl hs_nm hfdst_f
      rw [hinv_v6_src_dst.2.2] at hallow hsrc_a
      dsimp only [rep] at hallow hx_eq
      obtain ⟨hdst_nm, huni_cast⟩ := hallow.resolve_right (by decide)
      have hlg_f : z.linkGroup = false := by rw [hlg_eq, huni_cast]; rfl
      let sg6 := selectRoute6 r6 (UScalar.ofNatCore (v6Src (wire inv.val) % 2 ^ 128) (Nat.mod_lt _ (by decide))) s.host.now
      let c' : Config := { c with gateway6 := sg6.getD c.gateway6 }
      have hcfg_eq : hostOf c' e4 e6 g4 g6 = hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6 :=
        hostConfigWithStatic_v6_eq c e4 e6 g4 g6 sg6 (fun gw hgw => (hroute gw hgw).1)
      have hnforb : ¬ Icmp6ErrorForbidden
          ⟨z.invoking, z.linkGroup, (hostOf c' e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ false := by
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
      have hcat_eq : wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val) = z.invoking := hzinv_cat
      have hquote : Icmp6Quote (40 - 40) (z.invoking.take (v6ErrorInspectLength z.invoking))
          ((wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232) := by
        unfold Icmp6Quote ipv6MinMtu; rw [hcat_eq, hzok.invInspect, List.take_of_length_le (le_refl _)]; exact ⟨by omega, rfl⟩
      have herr_for : Icmp6ErrorFor (protocolConfig6 (hostOf c' e4 e6 g4 g6)) z.invoking .reassemblyTimeout x :=
        ⟨hzok.invFragExt, (wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232, by rw [hx_eq]; rfl⟩
      have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c' e4 e6 g4 g6)) (nodeAddresses (hostOf c' e4 e6 g4 g6))
          ⟨z.invoking, z.linkGroup, (hostOf c' e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
          .reassemblyTimeout f.bytes x := by
        refine ⟨hzok.inv40, hzok.invV6, by rw [hx_eq]; exact hnforb, (fun h => by cases h), herr_for,
          ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail_pk, hi_enc, ?_⟩, hfdst_f, hsrc_a⟩
        rw [hx_eq]; exact hquote
      have hpast_le : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
        intro t ht; simp only [List.mem_map] at ht; obtain ⟨x0, hx0, rfl⟩ := ht
        exact le_trans (hinv.limit.past_le_last x0 hx0) hmono
      have hrep_for : Icmp6ReportFor (protocolConfig6 (hostOf c' e4 e6 g4 g6)) (nodeAddresses (hostOf c' e4 e6 g4 g6))
          ⟨z.invoking, z.linkGroup, (hostOf c' e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
          .reassemblyTimeout False ipChoices.burst ipChoices.perSecond (now.val / ipChoices.tickMs)
          (q.errors6.map (· / ipChoices.tickMs)) (some (f.bytes, x)) :=
        ⟨by decide, by decide, hpast_le, hinv.limit.rate_limited,
          by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl', hresp⟩
      have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
      let q' : Whole.State := { q.owe q.paths (some f) with errors6 := q.errors6 ++ (Option.map (fun _ => now.val) (some f)).toList }
      have hinv' := ipEvolvedInv_of_hostSameCore (q' := q') hinv h' hcore' hr4' hr6' hl6u' rfl
        (by simpa [q', Whole.State.owe] using howes') hcnt' hsz'
        (fun g hg => by
          simp only [q', Whole.State.owe, Option.toList, List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hinv.owedWire g hg
          · exact ⟨hflenMtu, hftos⟩)
        (by simpa [q'] using hlim') hlimNow'
      have hlen' : h'.icmp.len.val = s.host.icmp.len.val + 1 := by
        have h1 := howes'.frames_len; have h2 := hinv.owed.frames_len; simp at h1; omega
      have hstep : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
          (.expireReasm6 now.val k (some f))
          { q.owe q.paths (some f) with
            reasm := q.reasm.filter (fun p => decide (p.1 ≠ k))
            errors6 := q.errors6 ++ ((some f).map (fun _ => now.val)).toList } := by
        rw [← hcfg_eq]
        refine ⟨r, hmem, hk_v6, ?_, hunf,
          ⟨z, some (f.bytes, x), f.bytes, x, hz, hr_nab, hrep_for, rfl, rfl, by rw [hftos, hftc]⟩,
          by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, hhn]⟩
        exact hexp
      exact ⟨h', some f, sg6,
        { timed_out_ok := hrep_ok
          route_ok := fun gw hgw => ⟨_, by rw [hnow_eq]; exact (hroute gw hgw).2⟩
          step := hstep, inv := hinv'
          core := hcore', routes4 := hr4', routes6 := hr6', last6_until := hl6u'
          icmp_len_le := by omega
          owe_size := (fun f' h => by cases h; exact hflen1280)
          silent := (fun none => by cases none)
          routed := fun f' h => by cases h; rw [hnow_eq]; exact hrouted }⟩
  have hto_eval : v6.timed_out mem s.host s.reasm atIdx now =
      match ou with
      | none => v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
      | some (pr_u, up_u) =>
        if pr_u = 58#u8 then
          if up_u < Slice.len tail then
            do let b_up ← Slice.index_usize tail up_u
               if (b_up < 128#u8) || (b_up = 137#u8) then ok s.host
               else v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
          else v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
        else v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep := by
    unfold v6.timed_out; simp only [core.slice.index.Slice.index]
    refine v6_step_bind hslot (v6_step_bind hunit (v6_step_bind hinv_ok (v6_step_bind hhz_ok (v6_step_bind htail_ok (v6_step_bind hou_ok ?_)))))
    cases ou with
    | none => simp [lift, bind_ok, rep]
    | some pr_up =>
      rcases pr_up with ⟨pr_u, up_u⟩; dsimp only
      by_cases h58 : pr_u = 58#u8
      · subst h58; rw [v6_if_t rfl]
        change (if up_u < Slice.len tail then do
            let i3 ← tail.index_usize up_u
            if (decide (i3 < 128#u8) || decide (i3 = 137#u8)) = true then ok s.host
            else do let s_1 ← lift (Array.to_slice sl.zero_quote)
                    v6.report mem s.host now sl.cast (Array.make 3#usize [inv, s_1, tail]) rep
          else do let s_1 ← lift (Array.to_slice sl.zero_quote)
                  v6.report mem s.host now sl.cast (Array.make 3#usize [inv, s_1, tail]) rep) = _
        by_cases hlt_up : up_u < Slice.len tail
        · rw [v6_if_t hlt_up, v6_if_t hlt_up]; congr 1; funext b_up
          by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true <;> simp [lift, rep]
        · rw [v6_if_f hlt_up, v6_if_f hlt_up]; simp [lift, bind_ok, rep]
      · rw [v6_if_f h58]
        change (match pr_u with
          | UScalar.mk (58#8) => _
          | _ => do let s_1 ← lift (Array.to_slice sl.zero_quote)
                    v6.report mem s.host now sl.cast (Array.make 3#usize [inv, s_1, tail]) rep) = _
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
    · subst h58; rw [v6_if_t rfl] at hto_eval
      by_cases hlt_up : up_u < Slice.len tail
      · rw [v6_if_t hlt_up] at hto_eval
        have hlt_v : up_u.val < tail.length := hlt_up
        obtain ⟨b_up, hb_ok, hb_v⟩ := ok_of_spec (Slice.index_usize_spec tail up_u hlt_v)
        rw [hb_ok, bind_ok] at hto_eval
        have hb_byte : b_up.val = byteAt z.invoking (up_u.val + (z.header.length + 8)) := by
          have h1 : (wire tail.val)[up_u.val]? = some (UInt8.ofBitVec b_up.bv) := by
            unfold wire; rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [Slice.length] using hlt_v), ← hb_v]; rfl
          have h2 : byteAt (wire tail.val) up_u.val = b_up.val := by unfold byteAt; rw [h1]; rfl
          rw [← h2, htail_drop]; unfold byteAt; rw [List.getElem?_drop, Nat.add_comm]
        by_cases hcond_i : ((b_up < 128#u8) || (b_up = 137#u8)) = true
        · rw [v6_if_t hcond_i] at hto_eval
          exact hnone_done s.host hto_eval (hostSameCore_refl s.host) rfl rfl rfl (le_max_left _ _) hinv.owed rfl rfl hinv.limit (by
            have size : tail.length = z.invoking.length - (z.header.length + 8) := by
              have := congrArg List.length htail_drop; rw [wire_length, List.length_drop] at this; exact this
            have about : b_up.val < 128 ∨ b_up.val = 137 := by
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond_i
              exact hcond_i.imp id (congrArg UScalar.val)
            rw [hb_byte, ← Nat.add_assoc] at about
            refine .inl (.inl ⟨up_u.val + z.header.length + 8, ?_, ?_, ?_, about⟩)
            · rw [hzok.invUpperShift, ← hou_eq]; rfl
            · dsimp only; rw [hzok.invInspect]; omega
            · dsimp only; omega)
        · have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
            rintro ⟨off, hcu, _, _, hb_bad⟩
            rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
            obtain ⟨_, hoff_eq⟩ := hcu; subst hoff_eq
            dsimp only at hb_bad; rw [Nat.add_assoc, ← hb_byte] at hb_bad
            apply hcond_i; simp only [Bool.or_eq_true, decide_eq_true_eq]
            rcases hb_bad with h1 | h2
            · exact Or.inl (by show b_up.val < (128#u8 : U8).val; exact h1)
            · exact Or.inr (UScalar.eq_of_val_eq h2)
          rw [v6_if_f hcond_i] at hto_eval
          exact hcall_report hncar hto_eval
      · have hge_v : tail.length ≤ up_u.val := Nat.le_of_not_lt hlt_up
        have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
          rintro ⟨off, hcu, _, hlen_off, _⟩
          rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
          obtain ⟨_, hoff_eq⟩ := hcu; subst hoff_eq
          have htl_len : tail.length = z.invoking.length - (z.header.length + 8) := by
            have := congrArg List.length htail_drop; rw [wire_length, List.length_drop] at this; exact this
          dsimp only at hlen_off; omega
        rw [v6_if_f hlt_up] at hto_eval
        exact hcall_report hncar hto_eval
    · have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
        rintro ⟨off, hcu, h58_eq, _, _⟩
        rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
        exact h58 (UScalar.eq_of_val_eq hcu.1)
      rw [v6_if_f h58] at hto_eval
      exact hcall_report hncar hto_eval

/-- Postcondition of `Ip.end_slot` on an expired IPv6 slot in `IpEvolvedInv`. -/
structure EndSlot6EvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (atIdx : Usize) (eff : U64)
    (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length)
    (h1 : IpHostV6X R MB) (r1 : IpReasmV6X R MB)
    (owe : Option StackBoundary.Frame) (sg6 : Option U128) : Prop where
  end_slot_ok : Ip.end_slot (StackEffect.Tx.ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 }
  route_ok : ∀ gw, sg6 = some gw → ∃ dst6,
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 eff.val (some gw.bv)
  step : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
          errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
          errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  core : HostSameCore { s.host with now := eff } h1
  routes4 : h1.routes4 = s.host.routes4
  routes6 : h1.routes6 = s.host.routes6
  last6_until : h1.last6_until = s.host.last6_until
  icmp_len_le : h1.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f, owe = some f → f.bytes.length ≤ 1280
  /-- With no message owed the reassembly that ends has a reason of `QuietEnd6`. -/
  silent : owe = none → ∃ r, (keyOf (ss.val[atIdx.val]'hvl).key, r) ∈ q.reasm ∧
    QuietEnd6 (hostOf c e4 e6 g4 g6) r4 r6 q eff.val r
  /-- The message owed goes over the longest static route to its destination. -/
  routed : ∀ f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 (redirOf s.host) eff.val sg6 f
  slots_freed : ∀ ss1, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }

/-- Native `Ip.end_slot` on an expired IPv6 slot in `IpEvolvedInv`. -/
theorem end_slot6_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (r_ent : Reassembly) (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    {rCfg : HostConfig}
    (hreasm : ReasmInv (StackEffect.Tx.ipMem R MB) rCfg s.reasm q.reasm)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp_rfc : r_ent.deadline ≤ eff.val) :
    ∃ h1 r1 owe sg6, EndSlot6EvolvedPost c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe sg6 := by
  let mem := StackEffect.Tx.ipMem R MB
  let sl := ss.val[atIdx.val]'hvl; let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl_slot_eq : ss.val[atIdx.val]'hvl_slot = sl := rfl; rw [hsl_slot_eq] at hslot_ok
  have hinv_eff : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff } } q :=
    hinv.with_now heff_ge heff_lt
  obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
  have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq
    have hh : sl.phase = .Held := (hsl0.held_iff atIdx.val hat).mpr heq.symm
    change sl.phase.isActive = true at hsl_act; rw [hh] at hsl_act; cases hsl_act
  obtain ⟨hvl_f, r1, hfree_post⟩ := reasm_free_spec mem rCfg s.reasm q.reasm atIdx hreasm hat hhold_ne ss hss
  have hfree_ok := hfree_post.ok_eq; have hrinv1 := hfree_post.inv
  have hcnt1 := hfree_post.count_eq; have hdm1 := hfree_post.data_max_eq; have hhold1 := hfree_post.holding_eq
  have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
      q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) = qr' := by
    have : ss.val[atIdx.val]'hvl_f = sl := rfl; rw [this, hsl_act]; rfl
  rw [hqr'_eq] at hrinv1
  obtain ⟨r1', hfree_wf⟩ :=
    reasm_free_wf_spec mem s.reasm atIdx hreasm.wf.laws hreasm.wf.dataMaxBound
      hreasm.wf.dataMaxAligned hreasm.wf.holdingBound hat hhold_ne
      ⟨ss, bs, hss, hbs, hsl0.count_le, hsl0.memory_fit, hsl0.slot_wf, fun i hi _ => hsl0.held_iff i hi, hsl0.keys_distinct⟩
  have hfree_ok' := hfree_wf.ok_eq; rw [hfree_ok, Result.ok.injEq] at hfree_ok'; subst hfree_ok'
  obtain ⟨ss1, bs1, hsl1⟩ := hfree_wf.wf.memSlices
  obtain ⟨_, _, _, hss1_set, _⟩ := hfree_wf.slices_after ss bs ss1 bs1 hss hbs hsl1.slots_ref hsl1.memory_ref
  have hslices : ∀ ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
      ss'.val = ss.val.set atIdx.val { sl with phase := .Free } := by
    intro ss' h'; rw [hsl1.slots_ref, Result.ok.injEq] at h'; subst h'; exact hss1_set hvl
  let b1 : Bool := match sl.phase with | .Free => false | .Gathering => true | .Abandoned => false | .Held => false
  have hb1_ok : (match sl.phase with
      | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false) = ok b1 := by
    dsimp only [b1]; cases sl.phase <;> rfl
  have hmk_inv : ∀ (h1 : IpHostV6X R MB) (q_mid : Whole.State),
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1 } q_mid → q_mid.reasm = q.reasm →
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 } { q_mid with reasm := qr' } := by
    intro h1 q_mid hm hqm
    exact hm.with_reasm_eq r1 qr' hrinv1 hcnt1 hdm1 hhold1
      (fun k0 r0 hm0 => hm.sound k0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1))
      (fun s0 d0 p0 i0 r0 hm0 => hm.v4Live s0 d0 p0 i0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1))
  have hk6 : ∃ sv dv iv, k = .v6 sv dv iv := by dsimp only [k]; unfold keyOf; rw [hv6]; exact ⟨_, _, _, rfl⟩
  by_cases hsend : (b1 && (sl.head > 0#usize)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsend
    obtain ⟨hb1_t, hhd_pos⟩ := hsend
    have hgath : sl.phase = .Gathering := by
      cases hp : sl.phase with | Gathering => rfl | Free | Abandoned | Held => simp [b1, hp] at hb1_t
    have hhd_pos_n : 0 < sl.head.val := by scalar_tac
    obtain ⟨h1, owe, sg6, hto_p⟩ :=
      v6_timed_out_evolved { s with host := { s.host with now := eff } } q hinv_eff atIdx eff rfl hat
        ss bs hss hbs hvl hgath hhd_pos_n hv6 k r_ent hmem hreasm hmatch hexp_rfc hunf (hinv6 k r_ent hmem hk6).1
    have hinv1 := hmk_inv h1 { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList } hto_p.inv rfl
    refine ⟨h1, r1, owe, sg6,
      { end_slot_ok := ?_, route_ok := hto_p.route_ok, step := hto_p.step, inv := hinv1
        count := hcnt1, data_max := hdm1, holding := hhold1, core := hto_p.core
        routes4 := hto_p.routes4, routes6 := hto_p.routes6, last6_until := hto_p.last6_until
        icmp_len_le := hto_p.icmp_len_le, owe_size := hto_p.owe_size
        silent := hto_p.silent, routed := hto_p.routed, slots_freed := hslices }⟩
    have hto_ok' : v6.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok h1 := hto_p.timed_out_ok
    unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
    refine exp_bind hslot_ok (exp_bind hb1_ok ?_)
    have hcond_t : (b1 && (sl.head > 0#usize)) = true := by simp [hb1_t, hhd_pos]
    have hv6' : sl.key.version = .V6 := hv6; simp only [hcond_t, ↓reduceIte, hv6']
    exact exp_bind hto_ok' (exp_bind hfree_ok rfl)
  · have hcond_f : (b1 && (sl.head > 0#usize)) = false := Bool.eq_false_iff.mpr hsend
    let h1 : IpHostV6X R MB := { s.host with now := eff }
    have hinv1 := hmk_inv h1 q hinv_eff rfl
    have hq1_eq :
        ({ q.owe q.paths none with
          reasm := qr'
          errors6 := q.errors6 ++ ((none : Option StackBoundary.Frame).map (fun _ => eff.val)).toList } : Whole.State) =
        { q with reasm := qr' } := by simp [Whole.State.owe]
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 eff.val k none)
        { q.owe q.paths none with
          reasm := qr'
          errors6 := q.errors6 ++ ((none : Option StackBoundary.Frame).map (fun _ => eff.val)).toList } := by
      refine StepExpireReasm6Facts.step (r := r_ent)
        { mem := hmem, key_v6 := hk6, timed_out := hexp_rfc, unfinished := hunf, reply := trivial
          state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qr', Whole.State.owe, hhn] }
    refine ⟨h1, r1, none, none,
      { end_slot_ok := ?_, route_ok := (fun _ h => by cases h), step := hstep, inv := by rw [hq1_eq]; exact hinv1
        count := hcnt1, data_max := hdm1, holding := hhold1, core := hostSameCore_refl _
        routes4 := rfl, routes6 := rfl, last6_until := rfl
        icmp_len_le := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega
        owe_size := (fun _ h => by cases h), slots_freed := hslices
        silent := fun _ => ⟨r_ent, hmem, ?_⟩, routed := (fun _ h => by cases h) }⟩
    rotate_left
    · rcases hmatch.phaseMatch with ⟨gathering, _⟩ | ⟨_, abandoned⟩
      · refine .inl ((hmatch.gathering gathering).head_zero_iff.mp ?_)
        have : b1 = true := by dsimp only [b1, sl]; rw [gathering]
        rw [this, Bool.true_and, decide_eq_false_iff_not] at hcond_f
        scalar_tac
      · exact .inr (.inl abandoned)
    unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
    refine exp_bind hslot_ok (exp_bind hb1_ok ?_)
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, bind_ok]; exact exp_bind hfree_ok rfl

/-- Postcondition of `Ip.expire_key` on an IPv6 key in `IpEvolvedInv`. -/
structure ExpireKey6EvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (key : reasm.Key) (eff : U64)
    (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List IpEvolvedEv) : Prop where
  expire_key_ok : Ip.expire_key (StackEffect.Tx.ipMem R MB) s key eff = ok s1
  pre_cases : (pre = [] ∧ s1 = s ∧ q0 = q) ∨
    (∃ owe sg6, pre = [.routed (.expireReasm6 eff.val (keyOf key) owe) eff.val none sg6] ∧
      (∀ gw, sg6 = some gw → ∃ dst6, LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 eff.val (some gw.bv)) ∧
      Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.expireReasm6 eff.val (keyOf key) owe) q0 ∧
      s1.host.now = eff ∧ q0.sent4 = q.sent4 ∧
      EndOwed6 c e4 e6 r4 r6 g4 g6 (redirOf s.host) q eff.val (keyOf key) owe sg6)
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q0
  reasm6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  config : s1.host.config = s.host.config
  now_le : s1.host.now.val ≤ eff.val
  sent4 : q0.sent4 = q.sent4
  reasm_subset : ∀ e ∈ q0.reasm, e ∈ q.reasm
  key_unexpired : ∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.deadline

/-- Native `Ip.expire_key` on an IPv6 key in `IpEvolvedInv`. -/
theorem expire_key6_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv6 : key.version = .V6) (eff : U64)
    (alone : (∃ r, (keyOf key, r) ∈ q.reasm) ∨ ∀ e ∈ q.reasm, eff.val < e.2.deadline)
    (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0 pre, ExpireKey6EvolvedPost c e4 e6 r4 r6 g4 g6 s q key eff s1 q0 pre := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨rCfg, hreasm⟩ := hinv.reasm
  have hk6 : ∃ sv dv iv, keyOf key = .v6 sv dv iv := by unfold keyOf; rw [hv6]; exact ⟨_, _, _, rfl⟩
  obtain ⟨ss, bs, idx, hfind_post⟩ := reasm_find_spec mem rCfg s.reasm q.reasm key hreasm hcanon
  have hss := hfind_post.slots_ref; have hbs := hfind_post.memory_ref
  have hfind := hfind_post.ok_eq; have hle := hfind_post.le_count; have hmiss := hfind_post.missing
  by_cases hlt : idx.val < s.reasm.count.val
  · obtain ⟨r_ent, hfound_at⟩ := hfind_post.found_at hlt
    have hact := hfound_at.active; have hkey := hfound_at.key_eq
    have hmemq := hfound_at.mem; have hmatch := hfound_at.slot_matches
    obtain ⟨ss', bs', b, hexp_at⟩ := reasm_expired_at mem rCfg s.reasm q.reasm idx eff hreasm hlt
    have hvl' := hexp_at.idx_lt; have hexp_post := hexp_at.post
    have hss' := hexp_post.slots_ref; have hbs' := hexp_post.memory_ref
    have hexp_ok := hexp_post.ok_eq; have hb_iff := hexp_post.expired_iff
    rw [hss, Result.ok.injEq] at hss'; subst hss'
    rw [hbs, Result.ok.injEq] at hbs'; subst hbs'
    cases b with
    | false =>
      have hnot : ¬ ((ss.val[idx.val]'hvl').phase.isActive = true ∧
          (ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) := by
        intro h; have := hb_iff.mpr h; cases this
      refine ⟨s, q, [],
        { expire_key_ok := by
            rw [ip_expire_key_run _ _ _ _ _ hfind, ite_eq_right fun same => by rw [same] at hlt; omega]
            refine exp_bind hexp_ok ?_; simp
          pre_cases := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, reasm6 := hinv6
          count := rfl, data_max := rfl, holding := rfl, config := rfl, now_le := heff_ge, sent4 := rfl
          reasm_subset := fun _ he => he
          key_unexpired := fun r hr => by
            have hq_eq : r = r_ent := pairwise_unique_val hreasm.pairwise hr hmemq; subst hq_eq
            have h1 := hmatch.firstEq; have h2 := hmatch.timeoutEq
            have hn2 : ¬ ((ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
              fun h => hnot ⟨hact, h⟩
            omega }⟩
    | true =>
      obtain ⟨hsl_act, _⟩ := hb_iff.mp rfl
      obtain ⟨r_e2, hentry⟩ := hexp_post.on_expired rfl
      have hmem2 := hentry.mem; have hmatch2 := hentry.slot_matches
      have hexp2 : r_e2.deadline ≤ eff.val := by
        exact hentry.past_timeout
      have hkey_eq : (ss.val[idx.val]'hvl').key = key := hkey
      have hmem3 : (keyOf (ss.val[idx.val]'hvl').key, r_ent) ∈ q.reasm := by rw [hkey_eq]; exact hmemq
      have hq_eq : r_e2 = r_ent := pairwise_unique_val hreasm.pairwise hmem2 hmem3; subst hq_eq
      have hv6' : (ss.val[idx.val]'hvl').key.version = .V6 := by rw [hkey_eq]; exact hv6
      obtain ⟨h1, r1, owe, sg6, hes⟩ :=
        end_slot6_evolved s q hinv (reasmV6Inv_stored hinv6) idx eff heff_ge heff_lt hlt ss bs hss hbs hvl'
          hsl_act hv6' r_e2 hmem2 hreasm hmatch2 (hunf _ hmem2) hexp2
      have hstep := hes.step; have hinv1 := hes.inv
      rw [hkey_eq] at hstep hinv1
      have hnow1 : h1.now = eff := hes.core.now_eq
      refine ⟨{ s with host := h1, reasm := r1 }, _,
        [.routed (.expireReasm6 eff.val (keyOf key) owe) eff.val none sg6],
        { expire_key_ok := by
            rw [ip_expire_key_run _ _ _ _ _ hfind, ite_eq_right fun same => by rw [same] at hlt; omega]
            refine exp_bind hexp_ok ?_; simp only [↓reduceIte]; exact hes.end_slot_ok
          pre_cases := Or.inr ⟨owe, sg6, rfl, hes.route_ok, hstep, hnow1, rfl,
            by have := hes.silent; rwa [hkey_eq] at this, hes.routed⟩
          inv := hinv1
          reasm6 := fun k0 r0 hm0 hk0 => hinv6 k0 r0 (List.mem_filter.mp hm0).1 hk0
          count := hes.count, data_max := hes.data_max, holding := hes.holding
          config := hes.core.config, now_le := le_of_eq (by rw [hnow1]), sent4 := rfl
          reasm_subset := fun _ he => (List.mem_filter.mp he).1
          key_unexpired := fun r hr => by have := (List.mem_filter.mp hr).2; simp at this }⟩
  · have hidx : idx = s.reasm.count := UScalar.eq_of_val_eq (by omega)
    refine ⟨s, q, [],
      { expire_key_ok := by
          subst hidx
          exact ip_expire_key_none_due hreasm
            (alone.resolve_left fun ⟨r, held⟩ => hmiss rfl r held) hfind
        pre_cases := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, reasm6 := hinv6
        count := rfl, data_max := rfl, holding := rfl, config := rfl, now_le := heff_ge, sent4 := rfl
        reasm_subset := fun _ he => he
        key_unexpired := fun r hr => absurd hr (hmiss hidx r) }⟩

end V6ExpireEvolved

#print axioms IpEvolvedInv.with_reasm_eq
#print axioms v6_timed_out_evolved
#print axioms end_slot6_evolved
#print axioms expire_key6_evolved

end StackGlue.Poll
