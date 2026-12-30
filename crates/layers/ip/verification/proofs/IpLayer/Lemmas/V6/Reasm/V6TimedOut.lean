import IpLayer.Lemmas.ReportFramesAtClock
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.OwedSameLimit4
import IpLayer.Lemmas.ReportPrefixInv
import IpLayer.Top.Routed.ReportRoom
import IpLayer.Top.Routed.FirstHop6
import IpLayer.Top.Routed.Reasons6

/-! # The end of an IPv6 reassembly at its deadline (`v6.timed_out`), with any static routes

`v6_timed_out_routed`: the step of the rules, the Time Exceeded owed and where it goes, or the reason why none is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4 IpLayerTop IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What `v6.timed_out` leaves on an expired IPv6 slot: the host `h'` and the Time Exceeded `owe`, if any. -/
structure TimedOut6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (atIdx : Usize)
    (now : U64) (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : Option StackBoundary.Frame)
    (left : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  prefix_ : ∃ ring, ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops
  run : v6.timed_out mem s.host s.reasm atIdx now = ok h'
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices left (.expireReasm6 now.val k owe)
    { left.owe left.paths owe with
      reasm := left.reasm.filter (fun p => decide (p.1 ≠ k)),
      errors6 := left.errors6 ++ (owe.map (fun _ => now.val)).toList }
  core : HostSameCore s.host h'
  last : h'.limit.last.val ≤ now.val
  owes : Owes mem h'.icmp (left.owed ++ owe.toList)
  size : h'.icmp.size = s.host.icmp.size
  limit : LimitInv h'.limit (left.errors6 ++ (owe.map (fun _ => now.val)).toList)
  sent : ∀ f, owe = some f → f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧
    ∃ dst, Goes6 (hop6Of (router6 c r6 dst now) e6 dst) dst f
  quiet : owe = none → QuietEnd6 (hostOf c e4 e6 g4 g6) r4 r6 left now.val r

/-- The end of a reassembly whose first fragment was `stored`, though the host may have lost the address since: the
host as it is now decides the source, the route and the rate. -/
theorem v6_timed_out_routed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (entries : r6 ≠ [] → ∀ e ∈ q.paths.routes, e.key.ipv6 = false)
    {tableCfg : HostConfig} (table : ReasmInv mem tableCfg s.reasm q.reasm)
    (atIdx : Usize) (now : U64)
    (hnow_eq : now.val = s.host.now.val)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches tableCfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (hexp : r.deadline ≤ now.val)
    (hunf : ¬ ∃ n z, Finished r n z)
    (stored : ∀ z, r.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z) :
    ∃ h' owe left drops, TimedOut6 mem c e4 e6 r4 r6 g4 g6 s q atIdx now k r h' owe left drops := by
  let sl := ss.val[atIdx.val]'hvl
  obtain ⟨hvl', hslot⟩ := reasm_slot_spec mem s.reasm atIdx table.wf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl' = sl := rfl; rw [hsl_eq] at hslot
  have hk_v6 : ∃ sv dv iv, k = .v6 sv dv iv := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv6_sl] at hk; exact ⟨_, _, _, hk⟩
  have hr_nab : r.abandoned = false := by
    rcases hmatch.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath] at hab; cases hab
  have hG := hmatch.gathering hgath
  have hhd0_iff := hG.head_zero_iff
  have hzero_m := hG.zero_kept
  obtain ⟨z, hz⟩ : ∃ z, r.zero = some z := by
    cases hz0 : r.zero with
    | none => exact absurd (hhd0_iff.mpr hz0) (by omega)
    | some z => exact ⟨z, rfl⟩
  have hzok := stored z hz
  obtain ⟨_, hhd128, hlg_eq, hv6_m⟩ := hzero_m z hz
  rw [hv6_sl] at hv6_m
  obtain ⟨hzero_le_dm, hnext_eq, hfield_eq, hzh_eq, hinv_eq, _, _⟩ := hv6_m
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl2, unit, hunit_post⟩ :=
    reasm_unit_spec mem s.reasm atIdx table.wf hat hnf_sl ss bs hss hbs
  have hunit := hunit_post.ok_eq
  have hunit_app := hunit_post.val_append
  have hunit_len := hunit_post.len_eq
  have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl; rw [hsl2] at hunit_app hunit_len
  obtain ⟨ss0, bs0, hsl0⟩ := table.wf.memSlices
  have hss0 := hsl0.slots_ref
  have hbs0 := hsl0.memory_ref
  have hblen0 := hsl0.memory_fit
  have hswfs0 := hsl0.slot_wf
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hswf := hswfs0 atIdx.val hat
  have hhz_le_u : sl.head.val + sl.zero.val ≤ unit.length := by
    have h1 : sl.zero.val ≤ sl.reach.val := hswf.zeroBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
    have h2 : sl.reach.val ≤ s.reasm.data_max.val := hswf.reachBound
    split_ifs at hunit_len with hu
    · omega
    · have h3 := hswf.totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
      rcases h3 with hu' | ⟨hge, _⟩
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
      Nat.le_trans (Nat.mul_le_mul_right _ hat) (Nat.le_of_add_right_le hblen0)
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := table.wf.dataMaxAligned; omega
    have h128 : sl.head.val ≤ 128 := hhd128
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simp only [Slice.length] at hsb; omega
  have hinv_eq_hd : inv.val = slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val := by
    rw [hinv_v, hunit_app]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have htail_eq_dat : tail.val = slotDataBytes bs s.reasm.data_max.val atIdx.val sl.zero.val := by
    rw [htail_v, hunit_app, hhz_v]; unfold List.slice
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hhd_len]), List.nil_append, hhd_len, Nat.sub_self, List.drop_zero,
      show sl.head.val + sl.zero.val - sl.head.val = sl.zero.val by omega]
    unfold slotDataBytes List.slice
    rw [List.take_take]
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
    have hv := hfix.version
    have hs := hfix.source
    have hd := hfix.destination
    rw [hpre] at hv hs hd
    exact ⟨hv.trans hzok.invV6, hs, hd⟩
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
  have hzinv_l : z.invoking.length = z.header.length + 8 + tail.length := by
      rw [← hzinv_cat, wire_length, List.length_append, List.length_append,
        show inv.val.length = inv.length from rfl, hinv_l, hzh_len, hzq_sl]
      have h8 : sl.zero_quote.val.length = 8 := by simp
      have htl : tail.val.length = tail.length := rfl
      omega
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
  have clock_eq : now = s.host.now := UScalar.eq_of_val_eq hnow_eq
  -- A silent end, with its reason.
  have silent : ∀ {left drops ring}
      (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops) (h' : _) (hrun : v6.timed_out mem s.host s.reasm atIdx now = ok h')
      (hcore' : HostSameCore s.host h') (hlast : h'.limit.last.val ≤ max s.host.limit.last.val now.val)
      (howes' : Owes mem h'.icmp left.owed) (hsz' : h'.icmp.size = s.host.icmp.size)
      (hlim' : LimitInv h'.limit left.errors6)
      (reason : QuietEnd6 (hostOf c e4 e6 g4 g6) r4 r6 left now.val r),
      ∃ h'_ owe out ds, TimedOut6 mem c e4 e6 r4 r6 g4 g6 s q atIdx now k r h'_ owe out ds := by
    intro left drops ring prefix_ h' hrun hcore' hlast howes' hsz' hlim' reason
    have state := prefix_.state
    have entry : (k, r) ∈ left.reasm := by rw [state]; exact hmem
    have noHeld : left.held = none := by rw [state]; exact hinv.heldNone
    exact ⟨h', none, left, drops,
      { prefix_ := ⟨ring, prefix_⟩
        run := hrun
        step := ⟨r, entry, hk_v6, hexp, hunf, trivial, by simp [Whole.State.owe, noHeld]⟩
        core := hcore'
        last := by omega
        owes := by simpa using howes'
        size := hsz'
        limit := by simpa using hlim'
        sent := fun _ h => by cases h
        quiet := fun _ => reason }⟩
  -- Helper when `v6.timed_out` falls through to `v6.report` with `¬ carriesIcmp6ErrorOrRedirect`:
  let rep : v6.Report6 := { error := .V6TimeExceeded 1#u8, group := false }
  have hcall_report : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ →
      v6.timed_out mem s.host s.reasm atIdx now =
        v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep →
      ∃ h' owe left drops, TimedOut6 mem c e4 e6 r4 r6 g4 g6 s q atIdx now k r h' owe left drops := by
    intro hncar hto_eq
    let source : U128 := ⟨BitVec.ofNat 128 (v6Src z.invoking)⟩
    have source_val : source.val = v6Src z.invoking := Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)
    obtain ⟨h', owe, ring, left, drops, hrep_ok, prefix_, hcore', hlast, howes', hcnt', hsz', hlim', hpost⟩ :=
      v6_report_spec_3 mem c e4 e6 g4 g6 (router6 c r6 source now) s.host q now sl.cast hinv.memLaws hinv.cfgEq hinv.cfgOk hinv.addr6
        (hinv.report_room_at_clock (by rw [← hnow_eq, callNow_val]; exact Nat.min_le_left _ _) now.val)
        hinv.owed hinv.icmpSizeMtu
        (fun held => path6_least hinv.pmtu hinv.pmax (hinv.cfgOk.mtu6 held)) hinv.icmpCountHalf hinv.limit hmono inv (Array.to_slice sl.zero_quote) tail
        hinv_40 hinv_v6_src_dst.1 (by rw [hinv_v6_src_dst.2.2]; exact hdst_nl) (fun src from_ => by
          have : src = source := UScalar.eq_of_val_eq (by rw [from_, hinv_v6_src_dst.2.1, source_val])
          rw [this, clock_eq]
          exact hinv.next_hop6 source) rep (Or.inr (Or.inl ⟨1#u8, by decide, rfl⟩))
    rw [← hto_eq] at hrep_ok
    have state := prefix_.state
    have kept := prefix_.routed_inv hinv
    have errors := congrArg Whole.State.errors6 state
    change left.errors6 = q.errors6 at errors
    rw [← errors] at hlim' hpost
    cases owe with
    | none =>
      refine silent prefix_ h' hrep_ok hcore' hlast (by simpa using howes') hsz' (by simpa using hlim')
        (.inr (.inr ⟨z, hz, ?_⟩))
      rw [hinv_v6_src_dst.2.1, hinv_v6_src_dst.2.2] at hpost
      rcases hpost with zero | one | group | ⟨group, _⟩ | ⟨none, _⟩ | ⟨src_, from_, noHop, _⟩ | ⟨full, _⟩ | limit
      · exact .inl (.inr (.inr (.inr (.inl zero))))
      · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, one⟩))))))
      · exact .inl (.inr (.inr (.inr (.inr (.inl group)))))
      · refine .inl (.inr (.inr (.inl ⟨rfl, group.imp_right fun other => ?_⟩)))
        show z.linkGroup = true
        rw [hlg_eq]
        cases link : sl.cast <;> first | exact absurd link other | rfl
      · exact .inr (.inr (.inr (.inr (no_own_unicast6 c e4 none g4 g6))))
      · refine .inr (.inr (.inr (.inl ?_)))
        have : src_ = source := UScalar.eq_of_val_eq (by rw [from_, source_val])
        rw [this] at noHop
        have never := hinv.paths.first_hop6 entries (selectRoute6_longest _ source now) e4 e6 r4 g4 g6
          (destination6 z.invoking) 0
        rw [noHop, source_val, ← source6_eq z.invoking hzok.inv40] at never
        have paths := congrArg Whole.State.paths state
        change left.paths = q.paths at paths
        simpa only [paths] using never
      · refine .inr (.inr (.inl ?_))
        rw [kept.ringFrozen, kept.messages, full]
      · exact .inr (.inl limit)
    | some f =>
      obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', hflen, hfits, ⟨src_, hsrc_v, goes⟩, hsrc_a,
        pk, x, hx_eq, henc, hmay, hexts, htail_pk, hi_enc⟩ := hpost
      have goes' : Goes6 (hop6Of (router6 c r6 src_ now) e6 src_) src_ f := by
        have : src_ = source := UScalar.eq_of_val_eq (by rw [hsrc_v, hinv_v6_src_dst.2.1, source_val])
        rw [this] at goes ⊢; exact goes
      have hftos := goes.tos; have hftc := goes.traffic_class
      have hfdst_f := goes.destination.trans hsrc_v
      rw [hinv_v6_src_dst.2.1] at hs_nz hs_nl hs_nm hfdst_f
      rw [hinv_v6_src_dst.2.2] at hallow hsrc_a
      dsimp only [rep] at hallow hx_eq
      obtain ⟨hdst_nm, huni_cast⟩ := hallow.resolve_right (by decide)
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
      have hcat_eq : wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val) = z.invoking := hzinv_cat
      have hquote : Icmp6Quote (40 - 40) (z.invoking.take (v6ErrorInspectLength z.invoking))
          ((wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232) := by
        unfold Icmp6Quote ipv6MinMtu; rw [hcat_eq, hzok.invInspect, List.take_of_length_le (le_refl _)]; exact ⟨by omega, rfl⟩
      have herr_for : Icmp6ErrorFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) z.invoking .reassemblyTimeout x :=
        ⟨hzok.invFragExt,
          (wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232, by rw [hx_eq]; rfl⟩
      have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
          ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
          .reassemblyTimeout f.bytes x := by
        refine ⟨hzok.inv40, hzok.invV6, by rw [hx_eq]; exact hnforb, (fun h => by cases h), herr_for,
          ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail_pk, hi_enc, ?_⟩, hfdst_f, hsrc_a⟩
        rw [hx_eq]; exact hquote
      have hpast_le : ∀ t ∈ left.errors6.map (· / 100), t ≤ now.val / 100 := by
        intro t ht; simp only [List.mem_map] at ht; obtain ⟨x0, hx0, rfl⟩ := ht
        exact le_trans (kept.limit.past_le_last x0 hx0) hmono
      have hrep_for : Icmp6ReportFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
          ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
          .reassemblyTimeout False ipChoices.burst ipChoices.perSecond (now.val / ipChoices.tickMs)
          (left.errors6.map (· / ipChoices.tickMs)) (some (f.bytes, x)) :=
        ⟨by decide, by decide, hpast_le, kept.limit.rate_limited,
          by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl', hresp⟩
      have entry : (k, r) ∈ left.reasm := by rw [state]; exact hmem
      exact ⟨h', some f, left, drops,
        { prefix_ := ⟨ring, prefix_⟩
          run := hrep_ok
          step := ⟨r, entry, hk_v6, hexp, hunf, ⟨z, some (f.bytes, x), f.bytes, x, hz, hr_nab, hrep_for, rfl, rfl, by rw [hftos, hftc]⟩, by simp [Whole.State.owe, kept.heldNone]⟩
          core := hcore'
          last := by omega
          owes := howes'
          size := hsz'
          limit := hlim'
          sent := fun g same => by cases same; exact ⟨hflen, hfits, src_, goes'⟩
          quiet := fun none => by cases none }⟩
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
    unfold v6.timed_out
    simp only [core.slice.index.Slice.index]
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
          refine silent .unneeded s.host hto_eval (hostSameCore_refl s.host) (le_max_left _ _) hinv.owed rfl hinv.limit
            (.inr (.inr ⟨z, hz, .inl (.inl ⟨up_u.val + z.header.length + 8, ?_, ?_, ?_, ?_⟩)⟩))
          · rw [hzok.invUpperShift, ← hou_eq]; rfl
          · show up_u.val + z.header.length + 8 < v6ErrorInspectLength z.invoking
            rw [hzok.invInspect, hzinv_l]; omega
          · show up_u.val + z.header.length + 8 < z.invoking.length
            rw [hzinv_l]; omega
          · show byteAt z.invoking (up_u.val + z.header.length + 8) < 128 ∨
              byteAt z.invoking (up_u.val + z.header.length + 8) = 137
            rw [Nat.add_assoc, ← hb_byte]
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond_i
            exact hcond_i.imp id fun same => by rw [same]; rfl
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
          rintro ⟨off, hcu, _, hlt_off, _⟩
          rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
          obtain ⟨_, hoff_eq⟩ := hcu; subst hoff_eq
          dsimp only at hlt_off; omega
        rw [v6_if_f hlt_up] at hto_eval
        exact hcall_report hncar hto_eval
    · have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
        rintro ⟨off, hcu, _, _, _⟩
        rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
        exact h58 (UScalar.eq_of_val_eq hcu.1)
      rw [v6_if_f h58] at hto_eval
      exact hcall_report hncar hto_eval

end IpLayerV6
