import StackProofs.Top.Glue.PollEntryIpConfiguredV4Error
import IpLayer.Top.LaterClock
import StackProofs.Effect.CutToFit

/-! Exact configured IPv4 reassembly timeout (`Ip.end_slot` on expired IPv4
slots) under `IpConfiguredSendInv` with nonempty live static routes `r4`/`r6`
and arbitrary legacy post-reconfig IPv4 reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredEndSlot4

variable {R MB : Usize}

private theorem step_bind4 {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- Postcondition of `Ip.end_slot` on an expired IPv4 slot under `IpConfiguredSendInv`
(handles both legacy post-reconfig IPv4 reassemblies and live static-routed `r4` replies). -/
structure ConfiguredEndSlot4Post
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
    (owe : List StackBoundary.Frame) : Prop where
  run : Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 }
  inv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { q with owed := q.owed ++ owe,
                 reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  now_eq : h1.now = eff
  limit_last : h1.limit.last = s.host.limit.last
  want_wake : h1.want_wake = s.host.want_wake
  ident4_wake : h1.ident4_wake = s.host.ident4_wake
  last6_eq : h1.last6 = s.host.last6
  last6_until_eq : h1.last6_until = s.host.last6_until
  icmp_count : h1.icmp.count = s.host.icmp.count
  icmp_len : h1.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 1280
  slots_free : ∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }

/-- Exact `Ip.end_slot` on an expired IPv4 slot under `IpConfiguredSendInv` with
arbitrary live static routes `r4`/`r6` and arbitrary legacy IPv4 reassemblies. -/
theorem ipConfiguredSendInv_end_slot4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    {rcfg : HostConfig}
    (hreasm : ReasmInv (ipMem R MB) rcfg s.reasm q.reasm)
    (hmatch : SlotMatches rcfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent) :
    ∃ h1 r1 owe, ConfiguredEndSlot4Post c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe := by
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
  have hmk_inv : ∀ (h1 : _) (q_mid : Whole.State),
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h1 } q_mid → q_mid.reasm = q.reasm →
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 } { q_mid with reasm := qr' } := by
    intro h1 q_mid hm hqm
    exact {
      hm with
      pmax := ⟨hm.pmax.payload4, hm.pmax.payload6, hm.pmax.mtu6_eq, hm.pmax.mtu6_floor, hm.pmax.mtu6_le⟩
      cache := { last4Cache := hm.cache.last4Cache, last6Cache := hm.cache.last6Cache }
      reasm := ⟨rcfg, hrinv1⟩
      slotsFrozen := by show q_mid.slots = r1.count.val; rw [hfree_post.count_eq]; exact hm.slotsFrozen
      dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20 ∧ (1280 ≤ c.mtu.val → 1460 ≤ r1.data_max.val); rw [hfree_post.data_max_eq]; exact hm.dataRoom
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
    unfold Ip.end_slot
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
    refine step_bind4 hslot_ok ?_; refine step_bind4 hb1_ok ?_
    by_cases hcond : (b1 && (sl.head > 0#usize)) = true
    · have hv4' : sl.key.version = .V4 := hv4
      simp only [hcond, ↓reduceIte, hv4']
      congr 1; funext h1; rw [hfree_ok, bind_ok]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfree_ok, bind_ok]
  have hq_nil : { q with owed := q.owed ++ [], reasm := qr' } = { q with reasm := qr' } := by
    cases q; simp
  by_cases hsend : (b1 && (sl.head > 0#usize)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsend
    obtain ⟨hb1_t, hhd_pos⟩ := hsend
    have hgath : sl.phase = .Gathering := by cases hp : sl.phase <;> simp [b1, hp] at hb1_t ⊢
    have hhd_pos_n : 0 < sl.head.val := by scalar_tac
    have hcanon := hmatch.keyCanon; unfold KeyCanonical at hcanon; rw [hv4] at hcanon
    have hG := hmatch.gathering hgath
    obtain ⟨z, hz⟩ : ∃ z, r_ent.zero = some z := by
      cases hz0 : r_ent.zero with
      | none =>
        have h0 : sl.head.val = 0 := hG.head_zero_iff.mpr hz0
        omega
      | some z => exact ⟨z, rfl⟩
    obtain ⟨_, _, _, hv4_m⟩ := hG.zero_kept z hz
    rw [hv4] at hv4_m
    obtain ⟨hsh_w, h20, h60, hinv_len, hinv_take, hzq_eq, htrust, _, _, hhl_inv, _, _, _, _, _, _⟩ := hv4_m
    cases hcast : sl.cast with
    | Multicast | Broadcast =>
      have hto : v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff =
          ok { s.host with now := eff } := by unfold v4.timed_out; rw [hslot_ok, bind_ok, hcast]; simp
      refine ⟨{ s.host with now := eff }, r1, [], {
        run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hto, bind_ok]
        inv := by rw [hq_nil]; exact hmk_inv { s.host with now := eff } q hinv_eff rfl
        count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
        now_eq := rfl, limit_last := rfl, want_wake := rfl, ident4_wake := rfl
        last6_eq := rfl, last6_until_eq := rfl, icmp_count := rfl
        icmp_len := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega
        owe_size := fun _ h => (nomatch h), slots_free := hslices }⟩
    | Unicast =>
      have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
      have hnot_bad_hd : ((sl.head < v4.HEADER) || (sl.head > 60#usize)) = false := by
        rw [hhdr4]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
      have hnf_sl : ∀ ss0, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
          ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
        intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
        change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
      obtain ⟨hvl2, unit, hunit_post⟩ := reasm_unit_spec (ipMem R MB) s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
      have hunit := hunit_post.ok_eq; have hunit_app := hunit_post.val_append; have hunit_len := hunit_post.len_eq
      have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl; rw [hsl2] at hunit_app hunit_len
      have hnot_short : ¬ (Slice.len unit < sl.head) := by change ¬ (unit.length < sl.head.val); omega
      let qlenU : Usize := if sl.zero < 8#usize then sl.zero else 8#usize
      have hqlen_ok : (if sl.zero < 8#usize then ok sl.zero else ok 8#usize) = ok qlenU := by
        dsimp only [qlenU]; split_ifs <;> rfl
      have hqlen_val : qlenU.val = min sl.zero.val 8 := by dsimp only [qlenU]; split_ifs with h <;> scalar_tac
      have h96_max : (96 : Nat) ≤ Usize.max := by clear * -; scalar_tac
      have h20' : 20 ≤ sl.head.val := h20
      have h60' : sl.head.val ≤ 60 := h60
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
      have hquote_w_8 : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8) := by
        have hhl_b : (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = sl.head.val := by
          have hsh_w' : wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val) = z.header := hsh_w
          have h1 := congrArg List.length hsh_w'; rw [wire_length] at h1
          have h2 : z.header.length = sl.head.val := by
            rw [← hinv_take, List.length_take]; change min sl.head.val z.invoking.length = sl.head.val; omega
          omega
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
                rw [hbuf1_val]
                have hmid := List.setSlice!_getElem?_middle buf0.val s1.val 0 idx ⟨Nat.zero_le _, by omega, by omega⟩
                simpa using hmid
              have := hget2.trans hget1
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
              exact Option.some.inj this
            · rw [List.getElem_append_right (by omega)]
              have hget2 : buf2.val[idx]? = s4_q.val[idx - sl.head.val]? := by
                rw [hbuf2_val]; exact List.setSlice!_getElem?_middle buf1.val s4_q.val sl.head.val idx ⟨by omega, by omega, by omega⟩
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget2
              simpa [hlen1] using Option.some.inj hget2
        have hqw : wire quote.val = z.invoking.take (sl.head.val + min sl.zero.val 8) := by
          rw [hqv, wire_append, hs1_eq, hsh_w, hs4q_eq, hzq_eq, ← hinv_take, List.take_add]
        rw [hqw, hhl_inv]
        by_cases hle8 : sl.zero.val ≤ 8
        · rw [Nat.min_eq_left hle8, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        · rw [Nat.min_eq_right (by omega)]
      let srcU : U32 := UScalar.cast .U32 sl.key.source
      let dstU : U32 := UScalar.cast .U32 sl.key.destination
      obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
      obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
        (addressed4_spec (ipMem R MB) c e4 e6 g4 g6 hinv.cfgOk { s.host with now := eff } s4 hs4 hs4le hs4eq
          hinv.groups4Len hinv.groups4Take (fun a => IpLayerAnyIpOff.any_ip_ours4_off _ _ a (by rw [hinv.cfgEq]; exact hinv.anyIpOff)) (by rw [hinv.cfgEq]) srcU dstU .Unicast)
      obtain ⟨s24, hs24, _⟩ := ok_of_spec (show srcU >>> 24#i32 ⦃ r => r.val = srcU.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨s28, hs28, _⟩ := ok_of_spec (show srcU >>> 28#i32 ⦃ r => r.val = srcU.val / 2 ^ 28 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      let isOurs : Bool := match ac with | .Ours => true | _ => false
      have hmay_eval : v4.may_report4 srcU ac .Unicast = ok (isOurs && (s24 != 0#u32) && (s28 != 15#u32)) := by
        unfold v4.may_report4; cases ac <;> simp [isOurs, hs24, hs28, bind_ok]
      have hto_prefix : v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff =
          (if (isOurs && (s24 != 0#u32) && (s28 != 15#u32)) then
             if sl.key.protocol = v4.ICMP then do
               let s6 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
                 quote { start := sl.head }
               let b2 ← v4.is_icmp_error s6
               if b2 then ok { s.host with now := eff }
               else do
                 let from_ ← v4.source_for_error4 (ipMem R MB) { s.host with now := eff } dstU srcU
                 let cut ← v4.cut_to_fit s.host.config.mtu quote
                 v4.send (ipMem R MB) { s.host with now := eff } (from_, srcU) (.V4TimeExceeded 1#u8) cut
             else do
               let from_ ← v4.source_for_error4 (ipMem R MB) { s.host with now := eff } dstU srcU
               let cut ← v4.cut_to_fit s.host.config.mtu quote
               v4.send (ipMem R MB) { s.host with now := eff } (from_, srcU) (.V4TimeExceeded 1#u8) cut
           else ok { s.host with now := eff }) := by
        unfold v4.timed_out
        refine step_bind4 hslot_ok ?_; rw [hcast]
        refine step_bind4 (a := (.Unicast, true)) rfl ?_
        simp only [↓reduceIte, hnot_bad_hd, Bool.false_eq_true]
        refine step_bind4 hunit ?_; simp only [hnot_short, ↓reduceIte]
        refine step_bind4 hqlen_ok ?_; refine step_bind4 htot_op ?_
        refine step_bind4 hs_a ?_; refine step_bind4 hs1 ?_; refine step_bind4 hs2 ?_
        refine step_bind4 hs3 ?_; refine step_bind4 hs4_q ?_; refine step_bind4 hs5 ?_
        refine step_bind4 hquote ?_
        simp only [lift, bind_ok]
        change (do let addr_cast ← v4.Host.addressed4 (ipMem R MB) { s.host with now := eff } srcU dstU .Unicast; _) = _
        refine step_bind4 hac ?_; exact step_bind4 hmay_eval rfl
      have mkSilent : v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff =
          ok { s.host with now := eff } →
          ∃ h1 r1 owe, ConfiguredEndSlot4Post c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe := fun hto =>
        ⟨{ s.host with now := eff }, r1, [], {
          run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hto, bind_ok]
          inv := by rw [hq_nil]; exact hmk_inv { s.host with now := eff } q hinv_eff rfl
          count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
          now_eq := rfl, limit_last := rfl, want_wake := rfl, ident4_wake := rfl
          last6_eq := rfl, last6_until_eq := rfl, icmp_count := rfl
          icmp_len := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega
          owe_size := fun _ h => (nomatch h), slots_free := hslices }⟩
      by_cases hmay : (isOurs && (s24 != 0#u32) && (s28 != 15#u32)) = false
      · exact mkSilent (by rw [hto_prefix, hmay]; rfl)
      · have hmay_t : (isOurs && (s24 != 0#u32) && (s28 != 15#u32)) = true := Bool.eq_true_of_not_eq_false hmay
        have hac_ours : ac = .Ours := by cases ac <;> simp [isOurs] at hmay_t ⊢
        have hloc_d : IsLocal4 e4 dstU := by
          rw [hac_ours] at hac_eq
          by_contra hnl
          simp only [hnl, ↓reduceIte] at hac_eq
          split_ifs at hac_eq
        have hq_ok : (wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧
            v4Ihl (wire quote.val) ≥ 5 ∧ (wire quote.val).length ≥ v4HeaderLen (wire quote.val) := by
          have hv4q : v4Version (wire quote.val) = 4 := by
            rw [hquote_w_8]; unfold v4Version byteAt; simp [show 0 < v4HeaderLen z.invoking + 8 by omega]; exact htrust.2.1
          have hihlq : v4Ihl (wire quote.val) = v4Ihl z.invoking := by
            rw [hquote_w_8]; unfold v4Ihl byteAt; simp [show 0 < v4HeaderLen z.invoking + 8 by omega]
          refine ⟨by rw [wire_length]; exact hquote_len.1, hv4q, by rw [hihlq]; exact htrust.2.2.1, ?_⟩
          unfold v4HeaderLen; rw [hihlq, wire_length]
          show quote.length ≥ v4Ihl z.invoking * 4
          rw [hquote_l, htot_val]
          have hhl_sl' := hhl_sl; unfold v4HeaderLen at hhl_sl'; omega
        obtain ⟨from_, hfrom, _⟩ := v4_source_for_error4_static_spec hinv_eff dstU srcU hloc_d
        obtain ⟨h1, owe, hsp⟩ := v4_send_time_exceeded_static_spec hinv_eff from_ srcU quote hq_ok (by omega)
        have hcut : v4.cut_to_fit s.host.config.mtu quote = ok quote := StackEffect.cut_to_fit_whole (by
          have := (hostOf_mtu4_ge_576 hinv.cfgOk).1
          show 28 + quote.length ≤ s.host.config.mtu.val
          rw [hinv.cfgEq]; omega)
        have htail_run : (do
            let f0 ← v4.source_for_error4 (ipMem R MB) { s.host with now := eff } dstU srcU
            let cut ← v4.cut_to_fit s.host.config.mtu quote
            v4.send (ipMem R MB) { s.host with now := eff } (f0, srcU) (.V4TimeExceeded 1#u8) cut) = ok h1 := by
          rw [hfrom, bind_ok, hcut, bind_ok, hsp.run]
        have mkSent : v4.timed_out (ipMem R MB) { s.host with now := eff } s.reasm atIdx eff = ok h1 →
            ∃ h1 r1 owe, ConfiguredEndSlot4Post c e4 e6 r4 r6 g4 g6 s q atIdx eff ss hvl h1 r1 owe := fun hto =>
          ⟨h1, r1, owe, {
            run := by rw [hend_body]; simp only [show (b1 && (sl.head > 0#usize)) = true by simp [hgath, b1, hhd_pos], ↓reduceIte, hto, bind_ok]
            inv := hmk_inv h1 { q with owed := q.owed ++ owe } hsp.inv rfl
            count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
            now_eq := hsp.now_eq, limit_last := congrArg icmp.Limit.last hsp.limit_eq
            want_wake := hsp.want_wake_eq, ident4_wake := hsp.ident4_wake_eq
            last6_eq := hsp.last6_eq, last6_until_eq := hsp.last6_until_eq
            icmp_count := hsp.icmp_count_eq, icmp_len := hsp.icmp_len_le
            owe_size := fun f hf => Nat.le_trans (hsp.owe_size f hf) (by omega)
            slots_free := hslices }⟩
        by_cases hicmp : sl.key.protocol = v4.ICMP
        · obtain ⟨s6, hs6, _, _⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := sl.head } quote
              (by show sl.head.val ≤ quote.length; rw [hquote_l, htot_val]; omega))
          let b2 : Bool := icmp4NoErrorAbout (wire s6.val)
          have hb2 : v4.is_icmp_error s6 = ok b2 := v4_is_icmp_error_spec s6
          cases hb2_eq : b2 with
          | true =>
            rw [hb2_eq] at hb2
            exact mkSilent (by rw [hto_prefix, hmay_t]; simp only [core.slice.index.Slice.index, ↓reduceIte, hicmp, hs6, hb2, bind_ok])
          | false =>
            rw [hb2_eq] at hb2
            exact mkSent (by rw [hto_prefix, hmay_t]; simp only [core.slice.index.Slice.index, ↓reduceIte, hicmp, hs6, hb2, Bool.false_eq_true, bind_ok, htail_run])
        · exact mkSent (by rw [hto_prefix, hmay_t]; simp only [↓reduceIte, hicmp, htail_run])
  · refine ⟨{ s.host with now := eff }, r1, [], {
      run := by rw [hend_body, ite_eq_right hsend]
      inv := by rw [hq_nil]; exact hmk_inv { s.host with now := eff } q hinv_eff rfl
      count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
      now_eq := rfl, limit_last := rfl, want_wake := rfl, ident4_wake := rfl
      last6_eq := rfl, last6_until_eq := rfl, icmp_count := rfl
      icmp_len := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega
      owe_size := fun _ h => (nomatch h), slots_free := hslices }⟩

end ConfiguredEndSlot4

#print axioms ipConfiguredSendInv_end_slot4

end StackGlue.Poll
