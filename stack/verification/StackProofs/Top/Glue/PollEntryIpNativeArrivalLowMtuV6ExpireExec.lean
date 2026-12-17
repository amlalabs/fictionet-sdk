import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Settle

/-! Low-MTU execution-only `Ip.expire_loop` (`end_slot4_native_exec` and
`ip_expire_loop_native_exec`) on `IpNativeEvolvedInv` without any static-route
cleanliness premise. -/


open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuV6Owes

variable {R MB : Usize}

/-! ## Section 2: Low-MTU execution-only `Ip.expire_loop` and `LeftOwed → OwesPrepare ∨ HeldBack` -/

private def ipTupleLow (s : StackDriven.IpState R MB) :=
  (s.host, s.reasm.memory, s.reasm.slots, s.reasm.count, s.reasm.data_max, s.reasm.holding, s.reasm.earliest,
    s.deferred_at, s.retry, s.failed_v6)

private theorem end_slot4_native_exec
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : Reassembly)
    (_hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    {rcfg : HostConfig}
    (hrcfg_to : ∀ k, timeout rcfg k = timeout (hostOf c e4 e6 g4 g6) k)
    (hreasm : ReasmInv (ipMem R MB) rcfg s.reasm q.reasm)
    (hmatch : SlotMatches rcfg s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ (h1 : StackHost R MB) (r1 : IpReasmLowV6 R MB) (owe : List StackBoundary.Frame),
      Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 } ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
        { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } ∧
      r1.count = s.reasm.count ∧ s.host.icmp.len.val ≤ h1.icmp.len.val ∧ h1.now = eff := by
  let mem := ipMem R MB
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  let c576 : Config := { c with mtu := 1280#usize }
  have hok576 : ConfigOk c576 e4 e6 g4 g6 := hinv.cfgOk.toConfigOkWithMtu1280
  have hinv_eff := hinv.with_now heff_ge heff_lt
  obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl_slot : ss.val[atIdx.val]'hvl_slot = sl := rfl; rw [hsl_slot] at hslot_ok
  obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
  have hss0 := hsl0.slots_ref; rw [hss, Result.ok.injEq] at hss0; subst ss0
  have hbs0 := hsl0.memory_ref; rw [hbs, Result.ok.injEq] at hbs0; subst bs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq; have hh := (hsl0.held_iff atIdx.val hat).mpr heq.symm
    change sl.phase.isActive = true at hsl_act; rw [hh] at hsl_act; cases hsl_act
  obtain ⟨hvl_f, r1, hfree_post⟩ := reasm_free_spec mem rcfg s.reasm q.reasm atIdx hreasm hat hhold_ne ss hss
  have hfree_ok := hfree_post.ok_eq; have hrinv1 := hfree_post.inv
  have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
      q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) = qr' := by
    have : ss.val[atIdx.val]'hvl_f = sl := rfl; rw [this, hsl_act]; rfl
  rw [hqr'_eq] at hrinv1
  have hmk : ∀ (h1 : StackHost R MB) (owe : List StackBoundary.Frame),
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1 } { q with owed := q.owed ++ owe } →
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 } { q with owed := q.owed ++ owe, reasm := qr' } :=
    fun h1 owe hm => hm.with_reasm_eq r1 qr' (fun k _ _ => hrcfg_to k) hrinv1 hfree_post.count_eq hfree_post.data_max_eq
      hfree_post.holding_eq (fun k0 r0 hm0 => hm.sound k0 r0 (List.mem_filter.mp hm0).1)
      (fun s0 d0 p0 i0 r0 hm0 => hm.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1)
  let b1 : Bool := match sl.phase with | .Free => false | .Gathering => true | .Abandoned => false | .Held => false
  have hb1_ok : (match sl.phase with | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false) = ok b1 := by
    dsimp only [b1]; cases sl.phase <;> rfl
  have hend_body : Ip.end_slot mem s atIdx eff =
      (if (b1 && (sl.head > 0#usize)) = true then do
         let h1 ← v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff
         ok { s with host := h1, reasm := r1 }
       else ok { s with host := { s.host with now := eff }, reasm := r1 }) := by
    unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt]
    refine v6_low_bind hslot_ok (v6_low_bind hb1_ok ?_)
    by_cases hcond : (b1 && (sl.head > 0#usize)) = true
    · have hv4_sl : sl.key.version = .V4 := hv4
      simp only [hcond, ↓reduceIte, hv4_sl]
      cases hto : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff <;> simp [hfree_ok]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hfree_ok, bind_ok]
  have hnil_ok : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff }, reasm := r1 }
      { q with owed := q.owed ++ [], reasm := qr' } := by
    simpa [List.append_nil] using hmk { s.host with now := eff } [] (by simpa [List.append_nil] using hinv_eff)
  by_cases hsend : (b1 && (sl.head > 0#usize)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsend
    obtain ⟨hb1_t, hhd_pos⟩ := hsend
    have hgath : sl.phase = .Gathering := by cases hp : sl.phase <;> simp_all [b1]
    have hhd_pos_n : 0 < sl.head.val := by scalar_tac
    have hG := hmatch.gathering hgath
    obtain ⟨z, hz⟩ : ∃ z, r_ent.zero = some z := by
      cases hz0 : r_ent.zero with
      | none => have h0 : sl.head.val = 0 := hG.head_zero_iff.mpr hz0; omega
      | some z => exact ⟨z, rfl⟩
    obtain ⟨_, _, _, hv4_m⟩ := hG.zero_kept z hz
    rw [hv4] at hv4_m
    obtain ⟨hsh_w, h20, h60, hinv_len, hinv_take, hzq_eq, htrust, _, _, hhl_inv, _, hsrc_inv, hdst_inv, _, _, _⟩ := hv4_m
    have hcanon := hmatch.keyCanon; unfold KeyCanonical at hcanon; rw [hv4] at hcanon
    have hcond_t : (b1 && (sl.head > 0#usize)) = true := by simp [hgath, b1, hhd_pos]
    cases hcast : sl.cast with
    | Multicast | Broadcast =>
      have hto : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok { s.host with now := eff } := by
        unfold v4.timed_out; rw [hslot_ok, bind_ok, hcast]; simp
      exact ⟨{ s.host with now := eff }, r1, [], by rw [hend_body]; simp only [hcond_t, ↓reduceIte, hto, bind_ok],
        hnil_ok, hfree_post.count_eq, le_refl _, rfl⟩
    | Unicast =>
      have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
      have hnot_bad_hd : ((sl.head < v4.HEADER) || (sl.head > 60#usize)) = false := by
        rw [hhdr4]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
      have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
          ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
        intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
        change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
      obtain ⟨hvl2, unit, hunit_post⟩ := reasm_unit_spec mem s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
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
      have hquote_w : wire quote.val = z.invoking.take (sl.head.val + min sl.zero.val 8) := by
        have hhl_b : (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = sl.head.val := by
          have h1 := congrArg List.length hsh_w; rw [wire_length] at h1
          have h2 : z.header.length = sl.head.val := by
            rw [← hinv_take, List.length_take]; change min sl.head.val z.invoking.length = sl.head.val; omega
          exact h1.trans h2
        have hs1_eq : s1.val = slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val := by
          rw [hs1v, hunit_app, List.slice]; simp [List.take_append_of_le_length (le_of_eq hhl_b.symm), hhl_b]
        have hs4q_eq : s4_q.val = sl.zero_quote.val.take (min sl.zero.val 8) := by rw [hs4_qv, List.slice, hqlen_val]; simp
        have hbuf1_val : buf1.val = buf0.val.setSlice! 0 s1.val := by show (back_a s2).val = _; rw [hwin_a.back_eq s2, hs2eq]
        have hbuf2_val : buf2.val = buf1.val.setSlice! sl.head.val s4_q.val := by show (back_b s5).val = _; rw [hwin_b.back_eq s5, hs5eq]
        have hqv : quote.val = s1.val ++ s4_q.val := by
          have hs1l' : s1.val.length = sl.head.val := hs1l
          have hs4_ql' : s4_q.val.length = qlenU.val := hs4_ql
          have hquote_l' : quote.val.length = totU.val := hquote_l
          have hb0l : buf0.val.length = 68 := by simp [buf0]
          have hb1l : buf1.val.length = 68 := by rw [hbuf1_val, List.length_setSlice!, hb0l]
          have hb2l : buf2.val.length = 68 := by rw [hbuf2_val, List.length_setSlice!, hb1l]
          apply List.ext_getElem
          · rw [List.length_append, hs1l', hs4_ql', hquote_l', htot_val]
          · intro idx hi1 hi2
            have hidx_tot : idx < totU.val := by omega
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
              simpa [hs1l'] using Option.some.inj hget2
        rw [hqv, wire_append, hs1_eq, hsh_w, hs4q_eq, hzq_eq, ← hinv_take, List.take_add]
      let srcU : U32 := UScalar.cast .U32 sl.key.source
      let dstU : U32 := UScalar.cast .U32 sl.key.destination
      have hsrc_val : srcU.val = sl.key.source.val := by
        change (UScalar.cast .U32 sl.key.source).val = _; rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hcanon.1
      have hdst_val : dstU.val = sl.key.destination.val := by
        change (UScalar.cast .U32 sl.key.destination).val = _; rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hcanon.2.1
      have hsrc_v4 : srcU.val = v4Src z.invoking := by
        have h1 : source4 z.invoking = natBytes 4 srcU.val := by rw [hsrc_inv, hsrc_val, Nat.mod_eq_of_lt hcanon.1]
        have := congrArg (fun b => beNat b 0 4) h1
        rw [beNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt (u32_lt srcU)] at this
        unfold source4 at this; rw [beNat_slice4] at this; exact this.symm
      have hdst_v4 : dstU.val = v4Dst z.invoking := by
        have h1 : destination4 z.invoking = natBytes 4 dstU.val := by rw [hdst_inv, hdst_val, Nat.mod_eq_of_lt hcanon.2.1]
        have := congrArg (fun b => beNat b 0 4) h1
        rw [beNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt (u32_lt dstU)] at this
        unfold destination4 at this; rw [beNat_slice4] at this; exact this.symm
      obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
      obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
        (addressed4_none_taken mem rfl hok576 { s.host with now := eff } rfl hinv.cfgEq hinv.routes4Take plain4 hinv.addr4 hinv.addr6
        hinv.groups4Len hinv.groups4Take srcU dstU .Unicast)
      have haddr_iff := addressed4_iff_spec c576 e4 e6 g4 g6 hok576 z.invoking htrust.1 srcU dstU hsrc_v4 hdst_v4 .Unicast
      rw [← hac_eq] at haddr_iff
      obtain ⟨s24, hs24, _⟩ := ok_of_spec (show srcU >>> 24#i32 ⦃ r => r.val = srcU.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      let isOurs : Bool := match ac with | .Ours => true | _ => false
      have hmay_eval : v4.may_report4 srcU ac .Unicast = ok (isOurs && (s24 != 0#u32)) := by
        unfold v4.may_report4; cases ac <;> simp [isOurs, hs24, bind_ok]
      have hto_prefix : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff =
          (if (isOurs && (s24 != 0#u32)) then
             if sl.key.protocol = v4.ICMP then do
               let s6 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
                 quote { start := sl.head }
               let b2 ← v4.is_icmp_error s6
               if b2 then ok { s.host with now := eff }
               else do
                 let from_ ← v4.source_for_error4 mem { s.host with now := eff } dstU srcU
                 v4.send mem { s.host with now := eff } (from_, srcU) (.V4TimeExceeded 1#u8) quote
             else do
               let from_ ← v4.source_for_error4 mem { s.host with now := eff } dstU srcU
               v4.send mem { s.host with now := eff } (from_, srcU) (.V4TimeExceeded 1#u8) quote
           else ok { s.host with now := eff }) := by
        unfold v4.timed_out
        refine v6_low_bind hslot_ok ?_; rw [hcast]
        refine v6_low_bind (a := (.Unicast, true)) rfl ?_
        simp only [↓reduceIte, hnot_bad_hd, Bool.false_eq_true]
        refine v6_low_bind hunit ?_; simp only [hnot_short, ↓reduceIte]
        refine v6_low_bind hqlen_ok (v6_low_bind htot_op (v6_low_bind hs_a (v6_low_bind hs1 (v6_low_bind hs2
          (v6_low_bind hs3 (v6_low_bind hs4_q (v6_low_bind hs5 (v6_low_bind hquote ?_))))))))
        simp only [lift, bind_ok]
        change (do let addr_cast ← v4.Host.addressed4 mem { s.host with now := eff } srcU dstU .Unicast; _) = _
        exact v6_low_bind hac (v6_low_bind hmay_eval rfl)
      by_cases hmay : (isOurs && (s24 != 0#u32)) = false
      · have hto : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok { s.host with now := eff } := by
          rw [hto_prefix, hmay]; rfl
        exact ⟨{ s.host with now := eff }, r1, [], by rw [hend_body]; simp only [hcond_t, ↓reduceIte, hto, bind_ok],
          hnil_ok, hfree_post.count_eq, le_refl _, rfl⟩
      · have hmay_t : (isOurs && (s24 != 0#u32)) = true := Bool.eq_true_of_not_eq_false hmay
        have hac_ours : ac = .Ours := by cases ac <;> simp [isOurs] at hmay_t ⊢
        have hloc_d : IsLocal4 e4 dstU := (haddr_iff.2.1.mp hac_ours).2.1
        have hq_ok : (wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧
            v4Ihl (wire quote.val) ≥ 5 ∧ (wire quote.val).length ≥ v4HeaderLen (wire quote.val) := by
          have hb0 : byteAt (wire quote.val) 0 = byteAt z.invoking 0 := by
            rw [hquote_w]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
          refine ⟨by rw [wire_length]; exact hquote_len.1, by unfold v4Version; rw [hb0]; exact htrust.2.1,
            by unfold v4Ihl; rw [hb0]; exact htrust.2.2.1, ?_⟩
          have hhl_eq : v4HeaderLen (wire quote.val) = v4HeaderLen z.invoking := by
            unfold v4HeaderLen v4Ihl; rw [hb0]
          have hq_vl : quote.val.length = quote.length := rfl
          have hhl_sl : v4HeaderLen z.invoking = sl.head.val := hhl_inv
          rw [hhl_eq, wire_length, hq_vl]; omega
        obtain ⟨from_, hsrc_err, hloc_f, _⟩ := native_v4_source_for_error4_spec hinv_eff dstU srcU hloc_d
        obtain ⟨h1, owe, hsend_post⟩ := native_v4_send_time_exceeded_spec hinv_eff from_ srcU quote hq_ok (by omega)
          (own_source4_of_held hinv_eff.addr4 hloc_f)
        have hicmp_le : s.host.icmp.len.val ≤ h1.icmp.len.val := by
          have h1l := hsend_post.inv.owed.frames_len; have h0l := hinv.owed.frames_len
          simp only [List.length_append] at h1l; omega
        by_cases hic : sl.key.protocol = v4.ICMP
        · obtain ⟨s6, hs6, _, _⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := sl.head } quote (by show sl.head.val ≤ quote.length; omega))
          obtain ⟨b2, hb2⟩ : ∃ b2, v4.is_icmp_error s6 = ok b2 := by
            unfold v4.is_icmp_error
            obtain ⟨be, hbe_ok, hbe_iff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec s6)
            cases hbe : be with
            | true => exact ⟨false, v6_low_bind (hbe ▸ hbe_ok) rfl⟩
            | false =>
              have hpos : 0 < s6.length := by
                have hne : s6.length ≠ 0 := by intro h0; rw [hbe] at hbe_iff; exact absurd (hbe_iff.mpr h0) (by decide)
                omega
              obtain ⟨x, hx, _⟩ := ok_of_spec (Slice.index_usize_spec s6 0#usize hpos)
              cases x with | mk bv =>
                by_cases h3 : bv = 3#8
                · subst h3; exact ⟨true, v6_low_bind (hbe ▸ hbe_ok) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_low_bind hx rfl)⟩
                by_cases h4 : bv = 4#8
                · subst h4; exact ⟨true, v6_low_bind (hbe ▸ hbe_ok) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_low_bind hx rfl)⟩
                by_cases h5 : bv = 5#8
                · subst h5; exact ⟨true, v6_low_bind (hbe ▸ hbe_ok) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_low_bind hx rfl)⟩
                by_cases h11 : bv = 11#8
                · subst h11; exact ⟨true, v6_low_bind (hbe ▸ hbe_ok) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_low_bind hx rfl)⟩
                by_cases h12 : bv = 12#8
                · subst h12; exact ⟨true, v6_low_bind (hbe ▸ hbe_ok) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_low_bind hx rfl)⟩
                exact ⟨false, v6_low_bind (hbe ▸ hbe_ok) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_low_bind hx (by simp [h3, h4, h5, h11, h12]))⟩
          cases b2 with
          | true =>
            have hto : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok { s.host with now := eff } := by
              rw [hto_prefix, hmay_t]; simp only [hic, ↓reduceIte]
              exact v6_low_bind hs6 (v6_low_bind hb2 rfl)
            exact ⟨{ s.host with now := eff }, r1, [], by rw [hend_body]; simp only [hcond_t, ↓reduceIte, hto, bind_ok],
              hnil_ok, hfree_post.count_eq, le_refl _, rfl⟩
          | false =>
            have hto : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok h1 := by
              rw [hto_prefix, hmay_t]; simp only [hic, ↓reduceIte]
              exact v6_low_bind hs6 (v6_low_bind hb2 (v6_low_bind hsrc_err hsend_post.run))
            exact ⟨h1, r1, owe, by rw [hend_body]; simp only [hcond_t, ↓reduceIte, hto, bind_ok],
              hmk h1 owe hsend_post.inv, hfree_post.count_eq, hicmp_le, hsend_post.now_eq⟩
        · have hto : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok h1 := by
            rw [hto_prefix, hmay_t]; simp only [hic, ↓reduceIte]
            exact v6_low_bind hsrc_err hsend_post.run
          exact ⟨h1, r1, owe, by rw [hend_body]; simp only [hcond_t, ↓reduceIte, hto, bind_ok],
            hmk h1 owe hsend_post.inv, hfree_post.count_eq, hicmp_le, hsend_post.now_eq⟩
  · exact ⟨{ s.host with now := eff }, r1, [], by rw [hend_body]; simp only [hsend, Bool.false_eq_true, ↓reduceIte],
      hnil_ok, hfree_post.count_eq, le_refl _, rfl⟩

theorem ip_expire_loop_native_exec
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (hlt : c.mtu.val < 1280) (eff : U64)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∀ (fuel : Nat) (s : StackDriven.IpState R MB) (q : Whole.State) (atIdx : Usize),
      s.reasm.count.val - atIdx.val ≤ fuel → atIdx.val ≤ s.reasm.count.val →
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q →
      s.host.now.val ≤ eff.val → eff.val < U64.max →
      ∃ s1 q1,
        Ip.expire_loop (ipMem R MB) s eff atIdx = ok (ipTupleLow s1) ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q1 ∧
        s.host.icmp.len.val ≤ s1.host.icmp.len.val ∧
        s1.deferred_at = s.deferred_at ∧ s1.retry = s.retry ∧
        s1.host.now.val ≤ eff.val
  | 0, s, q, atIdx, hfuel, hat_le, hinv, heff_ge, _ => by
    have hcond_f : ¬ (atIdx < s.reasm.count) := by scalar_tac
    exact ⟨s, q, by rw [Ip.expire_loop]; simp only [hcond_f, ↓reduceIte]; rfl, hinv, le_refl _, rfl, rfl, heff_ge⟩
  | fuel + 1, s, q, atIdx, hfuel, hat_le, hinv, heff_ge, heff_lt => by
    let mem := ipMem R MB
    by_cases hcond : atIdx < s.reasm.count
    · have hat_lt : atIdx.val < s.reasm.count.val := by scalar_tac
      obtain ⟨rCfg, hto, hreasm⟩ := hinv.reasm
      obtain ⟨ss, bs, b, hexp_at⟩ := reasm_expired_at mem rCfg s.reasm q.reasm atIdx eff hreasm hat_lt
      have hvl := hexp_at.idx_lt; have hexp_post := hexp_at.post
      obtain ⟨nxt, hnxt_op, hnxt_val⟩ := ok_of_spec (UScalar.add_spec (x := atIdx) (y := 1#usize) (by
        have : atIdx.val < s.reasm.count.val := hat_lt; scalar_tac))
      have hnxt_v : nxt.val = atIdx.val + 1 := hnxt_val
      cases b with
      | false =>
        obtain ⟨s1, q1, hloop1, hinv1, hicmp1, hdef1, hret1, hnow1⟩ :=
          ip_expire_loop_native_exec (plain4 := plain4) hlt eff fuel s q nxt (by omega) (by omega) hinv heff_ge heff_lt
        refine ⟨s1, q1, ?_, hinv1, hicmp1, hdef1, hret1, hnow1⟩
        rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte]
        exact v6_low_bind hexp_post.ok_eq (by simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; exact v6_low_bind hnxt_op hloop1)
      | true =>
        obtain ⟨hsl_act, _⟩ := hexp_post.expired_iff.mp rfl
        obtain ⟨r_ent, hentry⟩ := hexp_post.on_expired rfl
        have hstep_slot : ∃ s_m q_m,
            Ip.end_slot mem s atIdx eff = ok s_m ∧
            IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s_m q_m ∧
            s_m.reasm.count = s.reasm.count ∧ s.host.icmp.len.val ≤ s_m.host.icmp.len.val ∧
            s_m.deferred_at = s.deferred_at ∧ s_m.retry = s.retry ∧ s_m.host.now.val ≤ eff.val := by
          cases hver : (ss.val[atIdx.val]'hvl).key.version with
          | V4 =>
            obtain ⟨h1, r1, owe, hrun, hinv1, hcnt1, hicmp1, hnow1⟩ :=
              end_slot4_native_exec (plain4 := plain4) hinv atIdx eff heff_ge heff_lt hat_lt ss bs hexp_post.slots_ref
                hexp_post.memory_ref hvl hsl_act hver r_ent hentry.mem hto hreasm hentry.slot_matches
            exact ⟨{ s with host := h1, reasm := r1 }, _, hrun, hinv1, hcnt1, hicmp1, rfl, rfl, by rw [hnow1]⟩
          | V6 =>
            obtain ⟨_, hv6z⟩ := hinv.e6_nil_and_v6_len_zero_of_lt_1280 hlt
            obtain ⟨s6, hs6, _, _⟩ := hinv.addr6
            obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat_lt ss hexp_post.slots_ref
            have hsl_s : ss.val[atIdx.val]'hvl_s = ss.val[atIdx.val]'hvl := rfl; rw [hsl_s] at hslot_ok
            obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
            have hss0 := hsl0.slots_ref; rw [hexp_post.slots_ref, Result.ok.injEq] at hss0; subst ss0
            have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
              intro heq; have hh := (hsl0.held_iff atIdx.val hat_lt).mpr heq.symm
              rw [hh] at hsl_act; cases hsl_act
            obtain ⟨hvl_f, r1, hfree_post⟩ := reasm_free_spec mem rCfg s.reasm q.reasm atIdx hreasm hat_lt hhold_ne ss hexp_post.slots_ref
            have hinv_eff := hinv.with_now heff_ge heff_lt
            have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
                q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) =
                q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) := by
              have : ss.val[atIdx.val]'hvl_f = ss.val[atIdx.val]'hvl := rfl; rw [this, hsl_act]; rfl
            have hrinv1 := hfree_post.inv; rw [hqr'_eq] at hrinv1
            have hinv1 := hinv_eff.with_reasm_eq r1 _ (fun k _ _ => hto k) hrinv1 hfree_post.count_eq hfree_post.data_max_eq
              hfree_post.holding_eq (fun k0 r0 hm0 => hinv.sound k0 r0 (List.mem_filter.mp hm0).1)
              (fun s0 d0 p0 i0 r0 hm0 => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1)
            have hrun : Ip.end_slot mem s atIdx eff = ok { s with host := { s.host with now := eff }, reasm := r1 } := by
              unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt]
              refine v6_low_bind hslot_ok ?_
              cases hp : (ss.val[atIdx.val]'hvl).phase with
              | Free | Abandoned | Held => simp [bind_ok, hfree_post.ok_eq]
              | Gathering =>
                simp only [bind_ok, Bool.true_and]
                by_cases hhd : (ss.val[atIdx.val]'hvl).head > 0#usize
                · simp only [hhd, decide_true, ↓reduceIte, hver]
                  have hto6 := v6_timed_out_eq_host_of_v6_len_zero mem { s.host with now := eff } s6 s.reasm atIdx eff
                    hs6 hv6z hreasm.wf hat_lt ss bs hexp_post.slots_ref hexp_post.memory_ref hvl hp
                  rw [hto6, bind_ok, hfree_post.ok_eq, bind_ok]
                · simp only [hhd, decide_false, Bool.false_eq_true, ↓reduceIte, hfree_post.ok_eq, bind_ok]
            exact ⟨{ s with host := { s.host with now := eff }, reasm := r1 }, _, hrun, hinv1,
              hfree_post.count_eq, le_refl _, rfl, rfl, le_refl _⟩
        obtain ⟨s_m, q_m, hend_ok, hinv_m, hcnt_m, hicmp_m, hdef_m, hret_m, hnow_m⟩ := hstep_slot
        obtain ⟨s1, q1, hloop1, hinv1, hicmp1, hdef1, hret1, hnow1⟩ :=
          ip_expire_loop_native_exec (plain4 := plain4) hlt eff fuel s_m q_m nxt (by rw [hcnt_m]; omega) (by rw [hcnt_m]; omega)
            hinv_m hnow_m heff_lt
        refine ⟨s1, q1, ?_, hinv1, le_trans hicmp_m hicmp1, hdef1.trans hdef_m, hret1.trans hret_m, hnow1⟩
        rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte]
        exact v6_low_bind hexp_post.ok_eq (by simp only [↓reduceIte]; exact v6_low_bind hend_ok (v6_low_bind hnxt_op hloop1))
    · exact ⟨s, q, by rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte]; rfl, hinv, le_refl _, rfl, rfl, heff_ge⟩


end NativeArrivalLowMtuV6Owes

end StackGlue.Poll
