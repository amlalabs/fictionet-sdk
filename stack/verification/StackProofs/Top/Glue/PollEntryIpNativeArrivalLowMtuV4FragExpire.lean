import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHop

/-! Native IPv4 reassembly timeout (`v4_timed_out_native`) across the full
`68..65535` device MTU range directly on `IpNativeEvolvedInv`, emitting the
exact `Expire4ReplyOk` / `Expire4NativeSilence` / silent-drop disjunction of
`IpNativeEvolvedStep.configuredExpire4` under `NoStaleRoute4` and
`Routes4NoBcastTie`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeLowMtuV4FragExpire

variable {R MB : Usize}

private theorem exp4_low_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- Outcome of `v4.timed_out` on `IpNativeEvolvedInv` across all `68..65535` MTUs,
matching the exact reply clause of `IpNativeEvolvedStep.configuredExpire4`. -/
structure V4TimedOutNativePost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (atIdx : Usize) (now : U64) (r : Reassembly)
    (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.timed_out (ipMem R MB) s.host s.reasm atIdx now = ok h'
  now_eq : h'.now = s.host.now
  limit_last : h'.limit.last = s.host.limit.last
  config_eq : h'.config = s.host.config
  redir_eq : redirOf h' = redirOf s.host
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  reply :
    (owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ q.ring ≤ q.owed.length ∨
      ∃ z, r.zero = some z ∧ ((hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = false ∨
        ((hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true) ∨
        Expire4NativeSilence c₀ z ∨
        ¬ ∃ fs, Expire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z fs))) ∨
    (∃ z, r.zero = some z ∧ r.abandoned = false ∧ q.owed.length < q.ring ∧
      (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = true ∧
      Expire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z owe)

private theorem no_expire4ReplyOk_of_suppressed_native
    {c₀ : Config} {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {paths : HostPaths} {now : Nat} {z : Zero}
    (hsupp : Icmp4ErrorSuppressed false (fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 cfg (destination4 z.header)⟩) :
    ¬ ∃ fs, Expire4ReplyOk c₀ cfg r4 r6 paths now z fs := by
  rintro ⟨fs, _, out, x, herr, _, _⟩
  exact herr.fields.not_suppressed hsupp

/-- Native `v4.timed_out` across all `68..65535` device MTUs directly on
`IpNativeEvolvedInv` under `NoStaleRoute4` and `Routes4NoBcastTie`. -/
theorem v4_timed_out_native
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (htie : Routes4NoBcastTie e4 r4)
    {rCfg : HostConfig}
    (hReasm : ReasmInv (ipMem R MB) rCfg s.reasm q.reasm)
    (atIdx : Usize) (now : U64) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (k : Key) (r : Reassembly)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h' owe, V4TimedOutNativePost c₀ c e4 e6 r4 r6 g4 g6 s q atIdx now r h' owe := by
  let mem := ipMem R MB
  let sl := ss.val[atIdx.val]'hvl
  let c1280 : Config := { c with mtu := 1280#usize }
  have hok1280 : ConfigOk c1280 e4 e6 g4 g6 := hinv.cfgOk.toConfigOkWithMtu1280
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl', hslot⟩ := reasm_slot_spec mem s.reasm atIdx hReasm.wf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl' = sl := rfl
  rw [hsl_eq] at hslot
  have hr_nab : r.abandoned = false := by
    rcases hmatch.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath] at hab; cases hab
  have hG := hmatch.gathering hgath
  obtain ⟨z, hz⟩ : ∃ z, r.zero = some z := by
    cases hz0 : r.zero with
    | none => exact absurd (hG.head_zero_iff.mpr hz0) (by omega)
    | some z => exact ⟨z, rfl⟩
  obtain ⟨_, _, hlg_eq, hv4_m⟩ := hG.zero_kept z hz
  rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, hinv_len, hinv_take, hzq_eq, htrust, hfo0, hmf1, hhl_inv, _,
    hsrc_inv, hdst_inv, _, hpr_inv, _⟩ := hv4_m
  have h20' : 20 ≤ sl.head.val := h20
  have h60' : sl.head.val ≤ 60 := h60
  change z.invoking.length = sl.head.val + sl.zero.val at hinv_len
  change v4HeaderLen z.invoking = sl.head.val at hhl_inv
  have hcanon := hmatch.keyCanon; unfold KeyCanonical at hcanon; rw [hv4] at hcanon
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
  have hdst_hdr : destination4 z.header = destination4 z.invoking := by
    rw [← hinv_take]; unfold destination4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hinv_nil : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := s.host } { q with owed := q.owed ++ [] } := by
    simpa using hinv
  cases hcast : sl.cast with
  | Multicast | Broadcast =>
    have hlg_t : z.linkGroup = true := by rw [hlg_eq, hcast]; rfl
    have hsupp : Icmp4ErrorSuppressed false (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
        ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
      unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
      left; right; right; right; right; right; left; simp only [hlg_t, ↓reduceIte]; rfl
    exact ⟨s.host, [], {
      run := by unfold v4.timed_out; rw [hslot, bind_ok, hcast]; simp
      now_eq := rfl, limit_last := rfl, config_eq := rfl, redir_eq := rfl, inv := hinv_nil
      reply := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr (no_expire4ReplyOk_of_suppressed_native hsupp)))⟩))⟩ }⟩
  | Unicast =>
    have hlg_f : z.linkGroup = false := by rw [hlg_eq, hcast]; rfl
    have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hnot_bad_hd : ((sl.head < v4.HEADER) || (sl.head > 60#usize)) = false := by
      rw [hhdr4]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
    have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
        ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
      intro ss0 hss0 _; rw [hss, Result.ok.injEq] at hss0; subst hss0
      change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
    obtain ⟨hvl2, unit, hunit_post⟩ := reasm_unit_spec mem s.reasm atIdx hReasm.wf hat hnf_sl ss bs hss hbs
    have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl
    have hunit_len := hunit_post.len_eq; rw [hsl2] at hunit_len
    have hunit_app := hunit_post.val_append; rw [hsl2] at hunit_app
    have hnot_short : ¬ (Slice.len unit < sl.head) := by change ¬ (unit.length < sl.head.val); omega
    let qlenU : Usize := if sl.zero < 8#usize then sl.zero else 8#usize
    have hqlen_ok : (if sl.zero < 8#usize then ok sl.zero else ok 8#usize) = ok qlenU := by dsimp only [qlenU]; split_ifs <;> rfl
    have hqlen_val : qlenU.val = min sl.zero.val 8 := by dsimp only [qlenU]; split_ifs with h <;> scalar_tac
    have h96_max : (96 : Nat) ≤ Usize.max := by clear * -; scalar_tac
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
    obtain ⟨s4_q, hs4_q, hs4_qv, hs4_ql⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := qlenU } sl.zero_quote.to_slice
        (by show qlenU.val ≤ sl.zero_quote.to_slice.length; simp [Array.to_slice, Slice.length]; omega))
    dsimp only [Array.to_slice] at hs4_qv hs4_ql
    obtain ⟨s5, hs5, hs5eq⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 s4_q (by
        have hb := hwin_b.length_eq; dsimp only at hb; rw [hb, hs4_ql, htot_val]; omega))
    let buf2 := back_b s5
    obtain ⟨quote, hquote, hquote_v, hquote_l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := totU } buf2.to_slice
        (by show totU.val ≤ buf2.to_slice.length; simp [Array.to_slice, Slice.length]; omega))
    have hquote_prefix : wire quote.val = z.invoking.take totU.val := by
      have hbuf2_take : buf2.val.take totU.val = s1.val ++ s4_q.val := by
        have hb1 : buf1.val = buf0.val.setSlice! 0 s1.val := by show (back_a s2).val = _; rw [hwin_a.back_eq s2, hs2eq]
        have hb2 : buf2.val = buf1.val.setSlice! sl.head.val s4_q.val := by show (back_b s5).val = _; rw [hwin_b.back_eq s5, hs5eq]
        rw [hb2]
        have hl_b1 : buf1.val.length = 68 := by simp [hb1, buf0, List.length_setSlice!]
        have hl_s1 : s1.val.length = sl.head.val := by simpa [Slice.length] using hs1l
        have hl_s4 : s4_q.val.length = qlenU.val := by simpa [Slice.length] using hs4_ql
        have htake_b1 : buf1.val.take sl.head.val = s1.val := by
          rw [hb1]; unfold List.setSlice!
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl_s1,
            Nat.min_eq_left (show sl.head.val ≤ buf0.val.length by simp [buf0]; omega)]
          rw [List.take_append_of_le_length (by rw [List.length_take, hl_s1]; omega),
            List.take_take, Nat.min_self, List.take_of_length_le (by rw [hl_s1])]
        unfold List.setSlice!
        have hmin_s4 : min s4_q.val.length (buf1.val.length - sl.head.val) = qlenU.val := by omega
        rw [List.take_append_of_le_length (by simp [hl_b1, hl_s4, htot_val]; omega),
          List.take_append, List.take_take, Nat.min_eq_right (by rw [htot_val]; omega), htake_b1,
          show totU.val - s1.val.length = qlenU.val by omega,
          hmin_s4, List.take_take, Nat.min_self, List.take_of_length_le (by rw [hl_s4])]
      have hs1_w : wire s1.val = z.header := by
        have h1 : s1.val = unit.val.take sl.head.val := by simpa [List.slice] using hs1v
        have hsh_len : (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = sl.head.val := by
          have hl1 := congrArg List.length hsh_w; rw [wire_length] at hl1
          change (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = z.header.length at hl1
          have hl2 := congrArg List.length hinv_take; rw [List.length_take] at hl2
          change min sl.head.val z.invoking.length = z.header.length at hl2
          have hl3 : sl.head.val ≤ z.invoking.length := by rw [← hhl_inv]; exact htrust.2.2.2.1
          omega
        rw [h1, hunit_app, List.take_append_of_le_length (by rw [hsh_len]), List.take_of_length_le (by rw [hsh_len])]
        exact hsh_w
      have hs4_w : wire s4_q.val = (z.invoking.drop sl.head.val).take qlenU.val := by
        have h4 : s4_q.val = sl.zero_quote.val.take qlenU.val := by simpa [List.slice] using hs4_qv
        rw [h4, hqlen_val]; exact hzq_eq
      have hq_val : quote.val = buf2.val.take totU.val := by simpa [Array.val_to_slice, List.slice] using hquote_v
      rw [hq_val, hbuf2_take, wire_append, hs1_w, hs4_w, htot_val, List.take_add, hinv_take]
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_none_taken mem rfl hok1280 s.host rfl hinv.cfgEq hinv.routes4Take plain4 hinv.addr4 hinv.addr6
        hinv.groups4Len hinv.groups4Take srcU dstU .Unicast)
    have haddr_iff := addressed4_iff_spec c1280 e4 e6 g4 g6 hok1280 z.invoking htrust.1 srcU dstU hsrc_v4 hdst_v4 .Unicast
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours1280, _, _⟩ := haddr_iff
    have haddr_mtu := hostOf_with_mtu_addressed4 c 1280#usize e4 e6 g4 g6 z.invoking .unicast
    have hours : ac = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) z.invoking .unicast ∧ IsLocal4 e4 dstU ∧ (.Unicast : fictionet_interface_packets.LinkCast) ≠ .Broadcast := by
      rw [hours1280]; exact and_congr_left (fun _ => haddr_mtu)
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show srcU >>> 24#i32 ⦃ y => y.val = srcU.val / 2 ^ 24 ⦄ by
      step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow])
    have hmay_eval : v4.may_report4 srcU ac .Unicast = ok (mayReport4Bool ac .Unicast s24) := by
      unfold v4.may_report4 mayReport4Bool; cases ac <;> simp [hs24, bind_ok]
    have hprefix : v4.timed_out mem s.host s.reasm atIdx now =
        (if mayReport4Bool ac .Unicast s24 = false then ok s.host
         else if sl.key.protocol = v4.ICMP then do
           let s6 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) quote { start := sl.head }
           let b2 ← v4.is_icmp_error s6
           if b2 then ok s.host
           else do
             let from_ ← v4.source_for_error4 mem s.host dstU srcU
             v4.send mem s.host (from_, srcU) (.V4TimeExceeded 1#u8) quote
         else do
           let from_ ← v4.source_for_error4 mem s.host dstU srcU
           v4.send mem s.host (from_, srcU) (.V4TimeExceeded 1#u8) quote) := by
      unfold v4.timed_out
      refine exp4_low_bind hslot ?_; rw [hcast]; refine exp4_low_bind (a := (.Unicast, true)) rfl ?_
      simp only [↓reduceIte, hnot_bad_hd, Bool.false_eq_true]
      refine exp4_low_bind hunit_post.ok_eq ?_; simp only [hnot_short, ↓reduceIte]
      refine exp4_low_bind hqlen_ok (exp4_low_bind htot_op (exp4_low_bind hs_a (exp4_low_bind hs1
        (exp4_low_bind hs2 (exp4_low_bind hs3 (exp4_low_bind hs4_q (exp4_low_bind hs5 (exp4_low_bind hquote ?_))))))))
      simp only [lift, bind_ok]
      change (do let addr_cast ← v4.Host.addressed4 mem s.host srcU dstU .Unicast; _) = _
      refine exp4_low_bind hac (exp4_low_bind hmay_eval ?_)
      cases mayReport4Bool ac .Unicast s24 <;> rfl
    have hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hsrc_v4, Nat.mod_eq_of_lt (u32_lt srcU)]; rfl)
    have hdst_bv : BitVec.ofNat 32 (v4Dst z.invoking) = dstU.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hdst_v4, Nat.mod_eq_of_lt (u32_lt dstU)]; rfl)
    by_cases hmay : mayReport4Bool ac .Unicast s24 = false
    · by_cases hloc_cur : (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = false
      · exact ⟨s.host, [], {
          run := by rw [hprefix, hmay]; rfl
          now_eq := rfl, limit_last := rfl, config_eq := rfl, redir_eq := rfl, inv := hinv_nil
          reply := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc_cur⟩))⟩ }⟩
      · have hloc_t : (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = true := Bool.eq_true_of_not_eq_false hloc_cur
        have hloc_d : IsLocal4 e4 dstU := by rw [hdst_hdr, hdst_inv_u, local4_hostOf_iff] at hloc_t; exact hloc_t
        have hdest_cur : destined4 (hostOf c e4 e6 g4 g6) (destination4 z.invoking) = true := by
          have hne127 := (local4_facts c1280 e4 e6 g4 g6 hok1280 dstU hloc_d).2.2.2
          have hlb_f : loopback4 (destination4 z.header) = false := by
            rw [hdst_hdr, hdst_inv_u]
            exact Bool.eq_false_iff.mpr (fun h => hne127 ((loopback4_natBytes dstU).mp h))
          unfold destined4; rw [← hdst_hdr, hloc_t, hlb_f]; rfl
        by_cases own : (hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true
        · exact ⟨s.host, [], {
            run := by rw [hprefix, hmay]; rfl
            now_eq := rfl, limit_last := rfl, config_eq := rfl, redir_eq := rfl, inv := hinv_nil
            reply := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl own)⟩))⟩ }⟩
        · have hsupp : Icmp4ErrorSuppressed false (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
            unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden; left
            by_cases h0 : s24 = 0#u32
            · right; right; right; right; right; right; right; left
              unfold v4IsThisNetwork; rw [hsrc_bv]; have : srcU.val / 2 ^ 24 = 0 := by rw [← hs24v, h0]; rfl
              simpa using this
            · have hac_ne_ours : ac ≠ .Ours := fun ho => by subst ho; simp [mayReport4Bool, h0] at hmay
              have hna : ¬ Addressed4 (hostOf c e4 e6 g4 g6) z.invoking .unicast := fun ha =>
                hac_ne_ours (hours.mpr ⟨ha, hloc_d, fun h => by cases h⟩)
              have hvs_f : validSource4 (hostOf c e4 e6 g4 g6) (source4 z.invoking) = false := by
                by_contra hv; have hvt := Bool.eq_true_of_not_eq_false hv
                have permitted : ((hostOf c e4 e6 g4 g6).rejectOwnSource4 &&
                    (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking)) = false :=
                  Bool.eq_false_iff.mpr (mt Bool.and_eq_true_iff.mp own)
                exact hna ⟨hdest_cur, by simp [validSource4InProfile, hvt, permitted], by simp⟩
              have hvs_n : ¬ validSource4 (hostOf c e4 e6 g4 g6) (natBytes 4 srcU.val) = true := by
                rw [← hsrc_inv_u, hvs_f]; simp
              rw [validSource4_hostOf_iff] at hvs_n
              by_cases hloop : srcU.val / 2 ^ 24 = 127
              · right; right; right; right; right; right; right; right; left; unfold v4IsLoopback; rw [hsrc_bv]; simpa using hloop
              · by_cases hmc_s : srcU.val / 2 ^ 28 = 14
                · right; right; right; right; right; right; right; right; right; right; right; left; unfold v4IsMulticast; rw [hsrc_bv]; simpa using hmc_s
                · by_cases hlim_s : srcU = core.num.U32.MAX
                  · right; right; right; right; right; right; right; right; right; right; left; unfold v4IsLimitedBroadcast; rw [hsrc_bv]
                    simpa [core.num.U32.MAX, U32.rMax] using congrArg UScalar.val hlim_s
                  · by_cases hce_s : 15 ≤ srcU.val / 2 ^ 28
                    · right; right; right; right; right; right; right; right; right; right; right; right
                      unfold v4IsClassE; rw [hsrc_bv]; have := u32_lt srcU
                      exact ⟨by change srcU.val / 2 ^ 28 = 15; omega, fun hlim =>
                        hlim_s (UScalar.eq_of_val_eq (by unfold v4IsLimitedBroadcast at hlim; simpa [core.num.U32.MAX, U32.rMax] using hlim))⟩
                    · right; right; right; right; right; right; right; right; right; left
                      dsimp only; rw [hsrc_bv, show srcU.bv.toNat = srcU.val from rfl, broadcast4_hostOf_iff]
                      by_contra hnb; apply hvs_n; rintro (hge14 | h127 | hbc) <;> [omega; omega; exact hnb hbc]
          exact ⟨s.host, [], {
            run := by rw [hprefix, hmay]; rfl
            now_eq := rfl, limit_last := rfl, config_eq := rfl, redir_eq := rfl, inv := hinv_nil
            reply := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr (no_expire4ReplyOk_of_suppressed_native hsupp)))⟩))⟩ }⟩
    · have hmay_t : mayReport4Bool ac .Unicast s24 = true := Bool.eq_true_of_not_eq_false hmay
      obtain ⟨hac_ours, _, hs24_nz⟩ := mayReport4Bool_elim ac .Unicast s24 hmay_t
      have hs_nz24 : srcU.val / 2 ^ 24 ≠ 0 := by rw [← hs24v]; exact fun e => hs24_nz (UScalar.eq_of_val_eq e)
      obtain ⟨haddr_z, hloc_d, _⟩ := hours.mp hac_ours
      have hloc_hdr : (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = true := by
        rw [hdst_hdr, hdst_inv_u, local4_hostOf_iff]; exact hloc_d
      have hq_ok : (wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧
          v4Ihl (wire quote.val) ≥ 5 ∧ (wire quote.val).length ≥ v4HeaderLen (wire quote.val) := by
        have hlen_q : (wire quote.val).length = totU.val := by rw [wire_length]; exact hquote_l
        have hb0 : byteAt (wire quote.val) 0 = byteAt z.invoking 0 := by
          rw [hquote_prefix]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
        refine ⟨by omega, by unfold v4Version; rw [hb0]; exact htrust.2.1,
          by unfold v4Ihl; rw [hb0]; exact htrust.2.2.1,
          by unfold v4HeaderLen v4Ihl; rw [hb0, hlen_q]; have : v4Ihl z.invoking * 4 = sl.head.val := hhl_inv; unfold v4Ihl at this; omega⟩
      have hsend_branch :
          (v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
            icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false) →
          ∃ h' owe,
            (do
              let from_ ← v4.source_for_error4 mem s.host dstU srcU
              v4.send mem s.host (from_, srcU) (.V4TimeExceeded 1#u8) quote) = ok h' ∧
            h'.now = s.host.now ∧ h'.limit.last = s.host.limit.last ∧
            h'.config = s.host.config ∧ redirOf h' = redirOf s.host ∧
            IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
            ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ q.ring ≤ q.owed.length ∨
                ∃ z', r.zero = some z' ∧ ((hostOf c e4 e6 g4 g6).local4 (destination4 z'.header) = false ∨
                  ((hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z'.invoking) = true) ∨
                  Expire4NativeSilence c₀ z' ∨
                  ¬ ∃ fs, Expire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z' fs))) ∨
             (∃ z', r.zero = some z' ∧ r.abandoned = false ∧ q.owed.length < q.ring ∧
                (hostOf c e4 e6 g4 g6).local4 (destination4 z'.header) = true ∧
                Expire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z' owe)) := by
        intro hno_icmp_err
        obtain ⟨from_, hfrom, hloc_f, hnone_all⟩ := native_v4_source_for_error4_spec hinv dstU srcU hloc_d
        obtain ⟨h', owe, hsendp⟩ := native_v4_send_time_exceeded_spec hinv from_ srcU quote hq_ok (by rw [hquote_l, htot_val]; omega)
          (own_source4_of_held hinv.addr4 hloc_f)
        have hrun_t : (do
            let f0 ← v4.source_for_error4 mem s.host dstU srcU
            v4.send mem s.host (f0, srcU) (.V4TimeExceeded 1#u8) quote) = ok h' := by
          rw [hfrom, bind_ok]; exact hsendp.run
        rcases hsendp.outcome with ⟨rfl, hfail⟩ | ⟨nh, f, out, rfl, hconf_nh, hf_nh, hf_len, hf_tos, hcar, hwh_o, htos_o, httl_o, hpr_o, hsrc_o, hdst_o, henc_o⟩
        · rcases hfail with hbig | hnh_none | hfull
          · have hsil : Expire4NativeSilence c₀ z := by
              unfold Expire4NativeSilence
              have htk_len : (z.invoking.take (v4HeaderLen z.invoking + 8)).length = quote.length := by
                rw [List.length_take, hinv_len, hhl_inv, hquote_l, htot_val, hqlen_val]; omega
              rw [htk_len, ← hmtu0]; exact hbig
            exact ⟨h', [], hrun_t, hsendp.now_eq, by rw [hsendp.limit_eq], hsendp.config_eq, hsendp.redir_eq, hsendp.inv,
              Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inl hsil))⟩))⟩⟩
          · have hno_all := hnone_all hnh_none
            have hno_exp : ¬ ∃ fs, Expire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z fs := by
              rintro ⟨fs, hne_fs, out, x, herr, hcar_r, hfs_ok⟩
              cases fs with
              | nil => exact hne_fs rfl
              | cons f0 rest =>
                obtain ⟨_, hftos0, hfh0⟩ := hfs_ok f0 List.mem_cons_self
                have hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true := herr.fields.src_own
                let hsrc_u : U32 := UScalar.ofNat out.header.src.toNat
                  (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
                obtain ⟨e_src, he_mem, he_addr⟩ := (local4_hostOf_iff c e4 e6 g4 g6 hsrc_u).mp (by simpa [hsrc_u] using hown)
                have hdst_o : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) := herr.fields.dst_eq
                have hk_f0 : Whole.key4 f0.bytes = ⟨false, natBytes 4 e_src.address.val, natBytes 4 srcU.val, 0⟩ := by
                  rcases hcar_r with ⟨f1, hfs_eq, hcar1, _⟩ | ⟨_, dgs, hfrag_spec, hfs_len, hparts⟩
                  · injection hfs_eq with hf0_eq _; subst hf0_eq
                    rw [key4_of_carries4 hcar1]
                    unfold Whole.key4Datagram; rw [← hcar1.2, hftos0, he_addr, hdst_o, hsrc_bv]; simp [hsrc_u]
                  · cases dgs with
                    | nil => simp at hfs_len
                    | cons dg0 drest =>
                      have hcar0 : Carries4 dg0 f0 := (hparts (dg0, f0) List.mem_cons_self).1
                      have hdg0_spec := hfrag_spec.2.2.2.2.2 0 dg0 rfl
                      have hdg0_src : dg0.header.src = out.header.src := hdg0_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      have hdg0_dst : dg0.header.dst = out.header.dst := hdg0_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      rw [key4_of_carries4 hcar0]
                      unfold Whole.key4Datagram; rw [← hcar0.2, hftos0, hdg0_src, hdg0_dst, he_addr, hdst_o, hsrc_bv]; simp [hsrc_u]
                rw [hk_f0] at hfh0
                exact not_firstHopWithStatic_of_configuredHop4_none_native hinv hns htie (hno_all e_src he_mem) ⟨f0.nextHop, hfh0⟩
            exact ⟨h', [], hrun_t, hsendp.now_eq, by rw [hsendp.limit_eq], hsendp.config_eq, hsendp.redir_eq, hsendp.inv,
              Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr hno_exp))⟩))⟩⟩
          · have hring : q.ring ≤ q.owed.length := by rw [hinv.ringFrozen, hinv.owed.frames_len]; omega
            exact ⟨h', [], hrun_t, hsendp.now_eq, by rw [hsendp.limit_eq], hsendp.config_eq, hsendp.redir_eq, hsendp.inv,
              Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hring))⟩⟩
        · have hlt_ring : q.owed.length < q.ring := by
            have h2 := hsendp.inv.owed.frames_len; have h3 := hsendp.inv.owed.len_le; have h4 := hsendp.inv.ringFrozen
            dsimp only at h2 h3 h4; simp only [List.length_append, List.length_singleton] at h2; omega
          have hf_le_mtu : f.bytes.length ≤ c.mtu.val := (hsendp.inv.owedWire f (by simp)).1
          obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := local4_facts c1280 e4 e6 g4 g6 hok1280 dstU hloc_d
          obtain ⟨hnb_f, hlt14_f, hne0_f, hne127_f⟩ := local4_facts c1280 e4 e6 g4 g6 hok1280 from_ hloc_f
          have hvs := Addressed4.valid_source haddr_z; rw [hsrc_inv_u, validSource4_hostOf_iff] at hvs
          have hdst_b_f : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header) = false :=
            Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_hdr, hdst_inv_u, broadcastTo4_hostOf_iff]; exact hnb_d)
          have hnsupp : ¬ Icmp4ErrorSuppressed false (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
            unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden Ipv4Arrival.linkLayerBroadcast
            simp only [Bool.false_eq_true, false_and, or_false, hlg_f, hdst_b_f, hfo0, hsrc_bv, hdst_bv]
            rintro (⟨hp1, hlen_gt, herr_t⟩ | hbc | hmc | hlim | h0d | hlb | hfnz | h0s | h127s | hdir_s | hlims | hmcs | hces)
            · rw [hno_icmp_err hp1 hlen_gt] at herr_t; cases herr_t
            · cases hbc
            · unfold v4IsMulticast at hmc; simp only [UScalar.bv_toNat] at hmc; omega
            · unfold v4IsLimitedBroadcast at hlim; exact hnb_d (Or.inl (by simpa using hlim))
            · unfold v4IsThisNetwork at h0d; simp only [UScalar.bv_toNat] at h0d; omega
            · cases hlb
            · exact hfnz rfl
            · unfold v4IsThisNetwork at h0s; simp only [UScalar.bv_toNat] at h0s; omega
            · unfold v4IsLoopback at h127s; exact hvs (Or.inr (Or.inl (by simpa using h127s)))
            · simp only [UScalar.bv_toNat, broadcast4_hostOf_iff] at hdir_s; exact hvs (Or.inr (Or.inr hdir_s))
            · unfold v4IsLimitedBroadcast at hlims; exact hvs (Or.inl (by simp only [UScalar.bv_toNat] at hlims; omega))
            · unfold v4IsMulticast at hmcs; exact hvs (Or.inl (by simp only [UScalar.bv_toNat] at hmcs; omega))
            · unfold v4IsClassE at hces; exact hvs (Or.inl (by simp only [UScalar.bv_toNat] at hces; omega))
          have hsrc_nat : out.header.src.toNat = from_.val := by rw [hsrc_o]; rfl
          have hdst_nat : out.header.dst.toNat = srcU.val := by rw [hdst_o]; rfl
          have hown_src : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
            show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true
            rw [hsrc_nat, local4_hostOf_iff]; exact hloc_f
          have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (BitVec.ofNat 32 (v4Dst z.invoking)) := by
            rw [hdst_bv]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 dstU.val) = true
            rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1))
          have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out :=
            Ipv4HostMaySendFields.spec
              { ttl_ne := by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega
                source_ok := Or.inl ⟨hown_src,
                  by unfold v4IsThisNetwork; rw [hsrc_nat]; omega,
                  by unfold v4IsLimitedBroadcast; rw [hsrc_nat]; intro e; exact hnb_f (Or.inl (by simpa using e)),
                  by show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 out.header.src.toNat) = true
                     rw [hsrc_nat, broadcast4_hostOf_iff]; intro h1; exact hnb_f (Or.inr (Or.inr h1)),
                  by unfold v4IsMulticast; rw [hsrc_nat]; omega⟩
                dest_not_this_network := by unfold v4IsThisNetwork; rw [hdst_nat]; omega
                loopback_off_network := fun _ =>
                  ⟨by unfold v4IsLoopback; rw [hsrc_nat]; omega,
                   by unfold v4IsLoopback; rw [hdst_nat]; intro h1; exact hvs (Or.inr (Or.inl h1))⟩
                link_broadcast_ok := fun h => by cases h }
          have hdst_out : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) :=
            BitVec.eq_of_toNat_eq (by rw [hdst_nat, hsrc_bv]; rfl)
          have hquote : Icmp4Quote z.invoking (wire quote.val) := by
            refine ⟨by rw [hquote_prefix]; exact List.take_prefix _ _, ?_⟩
            rw [wire_length, show quote.val.length = quote.length from rfl, hquote_l, htot_val, hqlen_val, hinv_len, hhl_inv]
            omega
          have herr_for : Icmp4ErrorFor (errorContext4 (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6).upper4)
              z.invoking .reassemblyTimeout (.timeExceeded 1 (wire quote.val)) :=
            ⟨hfo0, hmf1, wire quote.val, rfl⟩
          have hcar_reply : Whole.Carries4Reply
              (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key4Datagram out))) out [f] :=
            Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
              simp only [show (Whole.key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte,
                hostOf, RfcFormIpReading.ipHostOf, min_self]
              exact hf_le_mtu⟩
          have hfh_f : FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val (Whole.key4 f.bytes) f.nextHop := by
            have hk_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 srcU.val, 0⟩ := by
              rw [key4_of_carries4 hcar]
              unfold Whole.key4Datagram; rw [hsrc_nat, hdst_nat, htos_o]
            rw [hk_f, hf_nh]
            exact firstHopWithStatic_of_configuredHop4_native hinv hns hconf_nh
          exact ⟨h', [f], hrun_t, hsendp.now_eq, by rw [hsendp.limit_eq], hsendp.config_eq, hsendp.redir_eq, hsendp.inv,
            Or.inr ⟨z, hz, hr_nab, hlt_ring, hloc_hdr,
              ⟨by simp, out, .timeExceeded 1 (wire quote.val),
                Icmp4ErrorResponseFields.spec {
                  trusted := Or.inl htrust, router_short_total := fun h _ => by cases h
                  not_suppressed := hnsupp, dst_not_directed_broadcast := hndir_dst
                  src_own := hown_src, may_send := hmay_send, whole := hwh_o
                  encodes := ⟨f.bytes, hcar.1⟩, protocol_icmp := hpr_o
                  dst_eq := hdst_out, payload_encodes := henc_o, error_for := herr_for
                  quote := hquote },
                hcar_reply, fun f' hf' => by
                  simp only [List.mem_singleton] at hf'; subst hf'
                  exact ⟨by rw [← hmtu0]; exact hf_le_mtu, hf_tos, hfh_f⟩⟩⟩⟩
      by_cases hproto : sl.key.protocol = v4.ICMP
      · obtain ⟨s6, hs6, hs6v, hs6l⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := sl.head } quote
            (by show sl.head.val ≤ quote.length; rw [hquote_l, htot_val]; omega))
        have hs6l' : s6.length = quote.length - sl.head.val := hs6l
        have hs6' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) quote { start := sl.head } = ok s6 := hs6
        have hberr := v4_is_icmp_error_spec s6
        have hs6_w : wire s6.val = (z.invoking.drop sl.head.val).take qlenU.val := by
          rw [hs6v, wire_drop, hquote_prefix, List.drop_take, htot_val]; simp
        generalize hb2 : decide (0 < s6.length ∧
          (byteAt (wire s6.val) 0 = 3 ∨ byteAt (wire s6.val) 0 = 4 ∨
           byteAt (wire s6.val) 0 = 5 ∨ byteAt (wire s6.val) 0 = 11 ∨
           byteAt (wire s6.val) 0 = 12)) = berr at hberr
        cases berr with
        | true =>
          have hsupp_ic : Icmp4ErrorSuppressed false (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
            have ⟨hpos6, hty⟩ := of_decide_eq_true hb2
            have hqpos : 0 < qlenU.val := by rw [hs6l', hquote_l, htot_val] at hpos6; omega
            have hb_eq : byteAt (wire s6.val) 0 = byteAt z.invoking (v4HeaderLen z.invoking) := by
              rw [hs6_w, hhl_inv]; unfold byteAt; rw [List.getElem?_take_of_lt hqpos, List.getElem?_drop, Nat.add_zero]
            unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden; left; left
            refine ⟨by rw [hpr_inv, hproto]; unfold v4.ICMP; rfl, by rw [hhl_inv, hinv_len]; omega, ?_⟩
            unfold icmp4IsErrorType; rw [← hb_eq]; rcases hty with h | h | h | h | h <;> simp [h]
          exact ⟨s.host, [], {
            run := by rw [hprefix]; simp only [hmay_t, Bool.true_eq_false, hproto, ↓reduceIte, hs6', bind_ok, hberr]
            now_eq := rfl, limit_last := rfl, config_eq := rfl, redir_eq := rfl, inv := hinv_nil
            reply := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr (no_expire4ReplyOk_of_suppressed_native hsupp_ic)))⟩))⟩ }⟩
        | false =>
          obtain ⟨h', owe, hrun_t, hnow', hlim', hcfg', hred', hinv', hrep⟩ := hsend_branch (fun _ hgt => by
            have hqpos : 0 < qlenU.val := by rw [hqlen_val]; rw [hhl_inv, hinv_len] at hgt; omega
            have hpos6 : 0 < s6.length := by rw [hs6l', hquote_l, htot_val]; omega
            have hb_eq : byteAt (wire s6.val) 0 = byteAt z.invoking (v4HeaderLen z.invoking) := by
              rw [hs6_w, hhl_inv]; unfold byteAt; rw [List.getElem?_take_of_lt hqpos, List.getElem?_drop, Nat.add_zero]
            have hnf := of_decide_eq_false hb2
            unfold icmp4IsErrorType; rw [← hb_eq]
            by_contra hc; apply hnf; refine ⟨hpos6, ?_⟩
            exact of_decide_eq_true (Bool.not_eq_false _ |>.mp hc))
          exact ⟨h', owe, {
            run := by rw [hprefix]; simp only [hmay_t, Bool.true_eq_false, hproto, ↓reduceIte, hs6', bind_ok, hberr, Bool.false_eq_true]; exact hrun_t
            now_eq := hnow', limit_last := hlim', config_eq := hcfg', redir_eq := hred', inv := hinv', reply := hrep }⟩
      · obtain ⟨h', owe, hrun_t, hnow', hlim', hcfg', hred', hinv', hrep⟩ := hsend_branch (fun hp1 _ => by
          exfalso; apply hproto; exact UScalar.eq_of_val_eq (by rw [← hpr_inv, hp1]; unfold v4.ICMP; rfl))
        exact ⟨h', owe, {
          run := by rw [hprefix]; simp only [hmay_t, Bool.true_eq_false, hproto, ↓reduceIte]; exact hrun_t
          now_eq := hnow', limit_last := hlim', config_eq := hcfg', redir_eq := hred', inv := hinv', reply := hrep }⟩

end NativeLowMtuV4FragExpire

#print axioms v4_timed_out_native

end StackGlue.Poll
