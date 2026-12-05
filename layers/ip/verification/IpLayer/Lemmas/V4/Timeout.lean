import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.V4.Deliver.HandleRedirect

/-! # IP layer proofs: V4 Timeout

This file: `step_bind`, `v4_source_for_error4_loop_spec`, `v4_source_for_error4_spec`, `v4_timed_out_spec`, `v4_slot_for_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## `v4.source_for_error4`, `v4.timed_out`, `v4.slot_for` -/

private theorem v4_source_for_error4_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (hcfg : host.config = c) (hr4 : host.routes4_len = 0#usize)
    (s4 : Slice Cidr4) (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst) :
    ∀ (n : Nat) (k : Usize), host.v4_len.val - k.val ≤ n →
      ∃ from_,
        v4.source_for_error4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
          host.last4 host.last6 host.limit host.limit4 host.icmp
          host.payload_max host.routes4_len host.routes6_len host.now host.last4_until
          host.last6_until host.routes4 host.routes6 host.want_wake host.redirect4_src
          host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw
          host.groups4_len host.groups6_len host.groups4 host.groups6 host.pmtu6
          host.link_mtu6 host.acquiring4 host.pmtu4 dst src s4 k = ok from_ ∧
        IsLocal4 e4 from_ ∧
        (hop4For c e4 (redirOf host) from_ src 0#u8 = none →
          ∀ e ∈ (s4.val.take host.v4_len.val).drop k.val,
            hop4For c e4 (redirOf host) e.address src 0#u8 = none) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [v4.source_for_error4_loop]
    have hge : ¬ (k < host.v4_len) := by show ¬ (k.val < host.v4_len.val); omega
    have hnil : (s4.val.take host.v4_len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
    refine ⟨dst, by simp only [hge, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩
  | succ n ih =>
    intro k hk
    rw [v4.source_for_error4_loop]
    by_cases hlt : k < host.v4_len
    · have hklt_v : k.val < host.v4_len.val := by scalar_tac
      have hklt_s : k.val < s4.length := by omega
      have hklt_sv : k.val < s4.val.length := by simpa [Slice.length] using hklt_s
      obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Slice.index_usize_spec s4 k hklt_s)
      have hdrop : (s4.val.take host.v4_len.val).drop k.val =
          c1 :: (s4.val.take host.v4_len.val).drop (k.val + 1) := by
        have hkl : k.val < (s4.val.take host.v4_len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hs4le; omega
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take, hc1v]
      have hc1_mem : c1 ∈ e4 := by
        rw [← hs4eq]; have : c1 ∈ (s4.val.take host.v4_len.val).drop k.val := by rw [hdrop]; exact List.mem_cons_self
        exact List.mem_of_mem_drop this
      obtain ⟨nh, hnh, hnh_eq⟩ := ok_of_spec
        (next_hop4_for_spec mem host s4 hs4 hs4le hr4 c1.address src 0#u8)
      rw [hcfg, hs4eq] at hnh_eq
      cases hhop : hop4For c e4 (redirOf host) c1.address src 0#u8 with
      | some y =>
        rw [hhop, Option.map_some] at hnh_eq
        refine ⟨c1.address, ?_, ⟨c1, hc1_mem, rfl⟩, fun hnone => by rw [hhop] at hnone; cases hnone⟩
        simp only [hlt, ↓reduceIte, hc1, bind_ok]
        have hnh' : Host.next_hop4_for mem
            { config := host.config, v4 := host.v4, v4_len := host.v4_len, v6 := host.v6,
              v6_len := host.v6_len, last4 := host.last4, last6 := host.last6,
              limit := host.limit, limit4 := host.limit4,
              icmp := host.icmp, payload_max := host.payload_max, routes4_len := host.routes4_len,
              routes6_len := host.routes6_len, now := host.now, last4_until := host.last4_until,
              last6_until := host.last6_until, routes4 := host.routes4, routes6 := host.routes6,
              want_wake := host.want_wake, redirect4_src := host.redirect4_src,
              redirect4_dst := host.redirect4_dst, redirect4_tos := host.redirect4_tos,
              redirect4_set := host.redirect4_set, redirect4_gw := host.redirect4_gw,
              groups4_len := host.groups4_len, groups6_len := host.groups6_len,
              groups4 := host.groups4, groups6 := host.groups6, pmtu6 := host.pmtu6,
              link_mtu6 := host.link_mtu6, acquiring4 := host.acquiring4, pmtu4 := host.pmtu4 }
            c1.address src 0#u8 = ok nh := hnh
        rw [hnh', bind_ok, hnh_eq]; rfl
      | none =>
        rw [hhop, Option.map_none] at hnh_eq
        obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        obtain ⟨from_, hrec, hloc_f, hall_rest⟩ := ih k1 (by rw [hk1v]; scalar_tac)
        refine ⟨from_, ?_, hloc_f, ?_⟩
        · simp only [hlt, ↓reduceIte, hc1, bind_ok]
          have hnh' : Host.next_hop4_for mem
              { config := host.config, v4 := host.v4, v4_len := host.v4_len, v6 := host.v6,
                v6_len := host.v6_len, last4 := host.last4, last6 := host.last6,
                limit := host.limit, limit4 := host.limit4,
                icmp := host.icmp, payload_max := host.payload_max, routes4_len := host.routes4_len,
                routes6_len := host.routes6_len, now := host.now, last4_until := host.last4_until,
                last6_until := host.last6_until, routes4 := host.routes4, routes6 := host.routes6,
                want_wake := host.want_wake, redirect4_src := host.redirect4_src,
                redirect4_dst := host.redirect4_dst, redirect4_tos := host.redirect4_tos,
                redirect4_set := host.redirect4_set, redirect4_gw := host.redirect4_gw,
                groups4_len := host.groups4_len, groups6_len := host.groups6_len,
                groups4 := host.groups4, groups6 := host.groups6, pmtu6 := host.pmtu6,
                link_mtu6 := host.link_mtu6, acquiring4 := host.acquiring4, pmtu4 := host.pmtu4 }
              c1.address src 0#u8 = ok nh := hnh
          rw [hnh', bind_ok, hnh_eq]
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok, hrec]
        · intro hnone e he
          rw [hdrop, List.mem_cons] at he
          rcases he with rfl | htail
          · exact hhop
          · exact hall_rest hnone e (by rw [hk1v]; simpa using htail)
    · have hge : host.v4_len.val ≤ k.val := by scalar_tac
      have hnil : (s4.val.take host.v4_len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
      refine ⟨dst, by simp only [hlt, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩

theorem v4_source_for_error4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (hcfg : host.config = c) (hr4 : host.routes4_len = 0#usize)
    (s4 : Slice Cidr4) (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst) :
    ∃ from_, v4.source_for_error4 mem host dst src = ok from_ ∧
      IsLocal4 e4 from_ ∧
      (hop4For c e4 (redirOf host) from_ src 0#u8 = none →
        ∀ e ∈ e4, hop4For c e4 (redirOf host) e.address src 0#u8 = none) := by
  obtain ⟨nh, hnh, hnh_eq⟩ := ok_of_spec
    (next_hop4_for_spec mem host s4 hs4 hs4le hr4 dst src 0#u8)
  rw [hcfg, hs4eq] at hnh_eq
  cases hhop : hop4For c e4 (redirOf host) dst src 0#u8 with
  | some y =>
    rw [hhop, Option.map_some] at hnh_eq
    refine ⟨dst, ?_, hloc_d, fun hnone => by rw [hhop] at hnone; cases hnone⟩
    unfold v4.source_for_error4; rw [hnh, bind_ok, hnh_eq]; rfl
  | none =>
    rw [hhop, Option.map_none] at hnh_eq
    obtain ⟨from_, hloop, hloc_f, hall⟩ :=
      v4_source_for_error4_loop_spec mem c e4 host hcfg hr4 s4 hs4 hs4le hs4eq dst src hloc_d
        host.v4_len.val 0#usize (by simp)
    refine ⟨from_, ?_, hloc_f, fun hnone e he => hall hnone e (by simpa [hs4eq] using he)⟩
    unfold v4.source_for_error4
    rw [hnh, bind_ok, hnh_eq]
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hs4, bind_ok, hloop]

/-- What `v4.timed_out` does with the IPv4 reassembly `k` in slot `atIdx` past its deadline:
the host `h'` after it, refining `expireReasm4` at `t` owing the frames `owe`. -/
structure TimedOut4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (atIdx : Usize) (now : U64) (t : Nat) (k : FictionetSpec.Ip.Host.Key)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (owe : List StackBoundary.Frame) : Prop where
  run : v4.timed_out mem s.host s.reasm atIdx now = ok h'
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm4 t k owe)
        { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) }
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  limit : h'.limit = s.host.limit
  now_kept : h'.now = s.host.now
  want_wake : h'.want_wake = s.host.want_wake
  icmp_count : h'.icmp.count = s.host.icmp.count
  icmp_len : h'.icmp.len.val ≤ s.host.icmp.len.val + 1
  /-- Every owed frame fits the IPv4 minimum MTU's quote. -/
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 1280

/-- Unconditional IPv4 reassembly timeout handler (`v4.timed_out`): refines
`Whole.Step.expireReasm4` whenever `s.host.icmp.len < s.host.icmp.count` and
the expired slot is a `Gathering` IPv4 slot with `head > 0`. -/
theorem v4_timed_out_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (atIdx : Usize) (now : U64) (t : Nat)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (k, r) ∈ q.reasm) (hunf : ¬ ∃ n z, Finished r n z)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (hexp : r.first + timeout (hostOf c e4 e6 g4 g6) k ≤ t) :
    ∃ h' owe, TimedOut4Post mem c e4 e6 g4 g6 s q atIdx now t k h' owe := by
  let sl := ss.val[atIdx.val]'hvl
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl', hslot⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl' = sl := rfl
  rw [hsl_eq] at hslot
  have hk_v4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv4] at hk
    exact ⟨_, _, _, _, hk⟩
  have hcanon := hmatch.keyCanon
  unfold KeyCanonical at hcanon; rw [hv4] at hcanon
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
  have hzm := hzero_m z hz
  obtain ⟨_, _, hlg_eq, hv4_m⟩ := hzm
  rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, hinv_len, hinv_take, hzq_eq, htrust, hfo0, hmf1, hhl_inv, htl_inv,
    hsrc_inv, hdst_inv, hdest_inv, hpr_inv, _⟩ := hv4_m
  have hinv_silent : IpInv mem c e4 e6 g4 g6 { s with host := s.host } { q with owed := q.owed ++ [] } := by
    have : { q with owed := q.owed ++ [] } = q := by cases q; simp
    rw [this]; exact hinv
  have hdst_hdr : destination4 z.header = destination4 z.invoking := by
    rw [← hinv_take]; unfold destination4 slice
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  cases hcast : sl.cast with
  | Multicast | Broadcast =>
    have hrun : v4.timed_out mem s.host s.reasm atIdx now = ok s.host := by
      unfold v4.timed_out; rw [hslot, bind_ok, hcast]; simp
    have hlg_t : z.linkGroup = true := by rw [hlg_eq, hcast]; rfl
    have hsupp : Icmp4ErrorSuppressed false
        (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
        ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
      unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
      left; right; right; right; right; right; left; simp only [hlg_t, ↓reduceIte]; rfl
    exact ⟨s.host, [], {
      run := hrun,
      step := ⟨r, hmem, hk_v4, hexp, hunf, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hsupp⟩))⟩, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]⟩,
      inv := hinv_silent,
      limit := rfl,
      now_kept := rfl,
      want_wake := rfl,
      icmp_count := rfl,
      icmp_len := by omega,
      owe_size := fun _ h => by cases h }⟩
  | Unicast =>
    have hlg_f : z.linkGroup = false := by rw [hlg_eq, hcast]; rfl
    have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hnot_bad_hd : ((sl.head < v4.HEADER) || (sl.head > 60#usize)) = false := by
      rw [hhdr4]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
    have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
        ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
      intro ss0 hss0 h0
      rw [hss, Result.ok.injEq] at hss0; subst hss0
      change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
    obtain ⟨hvl2, unit, hunit_post⟩ :=
      reasm_unit_spec mem s.reasm atIdx hinv.reasm.wf hat hnf_sl ss bs hss hbs
    have hunit := hunit_post.ok_eq
    have hunit_app := hunit_post.val_append
    have hunit_len := hunit_post.len_eq
    have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl
    rw [hsl2] at hunit_app hunit_len
    have hnot_short : ¬ (Slice.len unit < sl.head) := by
      change ¬ (unit.length < sl.head.val); omega
    let qlenU : Usize := if sl.zero < 8#usize then sl.zero else 8#usize
    have hqlen_ok : (if sl.zero < 8#usize then ok sl.zero else ok 8#usize) = ok qlenU := by
      dsimp only [qlenU]; split_ifs <;> rfl
    have hqlen_val : qlenU.val = min sl.zero.val 8 := by
      dsimp only [qlenU]; split_ifs with h <;> scalar_tac
    have h96_max : (96 : Nat) ≤ Usize.max := by clear * -; scalar_tac
    have h60' : sl.head.val ≤ 60 := h60
    obtain ⟨totU, htot_op, htot_val⟩ := ok_of_spec
      (Usize.add_spec (x := sl.head) (y := qlenU) (by omega))
    let buf0 := Array.repeat 68#usize 0#u8
    have hbuf0_len : buf0.length = 68 := by simp [buf0]
    have h68 : totU.val ≤ 68 := by omega
    have hinv_len' : z.invoking.length = sl.head.val + sl.zero.val := hinv_len
    obtain ⟨⟨s_a, back_a⟩, hs_a, _, hs_al, hback_a⟩ := ok_of_spec
      (Array.index_mut_SliceIndexRangeToUsizeSlice buf0 { «end» := sl.head } (by scalar_tac))
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit (by show sl.head.val ≤ unit.length; omega))
    have hcopy1_len : s_a.length = s1.length := by rw [hs_al, hs1l]
    obtain ⟨s2, hs2, hs2eq⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s_a s1 hcopy1_len)
    let buf1 := back_a s2
    have hbuf1_val : buf1.val = (buf0.val.setSlice! 0 s1.val) := by
      show (back_a s2).val = _; rw [hback_a s2, hs2eq]
    obtain ⟨⟨s3, back_b⟩, hs3, _, hs3l, hback_b⟩ := ok_of_spec
      (Array.index_mut_SliceIndexRangeUsizeSlice.step buf1
        { start := sl.head, «end» := totU } (by show sl.head.val ≤ totU.val; omega)
        (by show totU.val ≤ (68#usize : Usize).val; change totU.val ≤ 68; omega))
    dsimp only at hs3l
    obtain ⟨s4_q, hs4_q, hs4_qv, hs4_ql⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := qlenU } sl.zero_quote.to_slice
        (by show qlenU.val ≤ sl.zero_quote.to_slice.length; simp [Array.to_slice, Slice.length]; omega))
    dsimp only [Array.to_slice] at hs4_qv hs4_ql
    have hcopy2_len : s3.length = s4_q.length := by rw [hs3l, hs4_ql, htot_val]; omega
    obtain ⟨s5, hs5, hs5eq⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 s4_q hcopy2_len)
    let buf2 := back_b s5
    have hbuf2_val : buf2.val = (buf1.val.setSlice! sl.head.val s4_q.val) := by
      show (back_b s5).val = _; rw [hback_b s5, hs5eq]
    obtain ⟨quote, hquote, hquote_v, hquote_l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := totU } buf2.to_slice
        (by show totU.val ≤ buf2.to_slice.length; simp [Array.to_slice, Slice.length]; omega))
    dsimp only at hquote_v hquote_l
    have hs1_eq : s1.val = slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val := by
      rw [hs1v, hunit_app, List.slice]
      have hhl_b : (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = sl.head.val := by
        have hsh_w' : wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val) = z.header := hsh_w
        have h1 := congrArg List.length hsh_w'; rw [wire_length] at h1
        have h2 : z.header.length = sl.head.val := by
          rw [← hinv_take, List.length_take]; change min sl.head.val z.invoking.length = sl.head.val; omega
        omega
      simp [List.take_append_of_le_length (le_of_eq hhl_b.symm), hhl_b]
    have hs4q_eq : s4_q.val = sl.zero_quote.val.take (min sl.zero.val 8) := by
      rw [hs4_qv, List.slice, hqlen_val]; simp
    have hquote_val_eq : quote.val = s1.val ++ s4_q.val := by
      have hlen1 : s1.val.length = sl.head.val := hs1l
      have hlen2 : s4_q.val.length = qlenU.val := hs4_ql
      have hb0l : buf0.val.length = 68 := hbuf0_len
      have hb1l : buf1.val.length = 68 := by rw [hbuf1_val, List.length_setSlice!, hb0l]
      have hb2l : buf2.val.length = 68 := by rw [hbuf2_val, List.length_setSlice!, hb1l]
      apply List.ext_getElem
      · rw [List.length_append, hlen1, hlen2]; show quote.length = _; rw [hquote_l, htot_val]
      · intro idx hi1 hi2
        have hidx_tot : idx < totU.val := by
          have : quote.val.length = totU.val := hquote_l; omega
        have hquote_v' : quote.val = buf2.val.slice 0 totU.val := by
          simpa using hquote_v
        have hq_opt : quote.val[idx]? = buf2.val[idx]? := by
          rw [hquote_v', List.getElem?_eq_getElem (by rw [← hquote_v']; exact hi1),
            List.getElem_slice 0 totU.val idx buf2.val ⟨by omega, by omega⟩]
          simp [Nat.zero_add, List.getElem?_eq_getElem (by omega)]
        have hq_eq : quote.val[idx]'hi1 = buf2.val[idx]'(by omega) := by
          rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (by omega)] at hq_opt
          exact Option.some.inj hq_opt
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
            rw [hbuf2_val]
            exact List.setSlice!_getElem?_middle buf1.val s4_q.val sl.head.val idx
              ⟨by omega, by omega, by omega⟩
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget2
          simpa [hlen1] using Option.some.inj hget2
    have hquote_w : wire quote.val = z.invoking.take (sl.head.val + min sl.zero.val 8) := by
      rw [hquote_val_eq, wire_append, hs1_eq, hsh_w, hs4q_eq, hzq_eq, ← hinv_take]
      have h1 : z.invoking.take (sl.head.val + min sl.zero.val 8) =
          z.invoking.take sl.head.val ++ (z.invoking.drop sl.head.val).take (min sl.zero.val 8) := by
        rw [List.take_add]
      exact h1.symm
    have hquote_w_8 : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8) := by
      rw [hquote_w, hhl_inv]
      have hhl_sl : sl.head.val = v4HeaderLen z.invoking := hhl_inv.symm
      by_cases hle8 : sl.zero.val ≤ 8
      · rw [Nat.min_eq_left hle8, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      · rw [Nat.min_eq_right (by omega)]
    have hquote_len : 20 ≤ quote.length ∧ quote.length ≤ 68 := by
      have h20' : 20 ≤ sl.head.val := h20
      rw [hquote_l, htot_val]; omega
    let srcU : U32 := UScalar.cast .U32 sl.key.source
    let dstU : U32 := UScalar.cast .U32 sl.key.destination
    have hsrc_val : srcU.val = sl.key.source.val := by
      change (UScalar.cast .U32 sl.key.source).val = _
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hcanon.1
    have hdst_val : dstU.val = sl.key.destination.val := by
      change (UScalar.cast .U32 sl.key.destination).val = _
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hcanon.2.1
    have hsrc_inv_u : source4 z.invoking = natBytes 4 srcU.val := by
      rw [hsrc_inv, hsrc_val, Nat.mod_eq_of_lt hcanon.1]
    have hdst_inv_u : destination4 z.invoking = natBytes 4 dstU.val := by
      rw [hdst_inv, hdst_val, Nat.mod_eq_of_lt hcanon.2.1]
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
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
        hinv.groups4.1 hinv.groups4.2 (by rw [hinv.cfgEq]; exact hinv.defaults.1) srcU dstU .Unicast)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk z.invoking htrust.1 srcU dstU hsrc_v4 hdst_v4 .Unicast
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, hmc⟩ := haddr_iff
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show srcU >>> 24#i32 ⦃ r => r.val = srcU.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    let isOurs : Bool := decide (ac = .Ours)
    have hmay_eval : v4.may_report4 srcU ac .Unicast = ok (isOurs && (s24 != 0#u32)) := by
      unfold v4.may_report4
      cases ac <;> simp [isOurs, hs24, bind_ok]
    have hto_prefix : v4.timed_out mem s.host s.reasm atIdx now =
        (if (isOurs && (s24 != 0#u32)) then
           if sl.key.protocol = v4.ICMP then do
             let s6 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
               quote { start := sl.head }
             let b2 ← v4.is_icmp_error s6
             if b2 then ok s.host
             else do
               let from_ ← v4.source_for_error4 mem s.host dstU srcU
               v4.send mem s.host (from_, srcU) (fictionet_proto_ip.icmp.Message.V4TimeExceeded 1#u8) quote
           else do
             let from_ ← v4.source_for_error4 mem s.host dstU srcU
             v4.send mem s.host (from_, srcU) (fictionet_proto_ip.icmp.Message.V4TimeExceeded 1#u8) quote
         else ok s.host) := by
      unfold v4.timed_out
      refine step_bind hslot ?_
      rw [hcast]
      refine step_bind (a := (.Unicast, true)) rfl ?_
      simp only [↓reduceIte, hnot_bad_hd, Bool.false_eq_true]
      refine step_bind hunit ?_
      simp only [hnot_short, ↓reduceIte]
      refine step_bind hqlen_ok ?_
      refine step_bind htot_op ?_
      refine step_bind hs_a ?_
      refine step_bind hs1 ?_
      refine step_bind hs2 ?_
      refine step_bind hs3 ?_
      refine step_bind hs4_q ?_
      refine step_bind hs5 ?_
      refine step_bind hquote ?_
      simp only [lift, bind_ok]
      change (do let addr_cast ← v4.Host.addressed4 mem s.host srcU dstU .Unicast; _) = _
      refine step_bind hac ?_
      refine step_bind hmay_eval ?_
      rfl
    by_cases hmay : (isOurs && (s24 != 0#u32)) = false
    · -- Suppressed by `may_report4`: prove `Icmp4ErrorSuppressed`!
      have hsupp : Icmp4ErrorSuppressed false
          (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
          ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
        unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
        left
        by_cases h0 : s24 = 0#u32
        · have hs0 : srcU.val / 2 ^ 24 = 0 := by rw [← hs24v, h0]; rfl
          right; right; right; right; right; right; right; left
          unfold v4IsThisNetwork; rw [hsrc_bv]; simpa using hs0
        · have hne0 : (s24 != 0#u32) = true := bne_iff_ne.mpr h0
          rw [hne0, Bool.and_true] at hmay
          cases hac_c : ac with
          | Ours => simp [isOurs, hac_c] at hmay
          | Acquiring =>
            exfalso; rw [hac_c] at hac_eq; revert hac_eq
            split_ifs <;> intro h <;> cases h
          | Broadcast =>
            obtain ⟨_, hbi, _⟩ := hbc.mp hac_c
            rcases hbi with h1 | h2 | ⟨e, he, hp, hd⟩
            · right; right; right; left; unfold v4IsLimitedBroadcast; rw [hdst_bv]; simpa using h1
            · right; right; right; right; left; unfold v4IsThisNetwork; rw [hdst_bv]
              show dstU.bv.toNat / 2 ^ 24 = 0; simp [h2]
            · right; left; rw [hdst_hdr, hdst_inv_u, broadcastTo4_hostOf_iff]; exact Or.inr (Or.inr ⟨e, he, hp, hd⟩)
          | Multicast =>
            obtain ⟨_, hgrp_d, _⟩ := hmc.mp hac_c
            have hmc_d : dstU.val / 2 ^ 28 = 14 := by
              rcases hgrp_d with h1 | hmem_g
              · omega
              · exact (hinv.cfgOk.groups4_ok dstU hmem_g).1
            right; right; left; unfold v4IsMulticast; rw [hdst_bv]; simpa using hmc_d
          | Not =>
            have hna : ¬ Addressed4 (hostOf c e4 e6 g4 g6) z.invoking .unicast := fun h => hne_not.mpr h hac_c
            have hvs_f : validSource4 (hostOf c e4 e6 g4 g6) (source4 z.invoking) = false := by
              by_contra hvs
              have hvst : validSource4 (hostOf c e4 e6 g4 g6) (source4 z.invoking) = true :=
                Bool.eq_true_of_not_eq_false hvs
              apply hna
              exact ⟨hdest_inv, hvst, by simp⟩
            have hvs_n : ¬ validSource4 (hostOf c e4 e6 g4 g6) (natBytes 4 srcU.val) = true := by
              rw [← hsrc_inv_u, hvs_f]; simp
            rw [validSource4_hostOf_iff] at hvs_n
            -- `srcU` is multicast, class E, loopback, or broadcast
            by_cases hloop : srcU.val / 2 ^ 24 = 127
            · right; right; right; right; right; right; right; right; left
              unfold v4IsLoopback; rw [hsrc_bv]; simpa using hloop
            · by_cases hmc_s : srcU.val / 2 ^ 28 = 14
              · right; right; right; right; right; right; right; right; right; right; right; left
                unfold v4IsMulticast; rw [hsrc_bv]; simpa using hmc_s
              · by_cases hlim_s : srcU = core.num.U32.MAX
                · right; right; right; right; right; right; right; right; right; right; left
                  unfold v4IsLimitedBroadcast; rw [hsrc_bv]
                  have hv := congrArg UScalar.val hlim_s
                  simpa [core.num.U32.MAX, U32.rMax] using hv
                · by_cases hce_s : 15 ≤ srcU.val / 2 ^ 28
                  · right; right; right; right; right; right; right; right; right; right; right; right
                    unfold v4IsClassE; rw [hsrc_bv]
                    have hlt32 := u32_lt srcU
                    refine ⟨by change srcU.val / 2 ^ 28 = 15; omega, fun hlim =>
                      hlim_s (UScalar.eq_of_val_eq (by unfold v4IsLimitedBroadcast at hlim; simpa [core.num.U32.MAX, U32.rMax] using hlim))⟩
                  · right; right; right; right; right; right; right; right; right; left
                    dsimp only
                    rw [hsrc_bv, show srcU.bv.toNat = srcU.val from rfl, broadcast4_hostOf_iff]
                    by_contra hnb
                    apply hvs_n
                    rintro (hge14 | h127 | hbc)
                    · omega
                    · omega
                    · exact hnb hbc
      exact ⟨s.host, [], {
        run := by rw [hto_prefix, hmay]; rfl,
        step := ⟨r, hmem, hk_v4, hexp, hunf, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hsupp⟩))⟩, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]⟩,
        inv := hinv_silent,
        limit := rfl,
        now_kept := rfl,
        want_wake := rfl,
        icmp_count := rfl,
        icmp_len := by omega,
        owe_size := fun _ h => by cases h }⟩
    · -- `may_report4` returned `true`! So `ac = .Ours`, `srcU / 2^24 ≠ 0`, `IsLocal4 e4 dstU`!
      have hmay_t : (isOurs && (s24 != 0#u32)) = true :=
        Bool.eq_true_of_not_eq_false hmay
      have hac_ours : ac = .Ours := by cases ac <;> simp [isOurs] at hmay_t ⊢
      have hs24_nz : srcU.val / 2 ^ 24 ≠ 0 := by
        have hio : isOurs = true := by simp [isOurs, hac_ours]
        rw [hio] at hmay_t; simp only [Bool.true_and, bne_iff_ne] at hmay_t
        intro e; apply hmay_t; exact UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl)
      obtain ⟨haddr_z, hloc_d, _⟩ := hours.mp hac_ours
      -- Helper for the `source_for_error4` + `v4.send` tail shared by both `protocol ≠ 1` and `protocol = 1 ∧ ¬ is_icmp_error`:
      have hsend_tail :
          (∀ hsupp_not : ¬ Icmp4ErrorSuppressed false
              (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩,
            True) →
          (v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
            icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false) →
          ∃ h' owe,
            (do
              let from_ ← v4.source_for_error4 mem s.host dstU srcU
              v4.send mem s.host (from_, srcU) (fictionet_proto_ip.icmp.Message.V4TimeExceeded 1#u8) quote) = ok h' ∧
            Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm4 t k owe)
              { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) } ∧
            IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
            h'.limit = s.host.limit ∧ h'.now = s.host.now ∧ h'.want_wake = s.host.want_wake ∧
            h'.icmp.count = s.host.icmp.count ∧ h'.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
            (∀ f ∈ owe, f.bytes.length ≤ 1280) := by
        intro _ hno_icmp_err
        obtain ⟨from_, hfrom, hloc_f, hnone_all⟩ :=
          v4_source_for_error4_spec mem c e4 s.host hinv.cfgEq hinv.defaults.2.1 s4 hs4 hs4le hs4eq dstU srcU hloc_d
        have hq_v4 : v4Version (wire quote.val) = 4 := by
          rw [hquote_w_8]; unfold v4Version byteAt
          simp [List.getElem?_take, show 0 < v4HeaderLen z.invoking + 8 by omega]; exact htrust.2.1
        have hq_ihl : v4Ihl (wire quote.val) ≥ 5 := by
          rw [hquote_w_8]; unfold v4Ihl byteAt
          simp [List.getElem?_take, show 0 < v4HeaderLen z.invoking + 8 by omega]; exact htrust.2.2.1
        have hq_hl : (wire quote.val).length ≥ v4HeaderLen (wire quote.val) := by
          have hi : v4Ihl (wire quote.val) = v4Ihl z.invoking := by
            rw [hquote_w_8]; unfold v4Ihl byteAt
            simp [List.getElem?_take, show 0 < v4HeaderLen z.invoking + 8 by omega]
          unfold v4HeaderLen; rw [hi, wire_length]
          show quote.length ≥ v4Ihl z.invoking * 4
          rw [hquote_l, htot_val]
          have hhl_sl : sl.head.val = v4HeaderLen z.invoking := hhl_inv.symm
          unfold v4HeaderLen at hhl_sl; omega
        obtain ⟨h', hsendp⟩ :=
          v4_send_spec mem c e4 e6 g4 g6 s q hinv from_ srcU (.V4TimeExceeded 1#u8) quote
            (.timeExceeded 1 (wire quote.val)) ⟨rfl, rfl⟩
            ⟨by rw [wire_length]; exact hquote_len.1, hq_v4, hq_ihl, hq_hl⟩ (by omega)
        have hsend := hsendp.run
        have hlim' := hsendp.limit
        have hnow' := hsendp.now
        have hww' := hsendp.want_wake
        have hcnt' := hsendp.icmp_count
        have hres := hsendp.outcome
        have htail_run :
            (do
              let f0 ← v4.source_for_error4 mem s.host dstU srcU
              v4.send mem s.host (f0, srcU) (fictionet_proto_ip.icmp.Message.V4TimeExceeded 1#u8) quote) = ok h' := by
          rw [hfrom, bind_ok, hsend]
        have hmtu := hostOf_mtu4_ge_576 hinv.cfgOk
        rcases hres with ⟨hfail, hinv'⟩ |
          ⟨nh, f, out, _, hhop_s, _, hcar, hwh_o, _, htos_o, _, _, _, _, _, httl_o, hpr_o,
           hsrc_o, hdst_o, _, hx_o, _, hflen, _, _, hinv'⟩
        · by_cases hfull0 : s.host.icmp.len.val = s.host.icmp.count.val
          · -- The reply ring is full: nothing is queued, the deadline still ends the slot.
            have hlen_o : q.owed.length = s.host.icmp.len.val := hinv.owed.2.2.2.2.2.1
            have hring : q.ring ≤ q.owed.length := by
              rw [hinv.frozen.2.1, hlen_o]; omega
            have hlen_eq : h'.icmp.len.val = s.host.icmp.len.val := by
              have h1 := hinv'.owed.2.2.2.2.2.1; have h2 := hinv.owed.2.2.2.2.2.1
              simp only [State.owe, Option.toList_none, List.append_nil] at h1; omega
            refine ⟨h', [], htail_run,
              ⟨r, hmem, hk_v4, hexp, hunf, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hring))⟩,
                by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]⟩,
              by have : { q with owed := q.owed ++ [] } = q := by cases q; simp
                 rw [this]; exact hinv',
              hlim', hnow', hww', hcnt', by omega, fun _ h => by cases h⟩
          have hhop_none : hop4For c e4 (redirOf s.host) from_ srcU 0#u8 = none := by
            rcases hfail with hbig | hnone | hfull
            · omega
            · exact hnone
            · exact absurd hfull hfull0
          have hno_fh_all : ∀ out x, Icmp4ErrorResponse (errorContext4 (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6).upper4)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
                broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩
              .reassemblyTimeout out x → ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (key4Datagram out) hop := by
            intro out x herr
            have hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true := herr.2.2.2.2.1
            let hsrc_u : U32 := UScalar.ofNat out.header.src.toNat (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
            obtain ⟨e_src, he_mem, he_addr⟩ := (local4_hostOf_iff c e4 e6 g4 g6 hsrc_u).mp (by simpa [hsrc_u] using hown)
            have hdst_o : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) := herr.2.2.2.2.2.2.2.2.2.1
            have hk_eq : key4Datagram out = ⟨false, natBytes 4 e_src.address.val, natBytes 4 srcU.val, out.header.tos.toNat⟩ := by
              unfold key4Datagram; rw [he_addr, hdst_o, hsrc_bv]; simp [hsrc_u]
            rw [hk_eq]
            exact no_firstHop4_any_tos c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths e_src.address srcU 0#u8
              (hnone_all hhop_none e_src he_mem) out.header.tos.toNat
          have hlen_eq : h'.icmp.len.val = s.host.icmp.len.val := by
            have h1 := hinv'.owed.2.2.2.2.2.1; have h2 := hinv.owed.2.2.2.2.2.1
            simp only [State.owe, Option.toList_none, List.append_nil] at h1; omega
          refine ⟨h', [], htail_run,
            ⟨r, hmem, hk_v4, hexp, hunf, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr hno_fh_all)⟩))⟩, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]⟩,
            by have : { q with owed := q.owed ++ [] } = q := by cases q; simp
               rw [this]; exact hinv',
            hlim', hnow', hww', hcnt', by omega, fun _ h => by cases h⟩
        · -- Frame `f` queued!
          obtain ⟨hnb_f, hlt14_f, hne0_f, hne127_f⟩ := local4_facts c e4 e6 g4 g6 hinv.cfgOk from_ hloc_f
          obtain ⟨hnb_d, hlt14_d, hne0_d, _⟩ := local4_facts c e4 e6 g4 g6 hinv.cfgOk dstU hloc_d
          have hvs_src : srcU.val / 2 ^ 28 < 14 ∧ srcU.val / 2 ^ 24 ≠ 127 ∧
              srcU ≠ core.num.U32.MAX ∧ ¬ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = srcU.val := by
            have hv := haddr_z.2.1
            rw [hsrc_inv_u, validSource4_hostOf_iff] at hv
            refine ⟨by omega, by omega, fun e => ?_, fun h => hv (Or.inr (Or.inr h))⟩
            have hv2 := congrArg UScalar.val e
            have hmax32 : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
            rw [hmax32] at hv2
            exact hv (Or.inl (by omega))
          have hnsupp : ¬ Icmp4ErrorSuppressed false
              (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
                broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
            intro hs
            rcases hs with hforb | ⟨hrot, _⟩
            · rcases hforb with ⟨hp1z, hlenz, herrz⟩ | hbc_d | hmc_d | hlim_d | h0_d | hlb | hfo_ne |
                h0_s | h127_s | hbc_s | hlim_s | hmc_s | hce_s
              · rw [hno_icmp_err hp1z hlenz] at herrz; cases herrz
              · rw [hdst_hdr, hdst_inv_u, broadcastTo4_hostOf_iff] at hbc_d; exact hnb_d hbc_d
              · unfold v4IsMulticast at hmc_d; rw [hdst_bv] at hmc_d; change dstU.val / 2 ^ 28 = 14 at hmc_d; omega
              · unfold v4IsLimitedBroadcast at hlim_d; rw [hdst_bv] at hlim_d; exact hnb_d (Or.inl (by simpa using hlim_d))
              · unfold v4IsThisNetwork at h0_d; rw [hdst_bv] at h0_d; change dstU.val / 2 ^ 24 = 0 at h0_d; omega
              · simp only [hlg_f, Bool.false_eq_true, ↓reduceIte] at hlb; cases hlb
              · exact hfo_ne hfo0
              · unfold v4IsThisNetwork at h0_s; rw [hsrc_bv] at h0_s; exact hs24_nz h0_s
              · unfold v4IsLoopback at h127_s; rw [hsrc_bv] at h127_s; exact hvs_src.2.1 h127_s
              · rw [hsrc_bv, show srcU.bv.toNat = srcU.val from rfl, broadcast4_hostOf_iff] at hbc_s; exact hvs_src.2.2.2 hbc_s
              · unfold v4IsLimitedBroadcast at hlim_s; rw [hsrc_bv] at hlim_s
                exact hvs_src.2.2.1 (UScalar.eq_of_val_eq (by simpa [core.num.U32.MAX, U32.rMax] using hlim_s))
              · unfold v4IsMulticast at hmc_s; rw [hsrc_bv] at hmc_s; change srcU.val / 2 ^ 28 = 14 at hmc_s; omega
              · unfold v4IsClassE at hce_s; rw [hsrc_bv] at hce_s; have h15 : srcU.val / 2 ^ 28 = 15 := hce_s.1; omega
            · cases hrot
          have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (BitVec.ofNat 32 (v4Dst z.invoking)) := by
            rw [hdst_bv]
            show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 dstU.val) = true
            rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1))
          have hown_f : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
            rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 from_.val) = true
            rw [local4_hostOf_iff]; exact hloc_f
          have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out := by
            refine ⟨by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega,
              Or.inl ⟨hown_f,
                by unfold v4IsThisNetwork; rw [hsrc_o]; exact hne0_f,
                by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_f (Or.inl (by simpa using e)),
                by rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 from_.val) = true
                   rw [broadcast4_hostOf_iff]; intro h1; exact hnb_f (Or.inr (Or.inr h1)),
                by unfold v4IsMulticast; rw [hsrc_o]; change ¬ from_.val / 2 ^ 28 = 14; omega⟩,
              by unfold v4IsThisNetwork; rw [hdst_o]; exact hs24_nz,
              fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; exact hne127_f,
                by unfold v4IsLoopback; rw [hdst_o]; exact hvs_src.2.1⟩,
              fun h => by cases h⟩
          have hq_spec : Icmp4Quote z.invoking (wire quote.val) := by
            rw [hquote_w_8]; exact ⟨List.take_prefix _ _, by simp⟩
          have herr_resp : Icmp4ErrorResponse (errorContext4 (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6).upper4)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
                broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩
              .reassemblyTimeout out (.timeExceeded 1 (wire quote.val)) :=
            ⟨Or.inl htrust, (fun h _ => by cases h), hnsupp, hndir_dst, hown_f, hmay_send,
              hwh_o, ⟨f.bytes, hcar.1⟩, hpr_o, by rw [hdst_o, hsrc_bv], hx_o,
              ⟨hfo0, hmf1, wire quote.val, rfl⟩, hq_spec⟩
          have hcar_rep : Carries4Reply (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out))) out [f] := by
            left; refine ⟨f, rfl, hcar, ?_⟩
            rw [sendLimit_hostOf]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            omega
          have hlen_eq : h'.icmp.len.val = s.host.icmp.len.val + 1 := by
            have h1 := hinv'.owed.2.2.2.2.2.1; have h2 := hinv.owed.2.2.2.2.2.1
            simp only [State.owe, Option.toList_some, List.length_append, List.length_singleton] at h1
            omega
          refine ⟨h', [f], htail_run,
            ⟨r, hmem, hk_v4, hexp, hunf, Or.inr ⟨by simp, z, out, .timeExceeded 1 (wire quote.val), hz, hr_nab, hcar_rep, herr_resp⟩, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]⟩,
            by simpa [State.owe] using hinv',
            hlim', hnow', hww', hcnt', by omega,
            fun x hx => by simp only [List.mem_singleton] at hx; subst hx; have := hquote_len.2; omega⟩
      have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
      by_cases hp1 : sl.key.protocol = 1#u8
      · obtain ⟨s6, hs6, hs6v, hs6l⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := sl.head } quote
            (by show sl.head.val ≤ quote.length; rw [hquote_l, htot_val]; omega))
        dsimp only at hs6v hs6l
        let b2 : Bool := decide (0 < s6.length ∧
          (byteAt (wire s6.val) 0 = 3 ∨ byteAt (wire s6.val) 0 = 4 ∨
           byteAt (wire s6.val) 0 = 5 ∨ byteAt (wire s6.val) 0 = 11 ∨
           byteAt (wire s6.val) 0 = 12))
        have hb2 : v4.is_icmp_error s6 = ok b2 := v4_is_icmp_error_spec s6
        have hb2_iff : b2 = true ↔ 0 < s6.length ∧ icmp4IsErrorType (byteAt (wire s6.val) 0) = true := by
          simp only [b2, decide_eq_true_eq, icmp4IsErrorType]
        have hs6_w : wire s6.val = (z.invoking.drop sl.head.val).take (min sl.zero.val 8) := by
          rw [hs6v, wire_drop, hquote_w, List.drop_take]
          congr 1; omega
        have hhl_sl : sl.head.val = v4HeaderLen z.invoking := hhl_inv.symm
        cases hb2_eq : b2 with
        | true =>
          rw [hb2_eq] at hb2
          obtain ⟨hs6_pos, hs6_err⟩ := hb2_iff.mp hb2_eq
          have hlen_gt : z.invoking.length > v4HeaderLen z.invoking := by
            have : (wire s6.val).length = s6.length := wire_length s6.val
            rw [hs6_w, List.length_take, List.length_drop, hinv_len'] at this
            omega
          have hb_at : byteAt z.invoking (v4HeaderLen z.invoking) = byteAt (wire s6.val) 0 := by
            rw [hs6_w, ← hhl_sl]; unfold byteAt
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
          have hsupp : Icmp4ErrorSuppressed false
              (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
              ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
                broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
            left; left; refine ⟨by rw [hpr_inv, hp1]; rfl, hlen_gt, by rw [hb_at]; exact hs6_err⟩
          exact ⟨s.host, [], {
            run := by rw [hto_prefix, hmay_t]; simp only [core.slice.index.Slice.index, ↓reduceIte, hicmp_n, hp1, hs6, hb2, bind_ok],
            step := ⟨r, hmem, hk_v4, hexp, hunf, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hsupp⟩))⟩, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]⟩,
            inv := hinv_silent,
            limit := rfl,
            now_kept := rfl,
            want_wake := rfl,
            icmp_count := rfl,
            icmp_len := by omega,
            owe_size := fun _ h => by cases h }⟩
        | false =>
          rw [hb2_eq] at hb2
          have hno_err : v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
              icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false := by
            intro _ hgt
            have hs6_pos : 0 < s6.length := by
              rw [hs6l, hquote_l, htot_val]; rw [← hhl_sl, hinv_len'] at hgt; omega
            have hb_at : byteAt z.invoking (v4HeaderLen z.invoking) = byteAt (wire s6.val) 0 := by
              rw [hs6_w, ← hhl_sl]; unfold byteAt
              rw [List.getElem?_take_of_lt (by rw [← hhl_sl, hinv_len'] at hgt; omega), List.getElem?_drop, Nat.add_zero]
            rw [hb_at]
            by_contra he
            have het : icmp4IsErrorType (byteAt (wire s6.val) 0) = true := Bool.eq_true_of_not_eq_false he
            have hbt := hb2_iff.mpr ⟨hs6_pos, het⟩; rw [hb2_eq] at hbt; cases hbt
          obtain ⟨h', owe, htail, hstep, hinv', hlim', hnow', hww', hcnt', hlen', hsz'⟩ := hsend_tail (fun _ => trivial) hno_err
          exact ⟨h', owe, {
            run := by rw [hto_prefix, hmay_t]; simp only [core.slice.index.Slice.index, ↓reduceIte, hicmp_n, hp1, hs6, hb2, Bool.false_eq_true, bind_ok, htail],
            step := hstep,
            inv := hinv',
            limit := hlim',
            now_kept := hnow',
            want_wake := hww',
            icmp_count := hcnt',
            icmp_len := hlen',
            owe_size := hsz' }⟩
      · have hno_err : v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
            icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false := by
          intro hp1v _; exfalso; apply hp1; exact UScalar.eq_of_val_eq (by rw [← hpr_inv, hp1v]; rfl)
        obtain ⟨h', owe, htail, hstep, hinv', hlim', hnow', hww', hcnt', hlen', hsz'⟩ := hsend_tail (fun _ => trivial) hno_err
        exact ⟨h', owe, {
          run := by rw [hto_prefix, hmay_t]; simp only [↓reduceIte, hicmp_n, hp1, htail],
          step := hstep,
          inv := hinv',
          limit := hlim',
          now_kept := hnow',
          want_wake := hww',
          icmp_count := hcnt',
          icmp_len := hlen',
          owe_size := hsz' }⟩

/-- What `v4.slot_for` finds for `key` at `now`: the slot `idx` (`r.count` when there is none)
and the reassembly `r'` after it. -/
structure SlotFor4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now : U64) (timeout_ms : U64)
    (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.slot_for mem r key now timeout_ms = ok (idx, r')
  idx_le : idx.val ≤ r.count.val
  count : r'.count = r.count
  data_max : r'.data_max = r.data_max
  holding : r'.holding = r.holding
  /-- No slot: the reassembly is kept, and `key` is abandoned or every slot is in use. -/
  no_slot : idx = r.count → r' = r ∧
      ((∃ q, (keyOf key, q) ∈ qr ∧ q.abandoned = true) ∨
       ((∀ q, (keyOf key, q) ∉ qr) ∧ r.count.val ≤ qr.length))
  /-- A slot: the reassembly of `key`, kept or new, is gathered there. -/
  slot : idx.val < r.count.val →
      ∃ qr', ReasmInv mem cfg r' qr' ∧
        ((qr' = qr ∧ ∃ q, (keyOf key, q) ∈ qr ∧ q.abandoned = false) ∨
         ((∀ q, (keyOf key, q) ∉ qr) ∧
          qr' = qr ++ [(keyOf key,
            { first := now.val, fragments := [], last := none, zero := none, abandoned := false })])) ∧
        ∀ ss bs,
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs →
          ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly),
            (ss.val[idx.val]'h).phase = .Gathering ∧
            (ss.val[idx.val]'h).key = key ∧
            (keyOf key, q) ∈ qr' ∧
            SlotMatches cfg r'.data_max.val bs idx.val (ss.val[idx.val]'h) (keyOf key) q

/-- Specification of `v4.slot_for` under `ReasmInv`. -/
theorem v4_slot_for_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now : U64) (timeout_ms : U64)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key)
    (hhold : r.holding = r.count) (hdm_pos : 0 < r.data_max.val)
    (hto : timeout cfg (keyOf key) = timeout_ms.val) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
      SlotFor4Post mem cfg r qr key now timeout_ms idx r' := by
  obtain ⟨ss, bs, found, hfind_post⟩ :=
    reasm_find_spec mem cfg r qr key hinv hcanon
  have hss := hfind_post.slots_ref
  have hbs := hfind_post.memory_ref
  have hfind := hfind_post.ok_eq
  have hle := hfind_post.le_count
  have hfound := hfind_post.found
  have hmiss := hfind_post.missing
  by_cases hlt : found < r.count
  · have hltv : found.val < r.count.val := by scalar_tac
    obtain ⟨hvl, q0, hact, hkeq, hmem, hm⟩ := hfound hltv
    obtain ⟨sl, hsl, hslv⟩ := ok_of_spec (Slice.index_usize_spec ss found (by simpa [Slice.length] using hvl))
    have hsl_eq : sl = ss.val[found.val]'hvl := hslv
    cases hph : sl.phase with
    | Free =>
      rw [← hsl_eq, hph] at hact; cases hact
    | Held =>
      rw [← hsl_eq, hph] at hact; cases hact
    | Abandoned =>
      have hab : q0.abandoned = true := by
        rcases hm.phaseMatch with ⟨hg, _⟩ | ⟨_, hab⟩
        · rw [← hsl_eq, hph] at hg; cases hg
        · exact hab
      refine ⟨r.count, r, {
        run := ?_,
        idx_le := le_refl _,
        count := rfl,
        data_max := rfl,
        holding := rfl,
        no_slot := fun _ => ⟨rfl, Or.inl ⟨q0, hmem, hab⟩⟩,
        slot := fun h => by omega }⟩
      unfold v4.slot_for; rw [hfind, bind_ok]
      simp only [hlt, ↓reduceIte, hss, hsl, bind_ok, hph]
    | Gathering =>
      have hnab : q0.abandoned = false := by
        rcases hm.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
        · exact hab
        · rw [← hsl_eq, hph] at hab; cases hab
      refine ⟨found, r, {
        run := ?_,
        idx_le := hle,
        count := rfl,
        data_max := rfl,
        holding := rfl,
        no_slot := fun heq => absurd (heq ▸ hltv) (Nat.lt_irrefl _),
        slot := fun _ => ?_ }⟩
      · unfold v4.slot_for; rw [hfind, bind_ok]
        simp only [hlt, ↓reduceIte, hss, hsl, bind_ok, hph, Bool.false_eq_true]
      · refine ⟨qr, hinv, Or.inl ⟨rfl, q0, hmem, hnab⟩, ?_⟩
        intro ss' bs' hss' hbs'
        rw [hss, Result.ok.injEq] at hss'; subst hss'
        rw [hbs, Result.ok.injEq] at hbs'; subst hbs'
        exact ⟨hvl, q0, by rw [← hsl_eq]; exact hph, hkeq, hmem, hm⟩
  · have hnotlt : ¬ found.val < r.count.val := fun h => hlt (by scalar_tac)
    have heq_cnt : found = r.count := UScalar.eq_of_val_eq (by omega)
    have hfresh := hmiss heq_cnt
    let dl := core.num.U64.saturating_add now timeout_ms
    obtain ⟨idx, r', hopen_post⟩ :=
      reasm_open_spec mem cfg r qr key now timeout_ms hinv hcanon hfresh hto.symm
    have hopen := hopen_post.ok_eq
    have hle' := hopen_post.le_count
    have hcnt' := hopen_post.count_eq
    have hdm' := hopen_post.data_max_eq
    have hhold' := hopen_post.holding_eq
    have hfull := hopen_post.on_full
    have hopen_inv := hopen_post.on_open
    refine ⟨idx, r', {
      run := ?_,
      idx_le := hle',
      count := hcnt',
      data_max := hdm',
      holding := hhold',
      no_slot := fun heq => ⟨(hfull heq).1,
        Or.inr ⟨hfresh, reasm_all_used_le mem cfg r qr hinv hhold ((hfull heq).2 hdm_pos)⟩⟩,
      slot := fun hlt' => ?_ }⟩
    · unfold v4.slot_for; rw [hfind, bind_ok]
      simp only [hlt, ↓reduceIte, lift, bind_ok]; exact hopen
    · obtain ⟨_, hinv'⟩ := hopen_inv hlt'
      let qr' := qr ++ [(keyOf key, { first := now.val, fragments := [], last := none, zero := none, abandoned := false })]
      refine ⟨qr', hinv', Or.inr ⟨hfresh, rfl⟩, ?_⟩
      intro ss' bs' hss' hbs'
      obtain ⟨_, hact_qr', hqr_act'⟩ := hinv'.matchSlices ss' bs' hss' hbs'
      obtain ⟨j, hj_lt, hj_vl, hj_act, hj_m⟩ :=
        hqr_act' (keyOf key) { first := now.val, fragments := [], last := none, zero := none, abandoned := false }
          (List.mem_append_right _ List.mem_cons_self)
      have hj_eq : j = idx.val := by
        -- Only `idx` can have key `key` in `r'` because `idx` was opened with `key`!
        obtain ⟨ss0, bs0, hsl0⟩ := hinv'.wf.memSlices
        have hss0 := hsl0.slots_ref
        have hbs0 := hsl0.memory_ref
        have hcnt0 := hsl0.count_le
        have huniq0 := hsl0.keys_distinct
        rw [hss', Result.ok.injEq] at hss0; subst hss0
        rw [hbs', Result.ok.injEq] at hbs0; subst hbs0
        -- Check `ss'.val[idx.val]` has key `key` via `reasm_open_wf_spec` or `keyOf_inj`!
        have hkj : (ss'.val[j]'hj_vl).key = key := keyOf_inj hj_m.keyCanon hcanon hj_m.keyEq.symm
        by_contra hne
        -- If `j ≠ idx.val`, then in `r'`, `ss'.val[j]` is active with key `key`, which is impossible if `ss'.val[idx.val]` also has key `key`!
        -- Actually we already have `j` matching `(keyOf key, ...)`, wait: we need `idx.val` itself!
        -- Get `ss'.val[idx.val]` from `reasm_open_wf_spec`:
        obtain ⟨idx2, r2, hopen_post⟩ :=
          reasm_open_wf_spec mem r key now timeout_ms dl rfl hinv.wf hcanon (fun ss1 hss1 j1 hj1 hjl1 hact1 heq1 => by
            rw [hss, Result.ok.injEq] at hss1; subst hss1
            obtain ⟨_, hact_qr0, _⟩ := hinv.matchSlices ss bs hss hbs
            obtain ⟨q1, hm1, _⟩ := hact_qr0 j1 hj1 hjl1 hact1
            rw [heq1] at hm1; exact hfresh q1 hm1)
        have hopen2 := hopen_post.ok_eq
        have hroom2 := hopen_post.on_open
        rw [hopen, Result.ok.injEq, Prod.mk.injEq] at hopen2
        obtain ⟨rfl, rfl⟩ := hopen2
        obtain ⟨_, _, hss_eq⟩ := hroom2 hlt'
        obtain ⟨⟨hidx_vl, _⟩, hss'_len, hss'_val⟩ := hss_eq ss ss' hss hss'
        have hidx_vl' : idx.val < ss'.val.length := by rw [← Slice.length, hss'_len]; simpa [Slice.length] using hidx_vl
        have hget_idx : ss'.val[idx.val]'hidx_vl' =
            { phase := .Gathering, key := key, deadline := dl, first := now, timeout_ms := timeout_ms,
              head := 0#usize, zero := 0#usize,
              total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
              cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
              zero_quote := Array.repeat 8#usize 0#u8 } := by
          have := congrArg (fun l => l[idx.val]?) hss'_val
          rw [List.getElem?_eq_getElem hidx_vl', List.getElem?_set_self (by omega)] at this
          exact Option.some.inj this
        have hidx_act : (ss'.val[idx.val]'hidx_vl').phase.isActive = true := by rw [hget_idx]; rfl
        have hidx_key : (ss'.val[idx.val]'hidx_vl').key = key := by rw [hget_idx]
        exact huniq0 j idx.val hj_lt (by rw [hcnt']; exact hlt') hne hj_act hidx_act (hkj.trans hidx_key.symm)
      subst hj_eq
      have hj_ph : (ss'.val[idx.val]'hj_vl).phase = .Gathering := by
        rcases hj_m.phaseMatch with ⟨hg, _⟩ | ⟨_, hab⟩
        · exact hg
        · cases hab
      exact ⟨hj_vl, _, hj_ph, keyOf_inj hj_m.keyCanon hcanon hj_m.keyEq.symm,
        List.mem_append_right _ List.mem_cons_self, hj_m⟩

end IpLayerV4
