import StackProofs.Top.Glue.PollNativeOrderedExpireSpec
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHop

/-! Shared native `v4.timed_out` ordered witness across all `68..65535` device
MTUs (`native_v4_timed_out_ordered`) and its `≥ 576` evolved specialization
(`evolved_v4_timed_out_ordered`), both with zero `Routes4NoBcastTie`. Consumed
by all three native IPv4 expiry call sites (prepare, evolved, and low-MTU
fragment expiry). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeOrderedTimedOut

variable {R MB : Usize}

private theorem ord_to_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

private theorem no_orderedExpire4ReplyOk_of_suppressed
    {c₀ : Config} {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {paths : HostPaths} {now : Nat} {z : Zero}
    (hsupp : Icmp4ErrorSuppressed false (fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 cfg (destination4 z.header)⟩) :
    ¬ ∃ fs, OrderedExpire4ReplyOk c₀ cfg r4 r6 paths now z fs := by
  rintro ⟨fs, _, out, x, herr, _, _⟩
  exact herr.fields.not_suppressed hsupp

private theorem key4_of_carries4_ord {dg : Ipv4Datagram} {f : StackBoundary.Frame}
    (hcar : Carries4 dg f) :
    Whole.key4 f.bytes = Whole.key4Datagram dg :=
  key4_of_carries4 hcar

private theorem no_orderedExpire4ReplyOk_of_all_none_direct
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hPaths : PathsInv c (redirOf s.host) q.paths)
    (hRedirUsable : RedirUsable e4 c (redirOf s.host))
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {eff : U64} {srcU : U32} {z : Host.Zero} {selected : Option U32}
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv)
    (hord : OrderedRoute4Match r4 srcU.bv eff.val selected)
    (hall_none : ∀ e ∈ e4, hop4WithStatic c e4 (redirOf s.host) selected e.address srcU 0#u8 = none) :
    ¬ ∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths eff.val z fs := by
  rintro ⟨fs, hne, out, x, herr, hcar, hfw⟩
  obtain ⟨f0, hf0_mem⟩ := List.exists_mem_of_ne_nil fs hne
  have hf0_fh := (hfw f0 hf0_mem).2.2
  have hf0_tos := (hfw f0 hf0_mem).2.1
  have hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true :=
    herr.fields.src_own
  let hsrc_u : U32 := UScalar.ofNat out.header.src.toNat
    (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
  obtain ⟨e_src, he_mem, he_addr⟩ := (local4_hostOf_iff c e4 e6 g4 g6 hsrc_u).mp (by simpa [hsrc_u] using hown)
  have hdst_o : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) := herr.fields.dst_eq
  have hkey_f0 : Whole.key4 f0.bytes = ⟨false, natBytes 4 e_src.address.val, natBytes 4 srcU.val, 0⟩ := by
    have hcar0 : ∃ d, Carries4 d f0 ∧ d.header.src = out.header.src ∧ d.header.dst = out.header.dst := by
      rcases hcar with ⟨f1, rfl, hc1, _⟩ | ⟨_, dgs, hfrag, hlen, hzip⟩
      · simp only [List.mem_singleton] at hf0_mem; subst hf0_mem; exact ⟨out, hc1, rfl, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf0_mem
        have hjl : j < dgs.length := by omega
        have hmem_zip : (dgs[j]'hjl, fs[j]'hj) ∈ dgs.zip fs := by
          have hzlen : j < (dgs.zip fs).length := by simp [List.length_zip, hlen]; omega
          rw [← List.getElem_zip (l := dgs) (l' := fs) (i := j) (h := hzlen)]
          exact List.getElem_mem hzlen
        have hcf := (hzip _ hmem_zip).1
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsrc_f, hdst_f, _⟩ :=
          hfrag.2.2.2.2.2 j (dgs[j]'hjl) (List.getElem?_eq_getElem hjl)
        exact ⟨dgs[j]'hjl, hcf, hsrc_f, hdst_f⟩
    obtain ⟨d0, hd0_car, hd0_src, hd0_dst⟩ := hcar0
    rw [key4_of_carries4 hd0_car]; unfold Whole.key4Datagram
    have htos_d : d0.header.tos.toNat = 0 := by rw [← hd0_car.2, hf0_tos]
    rw [hd0_src, hd0_dst, htos_d, he_addr, hdst_o, hsrc_bv]; simp [hsrc_u]
  rw [hkey_f0] at hf0_fh
  exact not_orderedFirstHopWithStatic_of_orderedHop4_none hPaths hRedirUsable noStale
    hord (hall_none e_src he_mem) ⟨f0.nextHop, hf0_fh⟩

private theorem owes_tail_nextHop_eq
    {q : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    {fs : List StackBoundary.Frame} {f₁ f₂ : StackBoundary.Frame}
    (h1 : Owes (ipMem R MB) q (fs ++ [f₁])) (h2 : Owes (ipMem R MB) q (fs ++ [f₂])) :
    f₁.nextHop = f₂.nextHop := by
  obtain ⟨ms1, bs1, hsl1⟩ := h1.slices
  obtain ⟨ms2, bs2, hsl2⟩ := h2.slices
  have hms : ms1 = ms2 := Result.ok_injective (hsl1.queue_ref.symm.trans hsl2.queue_ref)
  subst hms
  obtain ⟨m1, hm1, _, hf1⟩ := hsl1.slots fs.length (by simp)
  obtain ⟨m2, hm2, _, hf2⟩ := hsl2.slots fs.length (by simp)
  have hm : m1 = m2 := Option.some.inj (hm1.symm.trans hm2)
  subst hm
  have h1' : f₁.nextHop = addrOf m1.hop := by
    have := congrArg StackBoundary.Frame.nextHop hf1
    simpa [frameAt] using this
  have h2' : f₂.nextHop = addrOf m1.hop := by
    have := congrArg StackBoundary.Frame.nextHop hf2
    simpa [frameAt] using this
  exact h1'.trans h2'.symm

/-- Shared native `v4.timed_out` ordered witness across all `68..65535` device
MTUs on `IpNativeEvolvedInv`, requiring only `r4 = [] ∨ NoStaleRoute4` (zero
`Routes4NoBcastTie`). -/
theorem native_v4_timed_out_ordered
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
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
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r) :
    ∃ h' owe, NativeOrderedTimedOutPost c₀ c e4 e6 r4 r6 g4 g6 s q atIdx now r h' owe := by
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
  have mkQuiet : ∀ (hrun : v4.timed_out mem s.host s.reasm atIdx now = ok s.host)
      (hrep : r.zero = none ∨ r.abandoned = true ∨ q.ring ≤ q.owed.length ∨
        ∃ z', r.zero = some z' ∧ ((hostOf c e4 e6 g4 g6).local4 (destination4 z'.header) = false ∨
          ((hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z'.invoking) = true) ∨
          Expire4NativeSilence c₀ z' ∨
          ¬ ∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z' fs)),
      ∃ h' owe, NativeOrderedTimedOutPost c₀ c e4 e6 r4 r6 g4 g6 s q atIdx now r h' owe := fun hrun hrep =>
    ⟨s.host, [], {
      run := hrun, now_eq := rfl, want_wake := rfl, ident4_wake := rfl, limit_last := rfl
      last6_eq := rfl, last6_until_eq := rfl, pmtu6_eq := rfl, has_pmtu6_eq := rfl
      path_mtu_entries_eq := rfl, payload_max_eq := rfl, config_eq := rfl, redir_eq := rfl
      icmp_count := rfl, icmp_len := Nat.le_succ _, owe_size := fun _ hf => by cases hf
      inv := hinv_nil, reply := Or.inl ⟨rfl, hrep⟩ }⟩
  cases hcast : sl.cast with
  | Multicast | Broadcast =>
    have hlg_t : z.linkGroup = true := by rw [hlg_eq, hcast]; rfl
    have hsupp : Icmp4ErrorSuppressed false (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
        ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩ := by
      unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
      left; right; right; right; right; right; left; simp only [hlg_t, ↓reduceIte]; rfl
    exact mkQuiet (by unfold v4.timed_out; rw [hslot, bind_ok, hcast]; simp)
      (Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr (no_orderedExpire4ReplyOk_of_suppressed hsupp)))⟩)))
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
      (addressed4_spec mem c1280 e4 e6 g4 g6 hok1280 s.host s4 hs4 hs4le hs4eq
        hinv.groups4Len hinv.groups4Take (by rw [hinv.cfgEq]; exact hinv.anyIpOff)
        (by rw [hinv.cfgEq]) srcU dstU .Unicast)
    have haddr_iff := addressed4_iff_spec c1280 e4 e6 g4 g6 hok1280 z.invoking htrust.1 srcU dstU hsrc_v4 hdst_v4 .Unicast
    rw [← hac_eq] at haddr_iff
    obtain ⟨_, hours1280, _, _⟩ := haddr_iff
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
      refine ord_to_bind hslot ?_; rw [hcast]; refine ord_to_bind (a := (.Unicast, true)) rfl ?_
      simp only [↓reduceIte, hnot_bad_hd, Bool.false_eq_true]
      refine ord_to_bind hunit_post.ok_eq ?_; simp only [hnot_short, ↓reduceIte]
      refine ord_to_bind hqlen_ok (ord_to_bind htot_op (ord_to_bind hs_a (ord_to_bind hs1
        (ord_to_bind hs2 (ord_to_bind hs3 (ord_to_bind hs4_q (ord_to_bind hs5 (ord_to_bind hquote ?_))))))))
      simp only [lift, bind_ok]
      change (do let addr_cast ← v4.Host.addressed4 mem s.host srcU dstU .Unicast; _) = _
      refine ord_to_bind hac (ord_to_bind hmay_eval ?_)
      cases mayReport4Bool ac .Unicast s24 <;> rfl
    have hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hsrc_v4, Nat.mod_eq_of_lt (u32_lt srcU)]; rfl)
    have hdst_bv : BitVec.ofNat 32 (v4Dst z.invoking) = dstU.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hdst_v4, Nat.mod_eq_of_lt (u32_lt dstU)]; rfl)
    by_cases hmay : mayReport4Bool ac .Unicast s24 = false
    · by_cases hloc_cur : (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = false
      · exact mkQuiet (by rw [hprefix, hmay]; rfl) (Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc_cur⟩)))
      · have hloc_t : (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = true := Bool.eq_true_of_not_eq_false hloc_cur
        have hloc_d : IsLocal4 e4 dstU := by rw [hdst_hdr, hdst_inv_u, local4_hostOf_iff] at hloc_t; exact hloc_t
        have hdest_cur : destined4 (hostOf c e4 e6 g4 g6) (destination4 z.invoking) = true := by
          have hne127 := (local4_facts c1280 e4 e6 g4 g6 hok1280 dstU hloc_d).2.2.2
          have hlb_f : loopback4 (destination4 z.header) = false := by
            rw [hdst_hdr, hdst_inv_u]
            exact Bool.eq_false_iff.mpr (fun h => hne127 ((loopback4_natBytes dstU).mp h))
          unfold destined4; rw [← hdst_hdr, hloc_t, hlb_f]; rfl
        by_cases own : (hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true
        · exact mkQuiet (by rw [hprefix, hmay]; rfl) (Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl own)⟩)))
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
          exact mkQuiet (by rw [hprefix, hmay]; rfl)
            (Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr (no_orderedExpire4ReplyOk_of_suppressed hsupp)))⟩)))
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
            h'.now = s.host.now ∧ h'.want_wake = s.host.want_wake ∧
            h'.ident4_wake = s.host.ident4_wake ∧ h'.limit.last = s.host.limit.last ∧
            h'.last6 = s.host.last6 ∧ h'.last6_until = s.host.last6_until ∧
            h'.pmtu6 = s.host.pmtu6 ∧ h'.has_pmtu6 = s.host.has_pmtu6 ∧
            h'.path_mtu_entries = s.host.path_mtu_entries ∧ h'.payload_max = s.host.payload_max ∧
            h'.config = s.host.config ∧ redirOf h' = redirOf s.host ∧
            h'.icmp.count = s.host.icmp.count ∧ h'.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
            (∀ f ∈ owe, f.bytes.length ≤ 1280) ∧
            IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
            ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ q.ring ≤ q.owed.length ∨
                ∃ z', r.zero = some z' ∧ ((hostOf c e4 e6 g4 g6).local4 (destination4 z'.header) = false ∨
                  ((hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z'.invoking) = true) ∨
                  Expire4NativeSilence c₀ z' ∨
                  ¬ ∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z' fs))) ∨
             (∃ z', r.zero = some z' ∧ r.abandoned = false ∧ q.owed.length < q.ring ∧
                (hostOf c e4 e6 g4 g6).local4 (destination4 z'.header) = true ∧
                OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z' owe)) := by
        intro hno_icmp_err
        obtain ⟨from_, selected, hfrom, hloc_f, _, hord_sel, hnone_all⟩ :=
          native_v4_source_for_error4_ordered_spec hinv dstU srcU hloc_d
        have hq_u32 : 28 + quote.length ≤ Usize.max := by rw [hquote_l, htot_val]; omega
        obtain ⟨h', owe, hsendp⟩ := native_v4_send_time_exceeded_spec hinv from_ srcU quote hq_ok hq_u32
        obtain ⟨h_ord, owe_ord, hrun_ord, hinv_ord, hout_ord⟩ :=
          native_v4_send_time_exceeded_ordered_outcome hinv from_ srcU quote hq_ok hq_u32
        have hh_eq : h' = h_ord := Result.ok_injective (hsendp.run.symm.trans hrun_ord)
        have hrun_t : (do
            let f0 ← v4.source_for_error4 mem s.host dstU srcU
            v4.send mem s.host (f0, srcU) (.V4TimeExceeded 1#u8) quote) = ok h' := by
          rw [hfrom, bind_ok]; exact hsendp.run
        have howe1280 : ∀ f ∈ owe, f.bytes.length ≤ 1280 := fun f hf => by
          have := hsendp.owe_size f hf; rw [hquote_l, htot_val] at this; omega
        rcases hsendp.outcome with ⟨rfl, hfail⟩ | ⟨nh, f, out, rfl, _, hf_nh, hf_len, hf_tos, hcar, hwh_o, htos_o, httl_o, hpr_o, hsrc_o, hdst_o, henc_o⟩
        · rcases hfail with hbig | hnh_none | hfull
          · have hsil : Expire4NativeSilence c₀ z := by
              unfold Expire4NativeSilence
              have htk_len : (z.invoking.take (v4HeaderLen z.invoking + 8)).length = quote.length := by
                rw [List.length_take, hinv_len, hhl_inv, hquote_l, htot_val, hqlen_val]; omega
              rw [htk_len, ← hmtu0]; exact hbig
            exact ⟨h', [], hrun_t, hsendp.now_eq, hsendp.want_wake_eq, hsendp.ident4_wake_eq,
              by rw [hsendp.limit_eq], hsendp.last6_eq, hsendp.last6_until_eq, hsendp.pmtu6_eq,
              hsendp.has_pmtu6_eq, hsendp.path_mtu_entries_eq, hsendp.payload_max_eq, hsendp.config_eq,
              hsendp.redir_eq, hsendp.icmp_count_eq, hsendp.icmp_len_le, howe1280, hsendp.inv,
              Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inl hsil))⟩))⟩⟩
          · have hRedirUsable : RedirUsable e4 c (redirOf s.host) := fun rs rd rt rg hr => by
              have hset : s.host.redirect4_set = true := by
                unfold redirOf at hr; cases h1 : s.host.redirect4_set with
                | true => rfl | false => simp [h1] at hr
              have hgw : s.host.redirect4_gw = rg := by
                unfold redirOf at hr; simp [hset] at hr; exact hr.2.2.2
              rw [← hgw]; exact hinv.redirGateway hset
            have hno_exp : ¬ ∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z fs :=
              no_orderedExpire4ReplyOk_of_all_none_direct hinv.paths hRedirUsable hns hsrc_bv hord_sel (hnone_all hnh_none)
            exact ⟨h', [], hrun_t, hsendp.now_eq, hsendp.want_wake_eq, hsendp.ident4_wake_eq,
              by rw [hsendp.limit_eq], hsendp.last6_eq, hsendp.last6_until_eq, hsendp.pmtu6_eq,
              hsendp.has_pmtu6_eq, hsendp.path_mtu_entries_eq, hsendp.payload_max_eq, hsendp.config_eq,
              hsendp.redir_eq, hsendp.icmp_count_eq, hsendp.icmp_len_le, howe1280, hsendp.inv,
              Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr hno_exp))⟩))⟩⟩
          · have hring : q.ring ≤ q.owed.length := by rw [hinv.ringFrozen, hinv.owed.frames_len]; omega
            exact ⟨h', [], hrun_t, hsendp.now_eq, hsendp.want_wake_eq, hsendp.ident4_wake_eq,
              by rw [hsendp.limit_eq], hsendp.last6_eq, hsendp.last6_until_eq, hsendp.pmtu6_eq,
              hsendp.has_pmtu6_eq, hsendp.path_mtu_entries_eq, hsendp.payload_max_eq, hsendp.config_eq,
              hsendp.redir_eq, hsendp.icmp_count_eq, hsendp.icmp_len_le, howe1280, hsendp.inv,
              Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hring))⟩⟩
        · have hinc_len : h'.icmp.len.val = s.host.icmp.len.val + 1 := by
            have h1 := hinv.owed.frames_len; have h2 := hsendp.inv.owed.frames_len
            dsimp only at h2; simp only [List.length_append, List.length_singleton] at h2; omega
          have hlt_ring : q.owed.length < q.ring := by
            have h2 := hsendp.inv.owed.frames_len; have h3 := hsendp.inv.owed.len_le; have h4 := hsendp.inv.ringFrozen
            dsimp only at h2 h3 h4; simp only [List.length_append, List.length_singleton] at h2; omega
          have hord_fh : OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val
              ⟨false, natBytes 4 from_.val, natBytes 4 srcU.val, 0⟩ f.nextHop := by
            cases hout_ord with
            | nativeSilence _ hsame _ => rw [hh_eq, hsame] at hinc_len; omega
            | ringFull _ hsame _ => rw [hh_eq, hsame] at hinc_len; omega
            | hopRefused _ hsame _ _ _ _ _ => rw [hh_eq, hsame] at hinc_len; omega
            | queued sel' nh' f' _ howe' _ _ _ _ hofh hfnh' _ _ _ _ _ _ _ =>
              subst howe'; subst hh_eq
              have hnh_eq : f.nextHop = f'.nextHop := owes_tail_nextHop_eq hsendp.inv.owed hinv_ord.owed
              rw [hnh_eq, hfnh']; exact hofh hns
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
          have hfh_f : OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val (Whole.key4 f.bytes) f.nextHop := by
            have hk_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 srcU.val, 0⟩ := by
              rw [key4_of_carries4_ord hcar]
              unfold Whole.key4Datagram; rw [hsrc_nat, hdst_nat, htos_o]
            rw [hk_f]; exact hord_fh
          exact ⟨h', [f], hrun_t, hsendp.now_eq, hsendp.want_wake_eq, hsendp.ident4_wake_eq,
            by rw [hsendp.limit_eq], hsendp.last6_eq, hsendp.last6_until_eq, hsendp.pmtu6_eq,
            hsendp.has_pmtu6_eq, hsendp.path_mtu_entries_eq, hsendp.payload_max_eq, hsendp.config_eq,
            hsendp.redir_eq, hsendp.icmp_count_eq, hsendp.icmp_len_le, howe1280, hsendp.inv,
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
            refine ⟨by rw [hpr_inv, hproto]; unfold v4.ICMP; rfl,
              by rw [hhl_inv, hinv_len]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le hqpos (hqlen_val ▸ Nat.min_le_left _ _)), ?_⟩
            unfold icmp4IsErrorType; rw [← hb_eq]; rcases hty with h | h | h | h | h <;> simp [h]
          exact mkQuiet (by rw [hprefix]; simp only [hmay_t, Bool.true_eq_false, hproto, ↓reduceIte, hs6', bind_ok, hberr])
            (Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr (no_orderedExpire4ReplyOk_of_suppressed hsupp_ic)))⟩)))
        | false =>
          obtain ⟨h', owe, hrun_t, hnow', hww', hiw', hlim', hl6', hl6u', hp6', hhp6', hpe', hpm',
            hcfg', hred', hic', hil', hos', hinv', hrep⟩ := hsend_branch (fun _ hgt => by
              have hqpos : 0 < qlenU.val := by
                rw [hhl_inv, hinv_len] at hgt
                have hzpos : 0 < sl.zero.val := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hgt)
                rw [hqlen_val]; exact Nat.lt_min.mpr ⟨hzpos, by decide⟩
              have hpos6 : 0 < s6.length := by rw [hs6l', hquote_l, htot_val]; omega
              have hb_eq : byteAt (wire s6.val) 0 = byteAt z.invoking (v4HeaderLen z.invoking) := by
                rw [hs6_w, hhl_inv]; unfold byteAt; rw [List.getElem?_take_of_lt hqpos, List.getElem?_drop, Nat.add_zero]
              have hnf := of_decide_eq_false hb2
              unfold icmp4IsErrorType; rw [← hb_eq]
              by_contra hc; apply hnf; refine ⟨hpos6, ?_⟩
              exact of_decide_eq_true (Bool.not_eq_false _ |>.mp hc))
          exact ⟨h', owe, {
            run := by rw [hprefix]; simp only [hmay_t, Bool.true_eq_false, hproto, ↓reduceIte, hs6', bind_ok, hberr, Bool.false_eq_true]; exact hrun_t
            now_eq := hnow', want_wake := hww', ident4_wake := hiw', limit_last := hlim'
            last6_eq := hl6', last6_until_eq := hl6u', pmtu6_eq := hp6', has_pmtu6_eq := hhp6'
            path_mtu_entries_eq := hpe', payload_max_eq := hpm', config_eq := hcfg', redir_eq := hred'
            icmp_count := hic', icmp_len := hil', owe_size := hos', inv := hinv', reply := hrep }⟩
      · obtain ⟨h', owe, hrun_t, hnow', hww', hiw', hlim', hl6', hl6u', hp6', hhp6', hpe', hpm',
          hcfg', hred', hic', hil', hos', hinv', hrep⟩ := hsend_branch (fun hp1 _ => by
            exfalso; apply hproto; exact UScalar.eq_of_val_eq (by rw [← hpr_inv, hp1]; unfold v4.ICMP; rfl))
        exact ⟨h', owe, {
          run := by rw [hprefix]; simp only [hmay_t, Bool.true_eq_false, hproto, ↓reduceIte]; exact hrun_t
          now_eq := hnow', want_wake := hww', ident4_wake := hiw', limit_last := hlim'
          last6_eq := hl6', last6_until_eq := hl6u', pmtu6_eq := hp6', has_pmtu6_eq := hhp6'
          path_mtu_entries_eq := hpe', payload_max_eq := hpm', config_eq := hcfg', redir_eq := hred'
          icmp_count := hic', icmp_len := hil', owe_size := hos', inv := hinv', reply := hrep }⟩

/-- Site 2 (`≥ 576` evolved) postcondition of `v4.timed_out`, matching
`IpOrderedEvolvedStep.configuredExpire4` directly (no `Expire4NativeSilence`,
no `Routes4NoBcastTie`). -/
structure EvolvedOrderedTimedOutPost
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
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  reply :
    (owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ q.ring ≤ q.owed.length ∨
      ∃ z, r.zero = some z ∧ ((hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = false ∨
        ((hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true) ∨
        ¬ ∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z fs))) ∨
    (∃ z, r.zero = some z ∧ r.abandoned = false ∧ q.owed.length < q.ring ∧
      (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = true ∧
      OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z owe)

/-- Evolved (`≥ 576`) `v4.timed_out` ordered witness derived directly from
`native_v4_timed_out_ordered` with zero `Routes4NoBcastTie`. -/
theorem evolved_v4_timed_out_ordered
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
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
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r) :
    ∃ h' owe, EvolvedOrderedTimedOutPost c₀ c e4 e6 r4 r6 g4 g6 s q atIdx now r h' owe := by
  obtain ⟨h', owe, p⟩ := native_v4_timed_out_ordered hinv.toNative hmtu0 hns hReasm atIdx now hat
    ss bs hss hbs hvl hgath hhead_pos hv4 k r hmatch
  have h576 : 576 ≤ c.mtu.val := by have hge := hinv.cfgOk.mtu_ge; split at hge <;> omega
  have h96 : 96 ≤ c₀.mtu.val := by rw [← hmtu0]; omega
  refine ⟨h', owe, {
    run := p.run, now_eq := p.now_eq, limit_last := p.limit_last, config_eq := p.config_eq
    redir_eq := p.redir_eq, inv := p.inv.toEvolved (Or.inl h576)
    reply := ?_ }⟩
  rcases p.reply with ⟨howe, hsil⟩ | hrep
  · left; refine ⟨howe, ?_⟩
    rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hown | hnat | hno⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl hown)⟩))
    · exact absurd hnat (expire4NativeSilence_false_of_ge_96 h96 z)
    · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr hno)⟩))
  · exact Or.inr hrep

end NativeOrderedTimedOut

#print axioms native_v4_timed_out_ordered
#print axioms evolved_v4_timed_out_ordered

end StackGlue.Poll
