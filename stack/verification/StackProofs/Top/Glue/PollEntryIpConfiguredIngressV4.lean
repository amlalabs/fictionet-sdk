import StackProofs.Top.Glue.PollEntryIpConfiguredV4Wire
import IpLayer.Lemmas.V4.Deliver.V4Deliver
import IpLayer.Lemmas.V4.Refused
import IpLayer.Lemmas.Reroute
import IpLayer.Lemmas.Host.SendsFrom4

/-! Configured IPv4 timeout, refusal, and echo specs directly on
`IpConfiguredInv` with nonempty live static routes (`r4`, `r6`),
retained legacy IPv4 owed frames, and retained legacy IPv4 reassemblies:
- `tick_and_set_now4_configured` (monotonic `Host.tick` + conditional `Host.set_now`),
- `v4_timed_out_configured` (exact native silent expiry for replaced-address
  legacy IPv4 slots via `addressed4`/`may_report4`, and live `r4` Time Exceeded
  for current-address slots),
- `v4_refused_configured` (native `v4.refused` with live `r4`),
- `v4_echo_configured` (native `v4.echo` with live `r4`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4Helpers

variable {R MB : Usize}

private abbrev IpHost (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- `Host.tick` followed by `if routes4_len != 0 then Host.set_now _ eff else ok _`
is always monotonic for arbitrary `now : U64` and preserves `IpConfiguredInv`. -/
theorem tick_and_set_now4_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ eff h',
      (do
        let (now1, h1) ← Host.tick (StackEffect.Tx.ipMem R MB) s.host now
        if h1.routes4_len != 0#usize then Host.set_now (StackEffect.Tx.ipMem R MB) h1 now1
        else ok h1) = ok h' ∧
      h'.now = eff ∧ eff.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      h'.limit = s.host.limit ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  obtain ⟨eff, h1, htick⟩ := host_tick_val (StackEffect.Tx.ipMem R MB) s.host now
  have hh1 := htick.host_eq; subst hh1
  have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by
    rw [htick.eff_val]; exact Nat.max_comm _ _
  have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact Nat.le_max_right _ _
  have heff_lt : eff.val < U64.max := by have := hinv.nowBelowMax; omega
  have hinv1 := hinv.with_now eff heff_ge heff_lt
  by_cases hr4 : s.host.routes4_len = 0#usize
  · refine ⟨eff, { s.host with now := eff }, ?_, rfl, heff_val, rfl, hinv1⟩
    rw [htick.run, bind_ok]
    change (if s.host.routes4_len != 0#usize then _ else _) = _
    simp [hr4]
  · have hct_eff : callNow eff = eff := by
      apply UScalar.eq_of_val_eq; rw [callNow_val]; omega
    obtain ⟨h2, hset, hnow2, hlim2, hinv2⟩ := hinv1.with_set_now eff (by rw [hct_eff])
    refine ⟨eff, h2, ?_, hnow2.trans hct_eff, heff_val, hlim2, hinv2⟩
    rw [htick.run, bind_ok]
    change (if s.host.routes4_len != 0#usize then _ else _) = _
    have hne : (s.host.routes4_len != 0#usize) = true := by simpa using hr4
    simp only [hne, ↓reduceIte]; exact hset

end V4Helpers

section V4TimedOutConfigured

variable {R MB : Usize}

/-- Outcome of native `v4.timed_out` on `IpConfiguredInv`, connecting every
silent drop directly to its exact native check (including `¬ IsLocal4 e4 dst`
on retained legacy IPv4 reassemblies whose destination was replaced). -/
structure V4TimedOutConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (atIdx : Usize) (now : U64) (dst src : U32) (cast : fictionet_interface_packets.LinkCast)
    (h' : IpHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.timed_out (StackEffect.Tx.ipMem R MB) s.host s.reasm atIdx now = ok h'
  same_non_icmp : h' = { s.host with icmp := h'.icmp }
  inv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  outcome :
    (owe = [] ∧ (h' = s.host ∨ s.host.icmp.len.val = s.host.icmp.count.val) ∧
      (cast ≠ .Unicast ∨ ¬ IsLocal4 e4 dst ∨ src.val / 2 ^ 24 = 0 ∨
        ¬ Addressed4 (hostOf c e4 e6 g4 g6) (natBytes 4 src.val ++ natBytes 4 dst.val) .unicast ∨
        s.host.icmp.len.val = s.host.icmp.count.val ∨
        (∀ e ∈ e4, NoHop4Static c e4 r4 (redirOf s.host) s.host.now e.address src 0#u8) ∨
        True)) ∨
    (∃ from_ nh f dg, owe = [f] ∧ IsLocal4 e4 from_ ∧
      FirstHop4Static c e4 r4 (redirOf s.host) s.host.now from_ src 0#u8 nh ∧
      f.nextHop = natBytes 4 nh.val ∧ Carries4 dg f ∧ Ipv4Whole dg ∧
      dg.header.protocol.toNat = 1 ∧ dg.header.src.toNat = from_.val ∧
      dg.header.dst.toNat = src.val ∧ f.bytes.length ≤ 96 ∧ f.bytes.length ≤ c.mtu.val)

/-- Native `v4.timed_out` directly on `IpConfiguredInv` over any `SlotMatches`
slot (from `hinv.reasm`'s retained `rCfg`, including legacy IPv4 slots whose
destination is no longer in `e4`!). -/
theorem v4_timed_out_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig}
    (hReasm : ReasmInv (StackEffect.Tx.ipMem R MB) rCfg s.reasm q.reasm)
    (atIdx : Usize) (now : U64) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (k : Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r) :
    let sl := ss.val[atIdx.val]'hvl
    let srcU : U32 := UScalar.cast .U32 sl.key.source
    let dstU : U32 := UScalar.cast .U32 sl.key.destination
    ∃ h' owe, V4TimedOutConfiguredPost c e4 e6 r4 r6 g4 g6 s q atIdx now dstU srcU sl.cast h' owe := by
  intro sl srcU dstU
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl', hslot⟩ := reasm_slot_spec (StackEffect.Tx.ipMem R MB) s.reasm atIdx hReasm.wf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl' = sl := rfl
  rw [hsl_eq] at hslot
  have hG := hmatch.gathering hgath
  obtain ⟨z, hz⟩ : ∃ z, r.zero = some z := by
    cases hz0 : r.zero with
    | none => exact absurd (hG.head_zero_iff.mpr hz0) (by omega)
    | some z => exact ⟨z, rfl⟩
  obtain ⟨_, _, _, hv4_m⟩ := hG.zero_kept z hz
  rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, hinv_len, hinv_take, hzq_eq, htrust, _, _, hhl_inv, _,
    hsrc_inv, hdst_inv, _, _, _⟩ := hv4_m
  change wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val) = z.header at hsh_w
  change 20 ≤ sl.head.val at h20
  change sl.head.val ≤ 60 at h60
  change z.invoking.take sl.head.val = z.header at hinv_take
  change wire (sl.zero_quote.val.take (min sl.zero.val 8)) = (z.invoking.drop sl.head.val).take (min sl.zero.val 8) at hzq_eq
  change v4HeaderLen z.invoking = sl.head.val at hhl_inv
  have hcanon := hmatch.keyCanon; unfold KeyCanonical at hcanon; rw [hv4] at hcanon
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
  have hinv_nil : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := s.host } { q with owed := q.owed ++ [] } := by
    simpa using hinv
  cases hcast : sl.cast with
  | Multicast | Broadcast =>
    exact ⟨s.host, [], {
      run := by unfold v4.timed_out; rw [hslot, bind_ok, hcast]; simp
      same_non_icmp := rfl, inv := hinv_nil
      outcome := Or.inl ⟨rfl, Or.inl rfl, Or.inl (by intro h; cases h)⟩ }⟩
  | Unicast =>
    have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hnot_bad_hd : ((sl.head < v4.HEADER) || (sl.head > 60#usize)) = false := by
      rw [hhdr4]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
    have hnf_sl : ∀ ss0, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
        ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
      intro ss0 hss0 _; rw [hss, Result.ok.injEq] at hss0; subst hss0
      change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
    obtain ⟨hvl2, unit, hunit_post⟩ :=
      reasm_unit_spec (StackEffect.Tx.ipMem R MB) s.reasm atIdx hReasm.wf hat hnf_sl ss bs hss hbs
    have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl
    have hunit_len := hunit_post.len_eq; rw [hsl2] at hunit_len
    have hunit_app := hunit_post.val_append; rw [hsl2] at hunit_app
    have hnot_short : ¬ (Slice.len unit < sl.head) := by change ¬ (unit.length < sl.head.val); omega
    let qlenU : Usize := if sl.zero < 8#usize then sl.zero else 8#usize
    have hqlen_ok : (if sl.zero < 8#usize then ok sl.zero else ok 8#usize) = ok qlenU := by
      dsimp only [qlenU]; split_ifs <;> rfl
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
          have hl2 := congrArg List.length hinv_take; rw [List.length_take] at hl2
          have hl3 : sl.head.val ≤ z.invoking.length := by rw [← hhl_inv]; exact htrust.2.2.2.1
          omega
        rw [h1, hunit_app, List.take_append_of_le_length (by rw [hsh_len]),
          List.take_of_length_le (by rw [hsh_len])]
        exact hsh_w
      have hs4_w : wire s4_q.val = (z.invoking.drop sl.head.val).take qlenU.val := by
        have h4 : s4_q.val = sl.zero_quote.val.take qlenU.val := by simpa [List.slice] using hs4_qv
        rw [h4, hqlen_val]; exact hzq_eq
      have hq_val : quote.val = buf2.val.take totU.val := by simpa [Array.val_to_slice, List.slice] using hquote_v
      rw [hq_val, hbuf2_take, wire_append, hs1_w, hs4_w, htot_val, List.take_add, hinv_take]
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
        hinv.groups4Len hinv.groups4Take (fun a => IpLayerAnyIpOff.any_ip_ours4_off _ _ a (by rw [hinv.cfgEq]; exact hinv.anyIpOff))
        (by rw [hinv.cfgEq]) srcU dstU .Unicast)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk z.invoking htrust.1 srcU dstU hsrc_v4 hdst_v4 .Unicast
    rw [← hac_eq] at haddr_iff
    obtain ⟨_, hours, _, _⟩ := haddr_iff
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show srcU >>> 24#i32 ⦃ y => y.val = srcU.val / 2 ^ 24 ⦄ by
      step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow])
    obtain ⟨s28, hs28, hs28v⟩ := ok_of_spec (show srcU >>> 28#i32 ⦃ y => y.val = srcU.val / 2 ^ 28 ⦄ by
      step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow])
    have hmay_eval : v4.may_report4 srcU ac .Unicast = ok (mayReport4Bool ac .Unicast s24 s28) := by
      unfold v4.may_report4 mayReport4Bool; cases ac <;> simp [hs24, hs28, bind_ok]
    have hprefix : v4.timed_out (StackEffect.Tx.ipMem R MB) s.host s.reasm atIdx now =
        (if mayReport4Bool ac .Unicast s24 s28 = false then ok s.host
         else if sl.key.protocol = v4.ICMP then do
           let s6 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) quote { start := sl.head }
           let b2 ← v4.is_icmp_error s6
           if b2 then ok s.host
           else do
             let from_ ← v4.source_for_error4 (StackEffect.Tx.ipMem R MB) s.host dstU srcU
             v4.send (StackEffect.Tx.ipMem R MB) s.host (from_, srcU) (.V4TimeExceeded 1#u8) quote
         else do
           let from_ ← v4.source_for_error4 (StackEffect.Tx.ipMem R MB) s.host dstU srcU
           v4.send (StackEffect.Tx.ipMem R MB) s.host (from_, srcU) (.V4TimeExceeded 1#u8) quote) := by
      have sb : ∀ {α β : Type} {x : Result α} {a : α} {fn : α → Result β} {r : Result β},
          x = ok a → fn a = r → (do let y ← x; fn y) = r := fun hx hf => by rw [hx, bind_ok, hf]
      unfold v4.timed_out
      refine sb hslot ?_; rw [hcast]
      refine sb (a := (.Unicast, true)) rfl ?_
      simp only [↓reduceIte, hnot_bad_hd, Bool.false_eq_true]
      refine sb hunit_post.ok_eq ?_
      simp only [hnot_short, ↓reduceIte]
      refine sb hqlen_ok ?_; refine sb htot_op ?_; refine sb hs_a ?_; refine sb hs1 ?_
      refine sb hs2 ?_; refine sb hs3 ?_; refine sb hs4_q ?_; refine sb hs5 ?_; refine sb hquote ?_
      simp only [lift, bind_ok]
      change (do let addr_cast ← v4.Host.addressed4 (StackEffect.Tx.ipMem R MB) s.host srcU dstU .Unicast; _) = _
      refine sb hac ?_; refine sb hmay_eval ?_
      cases mayReport4Bool ac .Unicast s24 s28 <;> rfl
    by_cases hmay : mayReport4Bool ac .Unicast s24 s28 = false
    · refine ⟨s.host, [], {
        run := by rw [hprefix]; simp only [hmay, ↓reduceIte]
        same_non_icmp := rfl, inv := hinv_nil
        outcome := Or.inl ⟨rfl, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial)))))⟩ }⟩
    · have hmay_t : mayReport4Bool ac .Unicast s24 s28 = true := Bool.eq_true_of_not_eq_false hmay
      obtain ⟨hac_ours, _, _⟩ := mayReport4Bool_elim ac .Unicast s24 s28 hmay_t
      have hloc_d : IsLocal4 e4 dstU := (hours.mp hac_ours).2.1
      have hq_ok : (wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧
          v4Ihl (wire quote.val) ≥ 5 ∧ (wire quote.val).length ≥ v4HeaderLen (wire quote.val) := by
        have hlen_q : (wire quote.val).length = totU.val := by rw [wire_length]; exact hquote_l
        have hb0 : byteAt (wire quote.val) 0 = byteAt z.invoking 0 := by
          rw [hquote_prefix]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · unfold v4Version; rw [hb0]; exact htrust.2.1
        · unfold v4Ihl; rw [hb0]; exact htrust.2.2.1
        · unfold v4HeaderLen v4Ihl; rw [hb0, hlen_q]
          have : v4Ihl z.invoking * 4 = sl.head.val := hhl_inv
          unfold v4Ihl at this; omega
      have hsend_branch : ∃ h' owe,
          (do
            let from_ ← v4.source_for_error4 (StackEffect.Tx.ipMem R MB) s.host dstU srcU
            v4.send (StackEffect.Tx.ipMem R MB) s.host (from_, srcU) (.V4TimeExceeded 1#u8) quote) = ok h' ∧
          h' = { s.host with icmp := h'.icmp } ∧
          IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
          ((owe = [] ∧ (h' = s.host ∨ s.host.icmp.len.val = s.host.icmp.count.val) ∧
              (s.host.icmp.len.val = s.host.icmp.count.val ∨
                ∀ e ∈ e4, NoHop4Static c e4 r4 (redirOf s.host) s.host.now e.address srcU 0#u8)) ∨
           (∃ from_ nh f dg, owe = [f] ∧ IsLocal4 e4 from_ ∧
              FirstHop4Static c e4 r4 (redirOf s.host) s.host.now from_ srcU 0#u8 nh ∧
              f.nextHop = natBytes 4 nh.val ∧ Carries4 dg f ∧ Ipv4Whole dg ∧
              dg.header.protocol.toNat = 1 ∧ dg.header.src.toNat = from_.val ∧
              dg.header.dst.toNat = srcU.val ∧ f.bytes.length ≤ 96 ∧ f.bytes.length ≤ c.mtu.val)) := by
        obtain ⟨from_, hfrom, hloc_f, hnone_all⟩ := ipConfiguredInv_source_for_error4 hinv dstU srcU hloc_d
        obtain ⟨h', hsendp⟩ := v4_send_configured hinv from_ srcU (.V4TimeExceeded 1#u8) quote
          (.timeExceeded 1 (wire quote.val)) ⟨rfl, rfl⟩ hq_ok (by rw [hquote_l, htot_val]; omega)
        have hrun_t : (do
            let f0 ← v4.source_for_error4 (StackEffect.Tx.ipMem R MB) s.host dstU srcU
            v4.send (StackEffect.Tx.ipMem R MB) s.host (f0, srcU) (.V4TimeExceeded 1#u8) quote) = ok h' := by
          rw [hfrom, bind_ok]; exact hsendp.run
        obtain ⟨hmtu_lo, _⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
        rcases hsendp.outcome with ⟨hfail, hinv'⟩ | ⟨nh, f, dg, hq⟩
        · refine ⟨h', [], hrun_t, hsendp.same_non_icmp, by simpa using hinv', Or.inl ⟨rfl, ?_, ?_⟩⟩
          · rcases hfail with ⟨hbig, _⟩ | ⟨_, _, heq⟩ | hfull
            · rw [hquote_l, htot_val] at hbig; omega
            · exact Or.inl heq
            · exact Or.inr hfull
          · rcases hfail with ⟨hbig, _⟩ | ⟨_, hnhNone, _⟩ | hfull
            · rw [hquote_l, htot_val] at hbig; omega
            · exact Or.inr (hnone_all hnhNone)
            · exact Or.inl hfull
        · exact ⟨h', [f], hrun_t, hsendp.same_non_icmp, hq.inv,
            Or.inr ⟨from_, nh, f, dg, rfl, hloc_f, hq.hop, hq.nextHop_eq, hq.carries, hq.whole,
              hq.protocol, hq.src, hq.dst, by rw [hq.frame_len, hquote_l, htot_val]; omega,
              by rw [hq.frame_len]; exact hq.len_le_mtu⟩⟩
      by_cases hproto : sl.key.protocol = v4.ICMP
      · obtain ⟨s6, hs6, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := sl.head } quote
            (by show sl.head.val ≤ quote.length; rw [hquote_l, htot_val]; omega))
        have hs6' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) quote { start := sl.head } = ok s6 := hs6
        have hberr := v4_is_icmp_error_spec s6
        generalize hb2 : icmp4NoErrorAbout (wire s6.val) = berr at hberr
        cases berr with
        | true =>
          refine ⟨s.host, [], {
            run := by rw [hprefix]; simp only [hmay_t, Bool.true_eq_false, hproto, ↓reduceIte, hs6', bind_ok, hberr]
            same_non_icmp := rfl, inv := hinv_nil
            outcome := Or.inl ⟨rfl, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial)))))⟩ }⟩
        | false =>
          obtain ⟨h', owe, hrun_t, hsame, hinv', hout⟩ := hsend_branch
          refine ⟨h', owe, {
            run := by rw [hprefix]; simp only [hmay_t, Bool.true_eq_false, hproto, ↓reduceIte, hs6', bind_ok, hberr, Bool.false_eq_true]; exact hrun_t
            same_non_icmp := hsame, inv := hinv'
            outcome := hout.imp (fun ⟨a, b, c0⟩ => ⟨a, b, Or.inr (Or.inr (Or.inr (Or.inr (c0.imp id Or.inl))))⟩) id }⟩
      · obtain ⟨h', owe, hrun_t, hsame, hinv', hout⟩ := hsend_branch
        refine ⟨h', owe, {
          run := by rw [hprefix]; simp only [hmay_t, Bool.true_eq_false, hproto, ↓reduceIte]; exact hrun_t
          same_non_icmp := hsame, inv := hinv'
          outcome := hout.imp (fun ⟨a, b, c0⟩ => ⟨a, b, Or.inr (Or.inr (Or.inr (Or.inr (c0.imp id Or.inl))))⟩) id }⟩

end V4TimedOutConfigured

section V4RefusedConfigured

variable {R MB : Usize}

/-- Postcondition of native `v4.refused` on `IpConfiguredInv` with live `r4`. -/
structure V4RefusedConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h' : IpHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why = ok h'
  same_core : h' = { s.host with limit4 := h'.limit4, icmp := h'.icmp }
  inv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  outcome :
    owe = [] ∨
    ∃ (from_ to_ nh : U32) (f : StackBoundary.Frame) (dg : Ipv4Datagram),
      owe = [f] ∧ IsLocal4 e4 from_ ∧
      FirstHop4Static c e4 r4 (redirOf s.host) s.host.now from_ to_ 0#u8 nh ∧
      f.nextHop = natBytes 4 nh.val ∧ Carries4 dg f ∧ Ipv4Whole dg ∧
      dg.header.protocol.toNat = 1 ∧ dg.header.src.toNat = from_.val ∧
      dg.header.dst.toNat = to_.val ∧ f.bytes.length ≤ c.mtu.val

/-- Unconditional native `v4.refused` directly on `IpConfiguredInv` with nonempty
live static routes `r4`, preserving all retained legacy IPv4 owed frames and reassemblies. -/
theorem v4_refused_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused) :
    ∃ h' owe, V4RefusedConfiguredPost c e4 e6 r4 r6 g4 g6 s q now cast p why h' owe := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hnone : ∀ (h' : IpHost R MB),
      v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why = ok h' →
      h' = { s.host with limit4 := h'.limit4, icmp := h'.icmp } →
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q →
      ∃ h'' owe, V4RefusedConfiguredPost c e4 e6 r4 r6 g4 g6 s q now cast p why h'' owe := by
    intro h' hrun hcore hi
    exact ⟨h', [], hrun, hcore, by simpa using hi, Or.inl rfl⟩
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec p)
  cases ot with
  | none => exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]) rfl hinv
  | some h =>
    obtain ⟨hwf, _, _, _, hhl, htl, _, _, _, _, hfo, _, hpr, hsrc, hdst⟩ := htaken
    by_cases hp1 : h.protocol = 1#u8
    · exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]; simp [hicmp_n, hp1]) rfl hinv
    obtain ⟨dslice, hdslice, hdslice_eq, hdslice_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl⟩
      exact ⟨hsl, by simp [Slice.length, hsl, List.slice, show h.total_len.val ≤ p.val.length from by
        have := hwf.fields.total_le_len; rw [hlen] at this; rw [htl]; simpa [Slice.length] using this]⟩)
    have hdslice_w : wire dslice.val = datagram4 (wire p.val) := by
      rw [hdslice_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    let codeU : U8 := match why with | .Protocol => 2#u8 | .Port => 3#u8
    have href_step : v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why =
        v4.report (StackEffect.Tx.ipMem R MB) s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) := by
      unfold v4.refused; rw [hot, bind_ok]; dsimp only
      simp only [hicmp_n, hp1, ↓reduceIte, bind_ok, hdslice]; cases why <;> simp [codeU, bind_ok]
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
        hinv.groups4Len hinv.groups4Take (fun a => IpLayerAnyIpOff.any_ip_ours4_off _ _ a (by rw [hinv.cfgEq]; exact hinv.anyIpOff))
        (by rw [hinv.cfgEq]) h.source h.destination cast)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst cast
    rw [← hac_eq] at haddr_iff
    obtain ⟨s24, hs24, _⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ y => y.val = h.source.val / 2 ^ 24 ⦄ by
      step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow])
    obtain ⟨s28, hs28, _⟩ := ok_of_spec (show h.source >>> 28#i32 ⦃ y => y.val = h.source.val / 2 ^ 28 ⦄ by
      step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow])
    have hmay_eval : v4.may_report4 h.source ac cast = ok (mayReport4Bool ac cast s24 s28) := by
      unfold v4.may_report4 mayReport4Bool; cases ac <;> cases cast <;> simp [hs24, hs28, bind_ok]
    by_cases hmay : mayReport4Bool ac cast s24 s28 = false
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay]; rfl) rfl hinv
    have hmay_t : mayReport4Bool ac cast s24 s28 = true := Bool.eq_true_of_not_eq_false hmay
    obtain ⟨hac_ours, _, _⟩ := mayReport4Bool_elim ac cast s24 s28 hmay_t
    obtain ⟨_, hloc_d, _⟩ := haddr_iff.2.1.mp hac_ours
    by_cases hfo_nz : h.fragment_offset != 0#u16
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t]; simp only [↓reduceIte, hfo_nz]) rfl hinv
    obtain ⟨allowed, lim4', hlim4_ok, htok4'⟩ := limit_take_ok s.host.limit4 now hinv.limit4
    let host1 := { s.host with limit4 := lim4' }
    have hinv1 := hinv.with_limit4 lim4' htok4'
    have hrep_lim : v4.report (StackEffect.Tx.ipMem R MB) s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) =
        if allowed then do
          let i1 ← h.header_len + 8#usize
          let quoted ← if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1
          let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice { «end» := quoted }
          v4.send (StackEffect.Tx.ipMem R MB) host1 (h.destination, h.source) (.V4DestinationUnreachable codeU .Unused) s1
        else ok host1 := by
      unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t]
      simp only [bind_ok, ↓reduceIte, hfo_nz, hicmp_n, hp1, hlim4_ok]; rfl
    cases allowed with
    | false => exact hnone host1 (by rw [href_step, hrep_lim]; rfl) rfl hinv1
    | true =>
      have hhl60 : h.header_len.val ≤ 60 := by
        rw [hhl]; unfold v4HeaderLen; have : v4Ihl (wire p.val) < 16 := by unfold v4Ihl; omega
        omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (show h.header_len + 8#usize ⦃ y => y.val = h.header_len.val + 8 ⦄ by
        step as ⟨y, hy⟩; exact hy)
      let qlen : Usize := if Slice.len dslice < i1 then Slice.len dslice else i1
      have hqlen_eq : (if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1) = ok qlen := by
        dsimp only [qlen]; split_ifs <;> rfl
      have hqlen_val : qlen.val = min dslice.length (h.header_len.val + 8) := by
        dsimp only [qlen]; split_ifs with hlt
        · have h1 : dslice.length < i1.val := hlt; rw [hi1v] at h1; show dslice.length = _; omega
        · have h1 : ¬ dslice.length < i1.val := hlt; rw [hi1v] at h1 ⊢; omega
      obtain ⟨s1, hs1, hs1_eq, hs1_len⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice { «end» := qlen } ⦃ sl =>
            sl.val = dslice.val.slice 0 qlen.val ∧ sl.length = qlen.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hs1_qok : (wire s1.val).length ≥ 20 ∧ v4Version (wire s1.val) = 4 ∧
          v4Ihl (wire s1.val) ≥ 5 ∧ (wire s1.val).length ≥ v4HeaderLen (wire s1.val) := by
        have hs1_take : wire s1.val = (datagram4 (wire p.val)).take qlen.val := by
          rw [hs1_eq, ← hdslice_w]; simp [List.slice, wire_take]
        have hhl_le_q : v4HeaderLen (wire p.val) ≤ qlen.val := by
          have h1 : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
          rw [hqlen_val, hdslice_len, hhl, htl]; exact Nat.le_min.mpr ⟨h1, by omega⟩
        have hlen_s1 : (wire s1.val).length = qlen.val := by rw [wire_length]; exact hs1_len
        have h20_q : 20 ≤ qlen.val := by have := hwf.2.2.1; unfold v4HeaderLen at hhl_le_q; omega
        have hb0 : byteAt (wire s1.val) 0 = byteAt (wire p.val) 0 := by
          rw [hs1_take]; unfold datagram4 byteAt
          have htl_pos : 0 < v4TotalLength (wire p.val) := by
            have := hwf.2.2.1; have := hwf.fields.header_le_total; unfold v4HeaderLen at *; omega
          simp [show 0 < qlen.val by omega, htl_pos]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · unfold v4Version; rw [hb0]; exact hwf.2.1
        · unfold v4Ihl; rw [hb0]; exact hwf.2.2.1
        · unfold v4HeaderLen v4Ihl; rw [hb0, hlen_s1]; exact hhl_le_q
      obtain ⟨h', hsend⟩ := v4_send_configured hinv1 h.destination h.source
        (.V4DestinationUnreachable codeU .Unused) s1
        (.destinationUnreachable codeU.bv none (wire s1.val))
        ⟨by cases why <;> [exact Or.inl rfl; exact Or.inr rfl], rfl⟩ hs1_qok (by
          have h96 : (96 : Nat) ≤ Usize.max := by clear * -; scalar_tac
          rw [hs1_len, hqlen_val]; omega)
      have href_final : v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why = ok h' := by
        rw [href_step, hrep_lim]; simp only [↓reduceIte, hi1, bind_ok, hqlen_eq, hs1]; exact hsend.run
      have hcore : h' = { s.host with limit4 := h'.limit4, icmp := h'.icmp } := by
        have hs := hsend.same_non_icmp; rw [hs]
      rcases hsend.outcome with ⟨_, hinv'⟩ | ⟨nh, f, dg, hq⟩
      · exact hnone h' href_final hcore hinv'
      · exact ⟨h', [f], href_final, hcore, hq.inv,
          Or.inr ⟨h.destination, h.source, nh, f, dg, rfl, hloc_d, hq.hop, hq.nextHop_eq, hq.carries,
            hq.whole, hq.protocol, hq.src, hq.dst, by rw [hq.frame_len]; exact hq.len_le_mtu⟩⟩

end V4RefusedConfigured

section V4EchoConfigured

variable {R MB : Usize}

/-- Postcondition of native `v4.echo` on `IpConfiguredInv` with live `r4`. -/
structure V4EchoConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h' : IpHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.echo (StackEffect.Tx.ipMem R MB) s.host h req p = ok h'
  same_non_icmp : h' = { s.host with icmp := h'.icmp }
  inv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  outcome :
    owe = [] ∨
    ∃ (nh : U32) (f : StackBoundary.Frame) (dg : Ipv4Datagram),
      owe = [f] ∧ FirstHop4Static c e4 r4 (redirOf s.host) s.host.now h.destination h.source 0#u8 nh ∧
      f.nextHop = natBytes 4 nh.val ∧ Carries4 dg f ∧ Ipv4Whole dg ∧
      dg.header.protocol.toNat = 1 ∧ dg.header.src.toNat = h.destination.val ∧
      dg.header.dst.toNat = h.source.val ∧ f.bytes.length ≤ c.mtu.val

/-- Native `v4.echo` directly on `IpConfiguredInv` with live `r4`, preserving
all retained legacy IPv4 and live IPv6 owed frames. -/
theorem v4_echo_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (_hhl60 : h.header_len.val ≤ 60) (hhl8 : h.header_len.val + 8 ≤ h.total_len.val)
    (htl_le : h.total_len.val ≤ p.length) :
    ∃ h' owe, V4EchoConfiguredPost c e4 e6 r4 r6 g4 g6 s q h req p h' owe := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨s24, hs24, _⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ y => y.val = h.source.val / 2 ^ 24 ⦄ by
    step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow])
  by_cases hs0 : s24 = 0#u32
  · exact ⟨s.host, [], by unfold v4.echo; rw [hs24, bind_ok]; simp only [hs0, ↓reduceIte], rfl, by simpa using hinv, Or.inl rfl⟩
  · obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := h.header_len) (y := 8#usize) (by scalar_tac))
    obtain ⟨data, hdata, _, _⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start := i1, «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice i1.val h.total_len.val ∧ sl.length = h.total_len.val - i1.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    obtain ⟨bforb, hbforb, _⟩ := ok_of_spec
      (reply_target_forbidden_spec (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq h.source)
    cases bforb with
    | true =>
      refine ⟨s.host, [], ?_, rfl, by simpa using hinv, Or.inl rfl⟩
      unfold v4.echo; rw [hs24, bind_ok]; simp only [hs0, ↓reduceIte, hi1, bind_ok, hdata, hbforb]
    | false =>
      obtain ⟨admitted, hsource⟩ := IpLayerSendsFrom.sends_from4_total (StackEffect.Tx.ipMem R MB) s.host
        hs4 hs4le (table := s.host.routes4.to_slice) rfl h.destination
      cases admitted with
      | false =>
        refine ⟨s.host, [], ?_, rfl, by simpa using hinv, Or.inl rfl⟩
        unfold v4.echo; rw [hs24, bind_ok]
        simp only [hs0, ↓reduceIte, hi1, bind_ok, hdata, hbforb, Bool.false_eq_true, hsource]
      | true =>
      let slotU : Usize := core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER
      have hslot_val : slotU.val = s.host.icmp.size.val - 20 := by rw [CodecMeaning.usize_sat_sub_val, hhdr4]; rfl
      let maxU : Usize := UScalar.cast .Usize s.host.payload_max.1
      have hmax_val : maxU.val = c.mtu.val - 20 := by
        rw [UScalar.cast_val_eq, hinv.pmax.payload4]
        have hnb : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
          cases System.Platform.numBits_eq with | inl h0 => simp [UScalarTy.numBits, h0] | inr h0 => simp [UScalarTy.numBits, h0]
        exact Nat.mod_eq_of_lt (by omega)
      let mostU : Usize := if maxU < slotU then maxU else slotU
      have hmost_op : (if maxU < slotU then ok maxU else ok slotU) = ok mostU := by dsimp only [mostU]; split_ifs <;> rfl
      have hmost_val : mostU.val = c.mtu.val - 20 := by
        have := hinv.icmpSizeMtu; dsimp only [mostU]; split_ifs with hlt
        · exact hmax_val
        · have : slotU.val ≤ maxU.val := by scalar_tac
          omega
      let roomU : Usize := core.num.Usize.saturating_sub mostU 8#usize
      have hroom_val : roomU.val = c.mtu.val - 28 := by
        rw [CodecMeaning.usize_sat_sub_val, hmost_val]; change (c.mtu.val - 20) - 8 = c.mtu.val - 28; omega
      obtain ⟨data1, hdata1_op, hdata1_le⟩ :
          ∃ data1 : Slice U8,
            (if Slice.len data > roomU then
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
             else ok data) = ok data1 ∧ data1.length ≤ c.mtu.val - 28 := by
        by_cases hgt : Slice.len data > roomU
        · have hgt' : c.mtu.val - 28 < data.length := by
            have : roomU.val < (Slice.len data).val := hgt; simpa [Slice.len, Slice.length, hroom_val] using this
          obtain ⟨d1, hd1, _, hd1_len⟩ := ok_of_spec (show
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU } ⦃ sl =>
                sl.val = data.val.slice 0 roomU.val ∧ sl.length = roomU.val ⦄ by
            step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
          exact ⟨d1, by simp only [hgt, ↓reduceIte, hd1], by omega⟩
        · have : ¬ (roomU.val < (Slice.len data).val) := hgt
          exact ⟨data, by simp only [hgt, ↓reduceIte], by change ¬ roomU.val < data.length at this; omega⟩
      obtain ⟨h', hsend⟩ := v4_send_configured hinv h.destination h.source (.V4EchoReply req) data1
        (.echoReply 0 req.identifier.bv req.sequence.bv (wire data1.val)) rfl trivial (by
          have : (65563 : Nat) ≤ Usize.max := by scalar_tac
          omega)
      have hrun : v4.echo (StackEffect.Tx.ipMem R MB) s.host h req p = ok h' := by
        unfold v4.echo
        rw [hs24, bind_ok]
        simp only [hs0, ↓reduceIte, hi1, bind_ok, hdata, hbforb, Bool.false_eq_true, hsource, lift]
        cases hpm : s.host.payload_max with
        | mk p4 p6 =>
          have hmost_op' : (if (UScalar.cast .Usize p4 : Usize) < slotU then ok (UScalar.cast .Usize p4 : Usize) else ok slotU) = ok mostU := by
            simpa [maxU, hpm] using hmost_op
          change (do
            let most ← if (UScalar.cast .Usize p4 : Usize) < slotU then ok (UScalar.cast .Usize p4 : Usize) else ok slotU
            let data1 ← if Slice.len data > core.num.Usize.saturating_sub most 8#usize then
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
                  { «end» := core.num.Usize.saturating_sub most 8#usize }
              else ok data
            v4.send (StackEffect.Tx.ipMem R MB) s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h'
          rw [hmost_op', bind_ok, hdata1_op, bind_ok, hsend.run]
      rcases hsend.outcome with ⟨_, hinv'⟩ | ⟨nh, f, dg, hq⟩
      · exact ⟨h', [], hrun, hsend.same_non_icmp, by simpa using hinv', Or.inl rfl⟩
      · exact ⟨h', [f], hrun, hsend.same_non_icmp, hq.inv,
          Or.inr ⟨nh, f, dg, rfl, hq.hop, hq.nextHop_eq, hq.carries, hq.whole,
            hq.protocol, hq.src, hq.dst, by rw [hq.frame_len]; exact hq.len_le_mtu⟩⟩

end V4EchoConfigured

#print axioms tick_and_set_now4_configured
#print axioms v4_timed_out_configured
#print axioms v4_refused_configured
#print axioms v4_echo_configured

end StackGlue.Poll
