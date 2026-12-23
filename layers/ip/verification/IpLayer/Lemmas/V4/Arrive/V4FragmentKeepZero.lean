import IpLayer.Lemmas.Sound
import IpLayer.Inv.Reasm.SlotMatches
import IpLayer.Lemmas.V4.Reasm.V4Reassembled
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.SpecFields.Storage
import IpLayer.Lemmas.WireMut
import IpLayer.Inv.Reasm.Builders
import IpLayer.Inv.IpInv.FrameTactic

/-! # IP layer proofs: V4 Arrive

This file: `step_bind`, `reach_gt_exists`, `reach_append_singleton`, `foldl_or_append_singleton`, `v4_fragment_finish_spec`, `v4_fragment_keep_zero_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

theorem reach_gt_exists (frags : List Fragment) (n : Nat) :
    n < (frags.map Fragment.finish).foldr max 0 →
      ∃ f ∈ frags, n < f.finish := by
  induction frags with
  | nil => intro hlt; simp at hlt
  | cons f fs ih =>
    intro hlt
    simp only [List.map_cons, List.foldr_cons] at hlt
    by_cases hf : n < f.finish
    · exact ⟨f, List.mem_cons_self, hf⟩
    · obtain ⟨f', hm', hlt'⟩ := ih (by omega)
      exact ⟨f', List.mem_cons_of_mem _ hm', hlt'⟩

theorem reach_append_singleton (frags : List Fragment) (g : Fragment) :
    ((frags ++ [g]).map Fragment.finish).foldr max 0 =
      max ((frags.map Fragment.finish).foldr max 0) g.finish := by
  induction frags with
  | nil => simp
  | cons f fs ih =>
    simp only [List.cons_append, List.map_cons, List.foldr_cons, ih]
    omega

theorem foldl_or_append_singleton (codes : List Nat) (c : Nat) :
    (codes ++ [c]).foldl (fun acc x => acc ||| 2 ^ x) 0 =
      (codes.foldl (fun acc x => acc ||| 2 ^ x) 0) ||| 2 ^ c := by
  rw [List.foldl_append]; rfl

/-- The completed datagram of key `k` is held: `s'` at time `t` holds it for `q1` with `k` held,
and `q1` keeps `q`'s send and error logs. -/
structure FinishHeld4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (t : Nat) (k : FictionetSpec.Ip.Host.Key) (q1 : Whole.State)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  now_eq : s'.host.now.val = t
  data : Nonempty (V4HeldData mem c e4 e6 g4 g6 s' { q1 with held := some k })
  sent4_eq : q1.sent4 = q.sent4
  errors6_eq : q1.errors6 = q.errors6

/-- What the end of a fragment's arrival does once the fragment is stored in slot `atIdx` of
`r_cur` (`q1` the reassemblies with it): the reassembly completes or not, ending in `a` and `s'`. -/
structure FragmentFinish4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (eff : U64) (t : Nat)
    (k : FictionetSpec.Ip.Host.Key) (r_new : FictionetSpec.Ip.Host.Reassembly)
    (atIdx : Usize) (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State)
    (host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : (do
    let b3 ← reasm.Reassembly.complete mem r_cur atIdx
    if b3 then v4.reassembled mem { s with host := host_eff, reasm := r_cur } eff atIdx
    else ok (fictionet_core.layer.Arrival.Done, ({ s with host := host_eff, reasm := r_cur } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))) = ok (a, s')
  limit_last : s'.host.limit.last = s.host.limit.last
  outcome : (a = .Done ∧ s'.host.now.val = t ∧
    ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ (¬ ∃ n z, Finished r_new n z) ∧ q1.sent4 = q.sent4 ∧ q1.errors6 = q.errors6) ∨
     ((∃ n z, Finished r_new n z) ∧ ∃ drops left ev2 q2,
       IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) t c.path_mtu_expiry_ms.2 { q1 with held := some k } drops left
         (IpLayerFrontFitting.RingRefuses (hostOf c e4 e6 g4 g6) { q1 with held := some k, owed := left } ev2) ∧
       QuietStep mem c e4 e6 g4 g6 t q s' { q1 with held := some k, owed := left } ev2 q2))) ∨
   (a = .Held ∧ FinishHeld4 mem c e4 e6 g4 g6 q t k q1 s')

/-- Shared tail of `v4.fragment`: once the slot matches `q1.reasm`, run `complete` and
(when complete) `v4.reassembled`. -/
theorem v4_fragment_finish_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (h : fictionet_proto_ip.ipv4.Header) (key : reasm.Key)
    (hks_v : key.source.val = h.source.val) (hkd_v : key.destination.val = h.destination.val)
    (hkv4 : key.version = .V4) (hkpr : key.protocol = h.protocol)
    (k : FictionetSpec.Ip.Host.Key) (r_new : FictionetSpec.Ip.Host.Reassembly)
    (atIdx : Usize) (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (q1 : Whole.State) (rest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hrest_sub : ∀ e ∈ rest, e ∈ q.reasm)
    (hq1_eq : q1 = { q with reasm := rest ++ [(k, r_new)] })
    (hrinv_c : ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm)
    (hslot_c : ∀ ssc bsc,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧
        (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches (hostOf c e4 e6 g4 g6) r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with now := eff }
    ∃ a s', FragmentFinish4Post mem c e4 e6 g4 g6 s q eff t k r_new atIdx r_cur q1 host_eff a s' := by
  intro host_eff
  subst hq1_eq
  obtain ⟨ssc, bsc, hslc⟩ := hrinv_c.wf.memSlices
  have hssc := hslc.slots_ref
  have hbsc := hslc.memory_ref
  have hcntc_le := hslc.count_le
  have hblenc := hslc.memory_fit
  have hswfsc := hslc.slot_wf
  obtain ⟨hvlc, hgath_c, hkey_c, hmatch_c⟩ := hslot_c ssc bsc hssc hbsc
  have hinv_eff := ipInv_with_now hinv eff heff_ge heff_lt
  have hinv_q1 : IpInv mem c e4 e6 g4 g6 { s with host := host_eff, reasm := r_cur }
      { q with reasm := rest ++ [(k, r_new)] } :=
    IpInvFrame.inv_frame hinv_eff [.reasmMemory, .reasmSlots, .reasmEarliest] [.reasm]
        (by ip_frame_same [hcnt_c, hdm_c, hhold_c])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case reasm => exact hrinv_c
          case reasmV4Ok =>
            intro k0 r0' hm0 hv40 redir st hp hru
            simp only [List.mem_append, List.mem_singleton] at hm0
            rcases hm0 with hm_r | hpair
            · exact hinv_eff.reasmV4Ok k0 r0' (hrest_sub _ hm_r) hv40 redir st hp hru
            · have hr0_eq : r0' = r_new := (Prod.mk.inj hpair).2
              rw [hr0_eq]
              have hz_inv : ∀ z, r_new.zero = some z →
                  ZeroExpirable4 c e4 e6 g4 g6 h.source h.destination h.protocol z := by
                intro z hz
                have hG_c := hmatch_c.gathering hgath_c
                have hzm := hG_c.zero_kept
                obtain ⟨_, _, _, hv4m⟩ := hzm z hz
                rw [hkey_c, hkv4] at hv4m
                obtain ⟨_, h20z, h60z, _, htz, _, htrz, hfoz, hmfz, hhlz, htlz, hsz, hdz, hdestz, hprz, _⟩ := hv4m
                refine {
                  header_take := by rw [hhlz]; exact htz
                  trusted := htrz
                  fragment_offset_zero := hfoz
                  more_fragments := hmfz
                  header_ge_20 := by omega
                  header_le_60 := by omega
                  total_eq_length := htlz
                  source_eq := ?_
                  destination_eq := ?_
                  destined := hdestz
                  protocol_eq := ?_ }
                · rw [hsz, hks_v, Nat.mod_eq_of_lt (u32_lt _)]
                · rw [hdz, hkd_v, Nat.mod_eq_of_lt (u32_lt _)]
                · rw [hprz, hkpr]
              exact v4_expirable_of_zero c e4 e6 g4 g6 hinv.cfgOk r_new h.source h.destination h.protocol hz_inv redir st hp hru
          case sound =>
            intro k0 r0 hm0
            simp only [List.mem_append, List.mem_singleton] at hm0
            rcases hm0 with hm_r | hpair
            · exact hinv_eff.sound k0 r0 (hrest_sub _ hm_r)
            · rw [(Prod.mk.inj hpair).2]
              exact IpLayerSound.sound_of_slot hmatch_c hgath_c (hswfsc atIdx.val hat_lt)
          case v4Live =>
            intro s0 d0 p0 i0 r0 hm0
            simp only [List.mem_append, List.mem_singleton] at hm0
            rcases hm0 with hm_r | hpair
            · exact hinv_eff.v4Live s0 d0 p0 i0 r0 (hrest_sub _ hm_r)
            · rw [(Prod.mk.inj hpair).2]
              rcases hmatch_c.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
              · exact hab
              · rw [hgath_c] at hab; cases hab)
  have hnf_c : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssx →
      ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase ≠ .Free := by
    intro ssx hssx h0; rw [hssc, Result.ok.injEq] at hssx; subst hssx
    rw [hgath_c]; intro hc; cases hc
  obtain ⟨hvlc2, b3, hcomp, hb3_iff⟩ :=
    reasm_complete_spec mem r_cur atIdx hrinv_c.wf hat_lt hnf_c ssc bsc hssc hbsc
  cases b3 with
  | false =>
    have hunf_new : ¬ ∃ n z, Finished r_new n z :=
      reasm_incomplete_unfinished hmatch_c hgath_c hrinv_c.wf.dataMaxAligned
        (fun htne => by
          rcases (hswfsc atIdx.val hat_lt).totalBound (by rw [hgath_c]; intro hc; cases hc) with hu | ⟨_, hle⟩
          · exact absurd hu htne
          · exact hle)
        (fun hc => absurd (hb3_iff.mpr hc) (by simp))
    exact ⟨.Done, { s with host := host_eff, reasm := r_cur }, {
      run := by refine step_bind hcomp ?_; rfl,
      limit_last := rfl,
      outcome := Or.inl ⟨rfl, heff_val, Or.inl ⟨hinv_q1, hunf_new, rfl, rfl⟩⟩ }⟩
  | true =>
    obtain ⟨hhd_ne, htot_ne_c, hall_c⟩ := hb3_iff.mp rfl
    have htot_le_c : (ssc.val[atIdx.val]'hvlc).total.val ≤ r_cur.data_max.val := by
      rcases (hswfsc atIdx.val hat_lt).totalBound (by rw [hgath_c]; intro hc; cases hc) with hu | ⟨_, hle⟩
      · exact absurd hu htot_ne_c
      · exact hle
    have hblen_c : slotBase r_cur.data_max.val (atIdx.val + 1) ≤ bsc.val.length := by
      simp only [Slice.length] at hblenc
      exact Nat.le_trans (Nat.mul_le_mul_right _ hat_lt) hblenc
    obtain ⟨z_fin, hfin_c, hreasm_c⟩ :=
      reasm_complete_rfc hmatch_c hgath_c hrinv_c.wf.dataMaxAligned hblen_c hhd_ne htot_ne_c htot_le_c hall_c
    obtain ⟨a', s', hreas⟩ :=
      v4_reassembled_spec mem c e4 e6 g4 g6 { s with host := host_eff, reasm := r_cur }
        { q with reasm := rest ++ [(k, r_new)] } hinv_q1
        eff rfl t atIdx hat_lt ssc bsc hssc hbsc hvlc hgath_c
        (by rw [hkey_c, hkv4]) k r_new z_fin (List.mem_append_right _ List.mem_cons_self) hmatch_c
        htot_ne_c hfin_c hreasm_c
    have hreasm_op := hreas.run
    have hlim' := hreas.limit_last
    have hnow' := hreas.now_kept
    have hres' := hreas.outcome
    refine ⟨a', s', {
      run := by refine step_bind hcomp ?_; simp only [↓reduceIte]; exact hreasm_op,
      limit_last := hlim',
      outcome := ?_ }⟩
    rcases hres' with ⟨rfl, hhd_d⟩ | ⟨rfl, drops, left, ev2, q2, room, hquiet⟩
    · exact Or.inr ⟨rfl, {
        now_eq := by rw [hnow']; exact heff_val
        data := hhd_d
        sent4_eq := rfl
        errors6_eq := rfl }⟩
    · exact Or.inl ⟨rfl, by rw [hnow']; exact heff_val,
        Or.inr ⟨⟨_, z_fin, hfin_c⟩, drops, left, ev2, q2, heff_val ▸ room,
          { hquiet with sent4_eq := hquiet.sent4_eq, errors6_eq := hquiet.errors6_eq }⟩⟩

/-- What keeping the header of the offset-zero IPv4 fragment `p` (data `data`) in slot `atIdx`
does: the reassembly `r5` after it, with slots `ss5` and memory `bs4`. -/
structure KeepZero4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (data : Slice U8) (key : reasm.Key)
    (k : FictionetSpec.Ip.Host.Key) (r_new : FictionetSpec.Ip.Host.Reassembly)
    (atIdx : Usize) (r0 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ss0 : Slice reasm.Slot) (bs0 : Slice U8) (hvl0 : atIdx.val < ss0.val.length)
    (r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss5 : Slice reasm.Slot) (bs4 : Slice U8) :
    Prop where
  run : ∀ (a' : fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken)
     (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
     (k_fin : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 →
        Result (fictionet_core.layer.Arrival
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          fictionet_interface_packets.Taken × Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)),
    k_fin r5 = ok (a', s') →
    (do
      let s_sl ← mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots
      let s1 ← Slice.index_usize s_sl atIdx
      if s1.head = 0#usize then
        let s2 ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := h.header_len }
        let r4 ← reasm.Reassembly.keep_headers mem r3 atIdx s2
        let (s3, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r4.slots
        let (slot, index_mut_back) ← Slice.index_mut_usize s3 atIdx
        let i10 := Slice.len data
        let i11 := Slice.len data
        let qlen ← if i11 < 8#usize then ok (Slice.len data) else ok 8#usize
        let (s4, index_mut_back1) ← core.array.Array.index_mut
          (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
          slot.zero_quote { «end» := qlen }
        let s5 ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := qlen }
        let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
        let a := index_mut_back1 s6
        let s7 := index_mut_back { slot with zero := i10, cast := link, zero_quote := a }
        let t := as_mut_back s7
        k_fin { r4 with slots := t }
      else k_fin r3) = ok (a', s')
  wf : ReasmWf mem r5
  count : r5.count = r0.count
  data_max : r5.data_max = r0.data_max
  earliest : r5.earliest = r0.earliest
  holding : r5.holding = r0.holding
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r5.slots = ok ss5
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r5.memory = ok bs4
  slots_len : ss5.length = ss0.length
  memory_len : bs4.length = bs0.length
  /-- Every slot but `atIdx` is kept. -/
  others_kept : ∀ (h5l : ss5.length = ss0.length) i (hi : i < ss5.val.length), i ≠ atIdx.val →
    ss5.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at h5l; omega)
  /-- Slot `atIdx` is still gathering the same key by the same deadline. -/
  slot : ∀ (h5 : atIdx.val < ss5.val.length),
    (ss5.val[atIdx.val]'h5).phase = .Gathering ∧
    (ss5.val[atIdx.val]'h5).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
    (ss5.val[atIdx.val]'h5).key = key
  /-- The bytes of every other slot are kept. -/
  other_bytes : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
    pos < slotBase r0.data_max.val (j + 1) → bs4.val[pos]? = bs0.val[pos]?
  /-- Slot `atIdx` matches the reassembly `r_new` with its offset-zero fragment. -/
  slot_matches : ∀ (h5 : atIdx.val < ss5.val.length),
    SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs4 atIdx.val (ss5.val[atIdx.val]'h5) k r_new

/-- Offset-zero first-arrival step of `v4.fragment`: saves the IPv4 header via `keep_headers` and
records `zero`, `cast`, and `zero_quote` in slot `atIdx`, preserving `ReasmWf` and `SlotMatches`. -/
theorem v4_fragment_keep_zero_spec_at
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
   

    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (hwf : WellFormed4 (wire p.val))
    (allowed : SourceRouteAllowed4 ipChoices (wire p.val))
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (hhl_tl : h.header_len.val ≤ h.total_len.val)
    (hmf : h.more_fragments = v4MF (wire p.val))
    (hfo : h.fragment_offset.val = v4FragmentOffset (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val))
    (hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val)
    (hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val)
    (data : Slice U8)
    (hdata_len : data.length = h.total_len.val - h.header_len.val)
    (hdata_w : wire data.val = payload4 (wire p.val))
    (key : reasm.Key)
    (hks_v : key.source.val = h.source.val) (hkd_v : key.destination.val = h.destination.val)
    (hkv4 : key.version = .V4) (hkpr : key.protocol = h.protocol)
    (k : FictionetSpec.Ip.Host.Key) (hkey_eq : keyOf key = k)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (hrnew_z : r_new.zero = some (zero4of (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)))
    (g : Fragment)
    (hg_ecn : g.ecn = byteAt (wire p.val) 1 % 4)
    (hg_mem : g ∈ r_new.fragments)
    (hfo0 : h.fragment_offset.val = 0)
    (hmf_t : h.more_fragments = true)
    (atIdx : Usize) (r0 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ss0 bs0 ss3 bs3 : Slice _)
    (hdm_al : r0.data_max.val % 8 = 0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hhd0_u : (ss0.val[atIdx.val]'hvl0).head = 0#usize)
    (hwf3 : ReasmWf mem r3)
    (hat_lt3 : atIdx.val < r3.count.val)
    (hcnt3 : r3.count = r0.count) (hdm3 : r3.data_max = r0.data_max) (hearl3 : r3.earliest = r0.earliest)
    (hhold3 : r3.holding = r0.holding)
    (hss3 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ss3)
    (hbs3 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok bs3)
    (hss3_len : ss3.length = ss0.length) (hbs3_len : bs3.length = bs0.length)
    (newTot : Usize) (ecn' : U8) (newReach : Usize)
    (hdata_le_nr : data.length ≤ newReach.val)
    (hss3_set : ss3.val = ss0.val.set atIdx.val
      { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach })
    (hbs3_ot : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bs3.val[pos]? = bs0.val[pos]?)
    (htot1 : (newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val))
    (hreach_new : newReach.val = r_new.reach)
    (hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
      (f.more = false → r_new.last = some f.finish))
    (hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n)
    (hblks_new : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
        ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ r_new.fragments, ∃ u : U8,
        bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
        f.byteAt pos = some (UInt8.ofBitVec u.bv))
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : (ecn'.val &&& 9) ≠ 9)
    (q0 : FictionetSpec.Ip.Host.Reassembly)
    (hm0 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0)
      (keyOf key) q0)
    (hq0 : ∀ p ∈ [IpRecord.EntryPart.first, .deadline, .abandoned], p.Same q0 r_new) :
    ∃ (r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss5 : Slice reasm.Slot) (bs4 : Slice U8),
      KeepZero4Post mem c e4 e6 g4 g6 link p h data key k r_new atIdx r0 r3 ss0 bs0 hvl0 r5 ss5 bs4 := by
  have hvl3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
  have hsl3_eq : ss3.val[atIdx.val]'hvl3 =
      { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
    simp only [hss3_set, List.getElem_set_self]
  have hsl3_idx : Slice.index_usize ss3 atIdx = ok (ss3.val[atIdx.val]'hvl3) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using hvl3))
    rw [hx, hxv]
  have hsl3_hd0 : (ss3.val[atIdx.val]'hvl3).head = 0#usize := by rw [hsl3_eq]; exact hhd0_u
  have htl_le : h.total_len.val ≤ p.length := by
    rw [htl]; have := hwf.fields.total_le_len; rw [wire_length] at this; exact this
  obtain ⟨s2, hs2, hs2v, hs2l⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
        { «end» := h.header_len } ⦃ sl => sl.val = p.val.slice 0 h.header_len.val ∧ sl.length = h.header_len.val ⦄ by
    step as ⟨sl, h1, h2⟩; exact ⟨h1, h2⟩)
  have hhl_le60 : h.header_len.val ≤ 60 := by
    rw [hhl]; unfold v4HeaderLen v4Ihl; have : byteAt (wire p.val) 0 % 16 < 16 := Nat.mod_lt _ (by decide); omega
  have hhl_ge20 : 20 ≤ h.header_len.val := by
    rw [hhl]; unfold v4HeaderLen; have := hwf.fields.ihl_ge_5; omega
  have hgath3 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ssx →
      ∀ (h0 : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h0).phase = .Gathering := by
    intro ssx hssx h0; rw [hss3, Result.ok.injEq] at hssx; subst hssx; rw [hsl3_eq]; exact hgath0
  obtain ⟨r4, hkeep_post⟩ :=
    reasm_keep_headers_spec mem r3 atIdx s2 hwf3 hat_lt3 (by omega) hgath3
  have hkeep := hkeep_post.ok_eq
  have hwf4 := hkeep_post.wf
  have hcnt4 := hkeep_post.count_eq
  have hdm4 := hkeep_post.data_max_eq
  have hhold4 := hkeep_post.holding_eq
  have hearl4 := hkeep_post.earliest_eq
  have hkeep_rel := hkeep_post.slices_after
  obtain ⟨ss4, bs4, hsl4⟩ := hwf4.memSlices
  have hss4 := hsl4.slots_ref
  have hbs4 := hsl4.memory_ref
  have hcnt4_le := hsl4.count_le
  have hblen4 := hsl4.memory_fit
  have hswfs4 := hsl4.slot_wf
  have hheld4 := hsl4.held_iff
  have huniq4 := hsl4.keys_distinct
  obtain ⟨hss4_len, hbs4_len, hss4_set, hbs4_head, hbs4_tail, hbs4_ot⟩ :=
    hkeep_rel ss3 bs3 ss4 bs4 hss3 hbs3 hss4 hbs4
  have hss4_val := hss4_set hvl3
  have hvl4 : atIdx.val < ss4.val.length := by simp only [Slice.length] at hss4_len; omega
  obtain ⟨ss4_0, backS4, hlaw4⟩ := hwf4.laws.1.fields_at r4.slots
  have hss4_0 := hlaw4.ref_eq; have hmutS4 := hlaw4.mut_eq; have hbackS4 := hlaw4.back_ref
  rw [hss4, Result.ok.injEq] at hss4_0; subst hss4_0
  obtain ⟨⟨sl4, backIdx4⟩, hidxMut4, hsl4_eq, hbackIdx4⟩ := ok_of_spec
    (Slice.index_mut_usize_spec ss4 atIdx (by simpa [Slice.length] using hvl4))
  let qlenU : Usize := if Slice.len data < 8#usize then Slice.len data else 8#usize
  have hqlen_ok : (if Slice.len data < 8#usize then ok (Slice.len data) else ok 8#usize) = ok qlenU := by
    dsimp only [qlenU]; split_ifs <;> rfl
  have hqlen_val : qlenU.val = min data.length 8 := by
    dsimp only [qlenU]; clear * -; split_ifs with hlt <;> scalar_tac
  obtain ⟨s4_zq, backZq, hs4_zq, hzq_win⟩ :=
    array_to_mut_ok sl4.zero_quote { «end» := qlenU }
      (by change qlenU.val ≤ (8#usize : Usize).val; rw [hqlen_val]; exact Nat.min_le_right _ _)
  have hs4_zql := hzq_win.length_eq; have hbackZq := hzq_win.back_eq
  obtain ⟨s5_d, hs5_d, hs5_dv, hs5_dl⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := qlenU } data
      (by show qlenU.val ≤ data.length; rw [hqlen_val]; exact Nat.min_le_left _ _))
  obtain ⟨s6_c, hs6_c, hs6_eq⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s4_zq s5_d (by rw [hs4_zql, hs5_dl]))
  let zq' := backZq s6_c
  let sl5 : reasm.Slot := { sl4 with zero := Slice.len data, cast := link, zero_quote := zq' }
  let ss5 := backIdx4 sl5
  let r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r4 with slots := backS4 ss5 }
  have hss5_val : ss5.val = ss4.val.set atIdx.val sl5 := by
    dsimp only [ss5]; rw [hbackIdx4]; exact Slice.set_val_eq ss4 atIdx sl5
  have hss5_len : ss5.length = ss4.length := by simp only [Slice.length, hss5_val, List.length_set]
  have hss5_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r5.slots = ok ss5 :=
    hbackS4 ss5 hss5_len
  have hvl5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hss5_len; omega
  have hsl4_fields : sl4 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach, head := Slice.len s2 } := by
    simp only [hsl4_eq, hss4_val, List.getElem_set_self, hsl3_eq]
  have hsl4_gath : sl4.phase = .Gathering := by rw [hsl4_fields]; exact hgath0
  have hsl4_nf : sl4.phase ≠ .Free := by rw [hsl4_gath]; intro hc; cases hc
  have hwf5 : ReasmWf mem r5 := by
    refine hwf4.with_slots hsl4 ss5 ?slotsRef ?countLe ?slotWf ?heldIff ?keysDistinct
    case slotsRef => exact hss5_ref
    case countLe => rw [hss5_len]; exact hcnt4_le
    case slotWf =>
      intro i hi hili
      rw [show ss5.val[i]'hili = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hili) by simp only [hss5_val]]
      by_cases hieq : i = atIdx.val
      · subst hieq; rw [List.getElem_set_self]
        have hwas := hswfs4 atIdx.val hi
        refine hwas.frame [.slot .zero, .slot .cast, .slot .zeroQuote] (by reasm_same [hsl4_eq]) ?_
        reasm_rest
        case zeroBound =>
          exact fun _ => by show data.length ≤ sl4.reach.val; rw [hsl4_fields]; exact hdata_le_nr
      · rw [List.getElem_set_ne (Ne.symm hieq)]; exact hswfs4 i hi
    case heldIff =>
      intro i hi hili
      rw [show ss5.val[i]'hili = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hili) by simp only [hss5_val]]
      by_cases hieq : i = atIdx.val
      · subst hieq; rw [List.getElem_set_self]; dsimp only [sl5]; rw [hsl4_eq]; exact hheld4 atIdx.val hi
      · rw [List.getElem_set_ne (Ne.symm hieq)]; exact hheld4 i hi
    case keysDistinct =>
      intro i j hi hj hili hilj hne hacti hactj
      rw [show ss5.val[i]'hili = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hili) by simp only [hss5_val]] at hacti ⊢
      rw [show ss5.val[j]'hilj = (ss4.val.set atIdx.val sl5)[j]'(by rw [← hss5_val]; exact hilj) by simp only [hss5_val]] at hactj ⊢
      by_cases hii : i = atIdx.val
      · subst hii; rw [List.getElem_set_self] at hacti ⊢; rw [List.getElem_set_ne hne] at hactj ⊢
        dsimp only [sl5] at hacti ⊢; rw [hsl4_eq] at hacti ⊢; exact huniq4 atIdx.val j hi hj hne hacti hactj
      · by_cases hji : j = atIdx.val
        · subst hji; rw [List.getElem_set_ne (Ne.symm hii)] at hacti ⊢; rw [List.getElem_set_self] at hactj ⊢
          dsimp only [sl5] at hactj ⊢; rw [hsl4_eq] at hactj ⊢; exact huniq4 i atIdx.val hi hj hne hacti hactj
        · rw [List.getElem_set_ne (Ne.symm hii)] at hacti ⊢; rw [List.getElem_set_ne (Ne.symm hji)] at hactj ⊢
          exact huniq4 i j hi hj hne hacti hactj
  have hzq'_take : zq'.val.take (min data.length 8) = data.val.take (min data.length 8) := by
    have h1 : zq'.val = sl4.zero_quote.val.setSlice! 0 s5_d.val := by
      show (backZq s6_c).val = _; rw [hbackZq s6_c, hs6_eq]
    have h8l : sl4.zero_quote.val.length = 8 := by simp
    have hs5_l : s5_d.val.length = min data.length 8 := by show s5_d.length = _; rw [hs5_dl]; exact hqlen_val
    apply List.ext_getElem
    · simp only [List.length_take, h1, List.length_setSlice!, h8l, Slice.length]; omega
    · intro j hj1 hj2
      have hj_lt : j < min data.length 8 := by simp only [List.length_take, h1, List.length_setSlice!, h8l] at hj1; omega
      rw [List.getElem_take, List.getElem_take]
      have hget : zq'.val[j]? = s5_d.val[j]? := by
        rw [h1]
        have hm := List.setSlice!_getElem?_middle sl4.zero_quote.val s5_d.val 0 j ⟨Nat.zero_le _, by omega, by omega⟩
        simpa only [Nat.sub_zero] using hm
      rw [List.getElem?_eq_getElem (by rw [h1, List.length_setSlice!, h8l]; omega),
        List.getElem?_eq_getElem (by omega)] at hget
      have hjeq := Option.some.inj hget
      have hsl_j : s5_d.val[j]'(by omega) = data.val[j]'(by show j < data.length; omega) := by
        have hdv : s5_d.val = data.val.slice 0 qlenU.val := hs5_dv
        have hgl := List.getElem_slice 0 qlenU.val j data.val ⟨by show qlenU.val ≤ data.length; omega, by omega⟩
        simp only [Nat.zero_add] at hgl
        have hget1 : s5_d.val[j]? = (data.val.slice 0 qlenU.val)[j]? := congrArg (·[j]?) hdv
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by
            rw [List.slice_length]
            have hdl_eq : data.val.length = data.length := rfl
            omega)] at hget1
        exact (Option.some.inj hget1).trans hgl
      exact hjeq.trans hsl_j
  have hmatch5_sl5 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs4 atIdx.val sl5 k r_new := by
    have hhead_bs4 : slotHeadBytes bs4 r0.data_max.val atIdx.val h.header_len.val = s2.val := by
      rw [← hs2l]; simpa [hdm3] using hbs4_head
    have hbs4_data_same : ∀ pos < r0.data_max.val,
        bs4.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := by
      intro pos hpos
      exact hbs4_tail (slotBase r0.data_max.val atIdx.val + 128 + pos)
        (by rw [hdm3]; omega)
        (by rw [hdm3]; unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul]; omega)
    have hbs4_blk_same : ∀ b < r0.data_max.val / 8,
        bs4.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? := by
      intro b hb
      have hceil : ceilDiv8 r0.data_max.val = r0.data_max.val / 8 := by unfold ceilDiv8; omega
      exact hbs4_tail (slotBlocksOff r0.data_max.val atIdx.val + b)
        (by rw [hdm3]; unfold slotBlocksOff; omega)
        (by rw [hdm3]; unfold slotBlocksOff slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil]; omega)
    dsimp only [sl5]
    refine SlotMatches.frame hm0 [.slot .total, .slot .ecn, .slot .reach, .slot .head, .slot .zero,
        .slot .cast, .slot .zeroQuote, .entry .fragments, .entry .last, .entry .zero, .bytes]
      (fun p hp => ?_) (fun f hf => ?_)
    · rcases p with p | p | _ | _
      · cases p <;> first
          | (exfalso; revert hp; decide)
          | (show _ = _; rw [hsl4_fields])
      · cases p <;> first
          | (exfalso; revert hp; decide)
          | exact hq0 .first (by decide)
          | exact hq0 .deadline (by decide)
          | exact hq0 .abandoned (by decide)
      · exact hkey_eq.symm
      · exfalso; revert hp; decide
    cases f
    all_goals try (exfalso; revert hf; decide)
    · exact fun _ => hlw_new
    intro _
    refine
      { total_last := by show (sl4.total = _ ∧ _) ∨ _; rw [hsl4_fields]; exact htot1
        reach_eq := by show sl4.reach.val = _; rw [hsl4_fields]; exact hreach_new
        fragments_ok := hfrags_new
        blocks_marked := fun b hb => by rw [hbs4_blk_same b hb]; exact hblks_new b hb
        data_held := fun pos hcov => by
          obtain ⟨f', hf', u, hu, hfb⟩ := hdat_new pos hcov
          have hpos_lt : pos < r0.data_max.val := by
            obtain ⟨f0, hf0, _, hhi0⟩ := hcov; have := (hfrags_new f0 hf0).2.2.1; omega
          exact ⟨f', hf', u, by rw [hbs4_data_same pos hpos_lt]; exact hu, hfb⟩
        ecn_eq := by show sl4.ecn.val = _; rw [hsl4_fields]; exact hecn'_fold
        ecn_no_mix := by show (sl4.ecn.val &&& 9) ≠ 9; rw [hsl4_fields]; exact hecn'_nmix
        head_zero_iff :=
          ⟨fun h0 => by
            change sl4.head.val = 0 at h0; rw [hsl4_fields] at h0; dsimp only at h0
            rw [Slice.len_val, hs2l] at h0; omega,
           fun h0 => by rw [hrnew_z] at h0; cases h0⟩
        zero_source_route := fun _ z hz => by
          rw [hrnew_z, Option.some.injEq] at hz
          subst hz
          exact header4_source_route_allowed _ hwf allowed
        zero_kept := fun z hz => ?_ }
    rw [hrnew_z, Option.some.injEq] at hz; subst hz
    have hsl4_hd : sl4.head.val = h.header_len.val := by
      rw [hsl4_fields]; dsimp only; rw [Slice.len_val, hs2l]
    have hsl4_key : sl4.key = key := by rw [hsl4_fields]; exact hkey0
    refine ⟨by show 0 < sl4.head.val; omega, by show sl4.head.val ≤ 128; omega, by rfl, ?_⟩
    rw [hsl4_key, hkv4]
    have hdg :=
      datagram4_header_eq (wire p.val) hwf
    have hdg_len := hdg.length_eq
    have hdg_wf := hdg.well_formed
    have hdg_hl := hdg.header_len
    have hdg_tl := hdg.total_len
    have hdg_pr := hdg.protocol
    have hdg_fo := hdg.fragment_offset
    have hdg_s4 := hdg.source_bytes
    have hdg_d4 := hdg.destination_bytes
    have hs2_w : wire s2.val = header4 (wire p.val) := by
      rw [hs2v, hhl]; unfold header4 List.slice; simp only [List.drop_zero, wire_take]; rfl
    have htake_dg : (datagram4 (wire p.val)).take h.header_len.val = header4 (wire p.val) := by
      unfold datagram4 header4; rw [hhl, List.take_take]
      have hmin : min (v4HeaderLen (wire p.val)) (v4TotalLength (wire p.val)) = v4HeaderLen (wire p.val) :=
        Nat.min_eq_left (by rw [← hhl, ← htl]; exact hhl_tl)
      rw [hmin]; rfl
    have hdrop_dg : (datagram4 (wire p.val)).drop h.header_len.val = wire data.val := by
      rw [hdata_w]; unfold datagram4 payload4 slice; rw [hhl]
      simp only [List.drop_take]; rfl
    refine ⟨by show wire (slotHeadBytes bs4 r0.data_max.val atIdx.val sl4.head.val) = _; rw [hsl4_hd, hhead_bs4, hs2_w]; rfl,
      by show 20 ≤ sl4.head.val; omega, by show sl4.head.val ≤ 60; omega,
      by show (datagram4 (wire p.val)).length = sl4.head.val + data.length
         rw [hsl4_hd, hdg_len, ← htl, hdata_len]; omega,
      by show (datagram4 (wire p.val)).take sl4.head.val = _; rw [hsl4_hd]; exact htake_dg,
      by show wire (zq'.val.take (min data.length 8)) = ((datagram4 (wire p.val)).drop sl4.head.val).take (min data.length 8)
         rw [hzq'_take, hsl4_hd, hdrop_dg, wire_take],
      V4HeaderTrustedFields.spec {
        len_ge_20 := hdg_wf.fields.len_ge_20
        version_4 := hdg_wf.fields.version_4
        ihl_ge_5 := hdg_wf.fields.ihl_ge_5
        len_ge_header := by
          show v4HeaderLen (datagram4 (wire p.val)) ≤ (datagram4 (wire p.val)).length
          rw [hdg_hl, hdg_len]; exact hwf.fields.header_le_total
        checksum_ok := hdg_wf.fields.checksum_ok },
      by show v4FragmentOffset (datagram4 (wire p.val)) = 0
         rw [hdg_fo, ← hfo, hfo0],
      by show v4MF (datagram4 (wire p.val)) = true
         unfold v4MF datagram4 byteAt
         rw [List.getElem?_take_of_lt (by have := hwf.fields.ihl_ge_5; have := hwf.fields.header_le_total; unfold v4HeaderLen at *; omega)]
         exact hmf.symm.trans hmf_t,
      by show v4HeaderLen (datagram4 (wire p.val)) = sl4.head.val
         rw [hdg_hl, ← hhl, hsl4_hd],
      by show v4TotalLength (datagram4 (wire p.val)) = (datagram4 (wire p.val)).length
         rw [hdg_tl, hdg_len],
      by show source4 (datagram4 (wire p.val)) = _
         rw [hdg_s4, hsrc_nb, hks_v, Nat.mod_eq_of_lt (u32_lt _)],
      by show destination4 (datagram4 (wire p.val)) = _
         rw [hdg_d4, hdst_nb, hkd_v, Nat.mod_eq_of_lt (u32_lt _)],
      by show destined4 (hostOf c e4 e6 g4 g6) (destination4 (datagram4 (wire p.val))) = true
         rw [hdg_d4]; exact haddr.1,
      by show v4Protocol (datagram4 (wire p.val)) = _
         rw [hdg_pr, ← hpr, hkpr],
      by change byteAt (header4 (wire p.val)) 1 % 4 ∈ r_new.fragments.map Fragment.ecn
         have hb1h : byteAt (header4 (wire p.val)) 1 = byteAt (wire p.val) 1 := by
           unfold header4 byteAt; rw [List.getElem?_take_of_lt (by have := hwf.fields.ihl_ge_5; omega)]
         rw [hb1h]; exact List.mem_map.mpr ⟨g, hg_mem, hg_ecn⟩⟩
  refine ⟨r5, ss5, bs4, {
    run := ?_,
    wf := hwf5,
    count := hcnt4.trans hcnt3,
    data_max := hdm4.trans hdm3,
    earliest := hearl4.trans hearl3,
    holding := hhold4.trans hhold3,
    slots_ref := hss5_ref,
    memory_ref := hbs4,
    slots_len := hss5_len.trans (hss4_len.trans hss3_len),
    memory_len := hbs4_len.trans hbs3_len,
    others_kept := ?_,
    slot := ?_,
    other_bytes := ?_,
    slot_matches := ?_ }⟩
  · intro a' s' k_fin hkfin
    refine step_bind hss3 ?_; refine step_bind hsl3_idx ?_
    simp only [hsl3_hd0, ↓reduceIte]
    refine step_bind hs2 ?_; refine step_bind hkeep ?_
    refine step_bind hmutS4 ?_; refine step_bind hidxMut4 ?_
    refine step_bind hqlen_ok ?_; refine step_bind hs4_zq ?_
    refine step_bind hs5_d ?_; refine step_bind hs6_c ?_
    exact hkfin
  · intro _ i hi hne
    simp only [hss5_val, List.getElem_set_ne (Ne.symm hne), hss4_val, hss3_set]
  · intro h5
    have hg5 : ss5.val[atIdx.val]'h5 = sl5 := by simp only [hss5_val, List.getElem_set_self]
    exact ⟨by rw [hg5]; exact hsl4_gath,
      by rw [hg5]; show sl4.deadline = _; rw [hsl4_fields],
      by rw [hg5]; show sl4.key = key; rw [hsl4_fields]; exact hkey0⟩
  · intro j hjne pos hp1 hp2
    have h1 := hbs4_ot j hjne pos (by rw [hdm3]; exact hp1) (by rw [hdm3]; exact hp2)
    exact h1.trans (hbs3_ot j hjne pos hp1 hp2)
  · intro h5
    have hg5 : ss5.val[atIdx.val]'h5 = sl5 := by simp only [hss5_val, List.getElem_set_self]
    rw [hg5]; exact hmatch5_sl5

/-- `v4_fragment_keep_zero_spec_at`, under the name callers use. -/
theorem v4_fragment_keep_zero_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)

    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (hwf : WellFormed4 (wire p.val))
    (allowed : SourceRouteAllowed4 ipChoices (wire p.val))
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (hhl_tl : h.header_len.val ≤ h.total_len.val)
    (hmf : h.more_fragments = v4MF (wire p.val))
    (hfo : h.fragment_offset.val = v4FragmentOffset (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val))
    (hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val)
    (hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val)
    (data : Slice U8)
    (hdata_len : data.length = h.total_len.val - h.header_len.val)
    (hdata_w : wire data.val = payload4 (wire p.val))
    (key : reasm.Key)
    (hks_v : key.source.val = h.source.val) (hkd_v : key.destination.val = h.destination.val)
    (hkv4 : key.version = .V4) (hkpr : key.protocol = h.protocol)
    (k : FictionetSpec.Ip.Host.Key) (hkey_eq : keyOf key = k)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (hrnew_z : r_new.zero = some (zero4of (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)))
    (g : Fragment)
    (hg_ecn : g.ecn = byteAt (wire p.val) 1 % 4)
    (hg_mem : g ∈ r_new.fragments)
    (hfo0 : h.fragment_offset.val = 0)
    (hmf_t : h.more_fragments = true)
    (atIdx : Usize) (r0 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ss0 bs0 ss3 bs3 : Slice _)
    (hdm_al : r0.data_max.val % 8 = 0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hhd0_u : (ss0.val[atIdx.val]'hvl0).head = 0#usize)
    (hwf3 : ReasmWf mem r3)
    (hat_lt3 : atIdx.val < r3.count.val)
    (hcnt3 : r3.count = r0.count) (hdm3 : r3.data_max = r0.data_max) (hearl3 : r3.earliest = r0.earliest)
    (hhold3 : r3.holding = r0.holding)
    (hss3 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ss3)
    (hbs3 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok bs3)
    (hss3_len : ss3.length = ss0.length) (hbs3_len : bs3.length = bs0.length)
    (newTot : Usize) (ecn' : U8) (newReach : Usize)
    (hdata_le_nr : data.length ≤ newReach.val)
    (hss3_set : ss3.val = ss0.val.set atIdx.val
      { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach })
    (hbs3_ot : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bs3.val[pos]? = bs0.val[pos]?)
    (htot1 : (newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val))
    (hreach_new : newReach.val = r_new.reach)
    (hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
      (f.more = false → r_new.last = some f.finish))
    (hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n)
    (hblks_new : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
        ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ r_new.fragments, ∃ u : U8,
        bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
        f.byteAt pos = some (UInt8.ofBitVec u.bv))
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : (ecn'.val &&& 9) ≠ 9)
    (q0 : FictionetSpec.Ip.Host.Reassembly)
    (hm0 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0)
      (keyOf key) q0)
    (hq0 : ∀ p ∈ [IpRecord.EntryPart.first, .deadline, .abandoned], p.Same q0 r_new) :
    ∃ (r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss5 : Slice reasm.Slot) (bs4 : Slice U8),
      KeepZero4Post mem c e4 e6 g4 g6 link p h data key k r_new atIdx r0 r3 ss0 bs0 hvl0 r5 ss5 bs4 :=
  v4_fragment_keep_zero_spec_at mem c e4 e6 g4 g6 link p h hwf
    allowed haddr hhl htl hhl_tl hmf hfo hpr hsrc_nb hdst_nb data hdata_len hdata_w key hks_v hkd_v hkv4
    hkpr k hkey_eq r_new hrnew_z g hg_ecn hg_mem hfo0 hmf_t atIdx r0 r3 ss0 bs0 ss3 bs3 hdm_al hvl0
    hgath0 hkey0 hhd0_u hwf3 hat_lt3 hcnt3 hdm3 hearl3 hhold3 hss3 hbs3 hss3_len hbs3_len newTot ecn'
    newReach hdata_le_nr hss3_set hbs3_ot htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new hecn'_fold
    hecn'_nmix q0 hm0 hq0

/-- The fragment `p` is taken (`frag4` from `q` to `q1`): either `s'` keeps `IpInv` with `q1`, or a silent step ends the datagram it
completed, after the drops that make room for its reply (`RoomMade`). -/
structure FragTaken4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (q : Whole.State) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.frag4 t (wire p.val) (castOf link)) q1
  after : ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ q1.sent4 = q.sent4 ∧ q1.errors6 = q.errors6) ∨
       (∃ drops left ev2 q2, IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) t c.path_mtu_expiry_ms.2 q1 drops left
           (IpLayerFrontFitting.RingRefuses (hostOf c e4 e6 g4 g6) { q1 with owed := left } ev2) ∧
         QuietStep mem c e4 e6 g4 g6 t q s' { q1 with owed := left } ev2 q2))

/-- The fragment `p` is taken (`frag4` from `q` to `q1`) and `s'` holds the datagram it completed. -/
structure FragHeld4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (q : Whole.State) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.frag4 t (wire p.val) (castOf link)) q1
  data : Nonempty (V4HeldData mem c e4 e6 g4 g6 s' q1)
  sent4_eq : q1.sent4 = q.sent4
  errors6_eq : q1.errors6 = q.errors6

/-- A partial overlap discards the stored fragments and leaves nothing to hand up. -/
structure FragDiscardedOverlap4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (q : Whole.State) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.discardOverlap4 t (wire p.val) (castOf link)) q'
  inv : IpInv mem c e4 e6 g4 g6 s' q'
  sent4_eq : q'.sent4 = q.sent4
  errors6_eq : q'.errors6 = q.errors6

/-- What the arrival of an IPv4 fragment does from the state `s`, `q` that remains once the reassembly of its key
past its deadline has ended: it drops the fragment (`recv4` with no output, or `dropFull4` at a full table),
or takes it (`frag4`) with the datagram it may complete, or holds the completed datagram. -/
abbrev FragBody
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  (a = .Done ∧ s' = s ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv4 (wire p.val) (castOf link) .none) q) ∨
  (a = .Done ∧ s'.host.now.val = t ∧
    ∃ q1, FragTaken4 mem c e4 e6 g4 g6 t link p q s' q1) ∨
  (a = .Held ∧ s'.host.now.val = t ∧
    ∃ q1, FragHeld4 mem c e4 e6 g4 g6 t link p q s' q1) ∨
  (a = .Done ∧ s'.host.now.val = t ∧
    ∃ q', FragDiscardedOverlap4 mem c e4 e6 g4 g6 t link p q s' q') ∨
  (a = .Done ∧ s'.host.now.val = t ∧ IpInv mem c e4 e6 g4 g6 s' q ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropFull4 t (wire p.val) (castOf link)) q)

theorem hostOf_limit4_ge {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} (hok : ConfigOk c e4 e6 g4 g6) : 576 ≤ limit4 (hostOf c e4 e6 g4 g6) := by
  have := hostOf_mtu4_ge_576 hok
  unfold limit4 hostOf RfcFormIpReading.ipHostOf; dsimp only [ipv4MinReassembly]; omega

end IpLayerV4
