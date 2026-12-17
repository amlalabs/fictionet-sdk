import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6GatherHelpers
import IpLayer.Lemmas.SpecFields.FragEvent6

/-! First-fragment (`start = 0, head = 0`) and non-first-fragment completion
branches of evolved IPv6 fragment gathering (`v6.gather`) after ECN marking
succeeds. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6GM (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6GatherMarkedEvolved

variable {R MB : Usize}

/-- Complete evolved IPv6 fragment gathering once `place`, `ends`, and
`mark_ecn` have all succeeded, handling both the first-fragment (`start = 0`
with `head = 0`) and non-first-fragment branches. -/
theorem v6_gather_marked_taking {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {taken : TakenAddress} (fits : taken.Fits6 e6)
    (s_o : StackDriven.IpState R MB) (q_o : Whole.State)
    (now : U64) (t : Nat) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f i1 : Usize) (f : fictionet_proto_ip.ipv6.Fragment)
    (h40_atf : 40 ≤ at_f.val) (hatf_128 : at_f.val ≤ 128) (hi1_val : i1.val = at_f.val + 8)
    (hatf8_le : at_f.val + 8 ≤ h.end.val) (hend_le : h.end.val ≤ p.length)
    (hlim_eq : h.end.val = limit6 (wire p.val))
    (hfld_pos : h.field.val = 6 ∨ (40 ≤ h.field.val ∧ h.field.val < at_f.val))
    (hv6 : v6Version (wire p.val) = 6) (haddr : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val))
    (hf_next : f.next_header.val = fragNext (wire p.val) at_f.val)
    (hf_more : f.more = fragMore (wire p.val) at_f.val)
    (hzero_props : fragOffset (wire p.val) at_f.val = 0 →
      fragMore (wire p.val) at_f.val = true ∧
      v6ErrorInspectLength ((wire p.val).take (limit6 (wire p.val))) = limit6 (wire p.val) ∧
      (∃ e ∈ (ipv6Walk (protocolConfig6 (hostOf c e4 e6 g4 g6)) ((wire p.val).take (limit6 (wire p.val)))).exts,
        ∃ i, e.ext = .fragment 0 true i) ∧
      chainUpperAt (v6NextHeader ((wire p.val).take (limit6 (wire p.val)))) 40
        (slice ((wire p.val).take (limit6 (wire p.val))) 40 (limit6 (wire p.val) - 40)) =
        (chainUpperAt (fragNext (wire p.val) at_f.val) 0 (((wire p.val).take (limit6 (wire p.val))).drop (at_f.val + 8))).map
          (fun pr => (pr.1, pr.2 + at_f.val + 8)))
    (data : Slice U8) (hdata_val : data.val = p.val.slice (at_f.val + 8) h.end.val)
    (hdata_len : data.length = h.end.val - (at_f.val + 8))
    (startU endU : Usize) (hstart_eq : startU.val = 8 * fragOffset (wire p.val) at_f.val)
    (hend_eq : endU.val = startU.val + data.length)
    (eff : U64) (heff_val : eff.val = t) (heff_lt : eff.val < U64.max)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (heff_ge : s.host.now.val ≤ eff.val)
    (hdl_le_dm : data.length ≤ s.reasm.data_max.val)
    (hfit_dm : startU.val + data.length ≤ s.reasm.data_max.val)
    (key : reasm.Key) (hkey_v6 : key.version = .V6) (hcanon : KeyCanonical key)
    (k : Key) (hk_def : k = Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)) (hkey_eq : keyOf key = k)
    (atIdx : Usize) (r0 r3 : IpReasmV6R R MB)
    (hcnt0 : r0.count = s.reasm.count) (hdm0 : r0.data_max = s.reasm.data_max)
    (hhold0 : r0.holding = s.reasm.holding) (hat_lt0 : atIdx.val < r0.count.val)
    (rCfg : HostConfig) {life : Key → Nat}
    (hto_r : times.Reads life q.reasm)
    (qr0 qrRest : List (Key × Reassembly))
    (hrinv0 : ReasmInv (life := life) (StackEffect.Tx.ipMem R MB) rCfg r0 qr0)
    (ss0 bs0 ss3 bs3 : Slice _)
    (hvl0 : atIdx.val < ss0.val.length) (hblen0 : r0.count.val * slotBytesNat r0.data_max.val ≤ bs0.length)
    (q_base r_new r_next : Reassembly) (g : Fragment)
    (hrnext_eq : r_next = r_new)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hmatch0 : SlotMatches (life := life) rCfg r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) (keyOf key) q_base)
    (hG0 : SlotGathering (destined4 rCfg) r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) q_base)
    (hq_nab : q_base.abandoned = false)
    (hg_start : g.start = startU.val) (hg_bytes : g.bytes = wire data.val) (hg_finish : g.finish = endU.val)
    (hg_more : g.more = f.more) (hg_ecn : g.ecn = byteAt (wire p.val) 1 / 16 % 4)
    (haligned : Aligned g) (hnov : ¬ ∃ h0 ∈ q_base.fragments, Overlap g h0)
    (hrnew_eq : r_new = { q_base with
      fragments := q_base.fragments ++ [g]
      last := if g.more then q_base.last else some g.finish
      zero := match q_base.zero with
        | some z' => some z'
        | none => zeroIf6 (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val
            (IpLayerV4.castOf cast != .unicast) g })
    (q1 : Whole.State) (kr : Key)
    (hq1_eq : q1 = { q with reasm := qrRest ++ [(k, r_next)] })
    (hqrRest_eq : qrRest = q.reasm.filter (fun e => decide (e.1 ≠ kr)))
    (hqr1_pw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (ev0 : Whole.Ev)
    (hev0 : Whole.Frag6Ev t (wire p.val) (IpLayerV4.castOf cast != .unicast) at_f.val h.field.val ev0)
    (hstep1 : (¬ ∃ n z', Finished r_next n z') → Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q ev0 q1)
    (hstep1_held : (∃ n z', Finished r_next n z') → Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q ev0 { q1 with held := some k })
    (hqbase_zok : ∀ z, q_base.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (hqbase_pos : ∀ f0 ∈ q_base.fragments, f0.start < f0.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = Key.v6 source destination ident → destination6 z.header = destination)
    (hpos_new : ∀ f0 ∈ r_new.fragments, f0.start < f0.finish)
    (hwf3 : ReasmWf (StackEffect.Tx.ipMem R MB) r3)
    (hcnt3 : r3.count = r0.count) (hdm3 : r3.data_max = r0.data_max)
    (hearl3 : r3.earliest = r0.earliest) (hhold3 : r3.holding = r0.holding)
    (hss3 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ss3)
    (hbs3 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok bs3)
    (hss3_len : ss3.length = ss0.length) (hbs1l : bs3.length = bs0.length)
    (hvl3 : atIdx.val < ss3.val.length)
    (newTot newReach : Usize) (ecn' : U8)
    (hnr_val : newReach.val = max (ss0.val[atIdx.val]'hvl0).reach.val endU.val)
    (hsl3_eq : ss3.val[atIdx.val]'hvl3 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach })
    (hss3_set : ss3.val = ss0.val.set atIdx.val { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach })
    (hbs3_hd0 : ∀ pos < 128, bs3.val[slotBase r0.data_max.val atIdx.val + pos]? = bs0.val[slotBase r0.data_max.val atIdx.val + pos]?)
    (hbs3_dt : ∀ pos < r0.data_max.val,
      bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
        if startU.val ≤ pos ∧ pos < endU.val then data.val[pos - startU.val]?
        else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]?)
    (hbs3_bk : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? =
        if startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val then some 1#u8
        else bs0.val[slotBlocksOff r0.data_max.val atIdx.val + b]?)
    (hbs3_ot0 : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bs3.val[pos]? = bs0.val[pos]?)
    (htot1 : (newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val))
    (hm0_iff : f.more = false →
      ((ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨ (ss0.val[atIdx.val]'hvl0).total = endU) ∧
      newReach.val ≤ endU.val)
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : (ecn'.val &&& 9) ≠ 9)
    (hmk_rinv : ∀ (r_cur : IpReasmV6R R MB) (ssc : Slice reasm.Slot) (bsc : Slice U8),
      ReasmWf (StackEffect.Tx.ipMem R MB) r_cur → r_cur.count = r0.count → r_cur.data_max = r0.data_max →
      r_cur.earliest = r0.earliest →
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∀ (hsscl : ssc.length = ss0.length), bsc.length = bs0.length →
      (∀ i (hi : i < ssc.val.length), i ≠ atIdx.val → ssc.val[i]'hi = ss0.val[i]'(Nat.lt_of_lt_of_eq hi hsscl)) →
      (∀ (h_1 : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'h_1).phase.isActive = true ∧ (ssc.val[atIdx.val]'h_1).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
        (ssc.val[atIdx.val]'h_1).key = key ∧ SlotMatches (life := life) rCfg r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h_1) k r_next) →
      (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos → pos < slotBase r0.data_max.val (j + 1) →
        bsc.val[pos]? = bs0.val[pos]?) →
      ReasmInv (life := life) (StackEffect.Tx.ipMem R MB) rCfg r_cur (qrRest ++ [(k, r_next)]))
    (fin : (∃ a s', v6.gather (StackEffect.Tx.ipMem R MB) s_o now cast p h at_f = ok (a, s') ∧
        FragBody6Evolved (times := times) c e4 e6 r4 r6 g4 g6 t eff cast p at_f h.field.val s q a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) →
      ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s_o q_o now t cast p h at_f a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken))
    (hrun_after_mark : ∀ (a' : fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken) (s' : StackDriven.IpState R MB),
      (if startU = 0#usize then
        do
          let s_sl ← (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots
          let s1 ← Slice.index_usize s_sl atIdx
          if s1.head = 0#usize then
            let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := at_f }
            let r4 ← reasm.Reassembly.keep_headers (StackEffect.Tx.ipMem R MB) r3 atIdx s2
            let (s3, as_mut_back) ← (StackEffect.Tx.ipMem R MB).coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r4.slots
            let (slot, index_mut_back) ← Slice.index_mut_usize s3 atIdx
            let i7 := Slice.len data
            let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut slot.zero_quote)
            let s5 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start := at_f, «end» := i1 }
            let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
            let a := to_slice_mut_back s6
            let s7 := index_mut_back { slot with zero := i7, cast := cast, next := f.next_header, field := h.field, zero_quote := a }
            let t_sl := as_mut_back s7
            let b4 ← reasm.Reassembly.complete (StackEffect.Tx.ipMem R MB) { r4 with slots := t_sl } atIdx
            if b4 then v6.reassembled (StackEffect.Tx.ipMem R MB) { s with host := { s.host with now := eff }, reasm := { r4 with slots := t_sl } } eff atIdx
            else ok (.Done, { s with host := { s.host with now := eff }, reasm := { r4 with slots := t_sl } })
          else
            let b4 ← reasm.Reassembly.complete (StackEffect.Tx.ipMem R MB) r3 atIdx
            if b4 then v6.reassembled (StackEffect.Tx.ipMem R MB) { s with host := { s.host with now := eff }, reasm := r3 } eff atIdx
            else ok (.Done, { s with host := { s.host with now := eff }, reasm := r3 })
      else
        do
          let b4 ← reasm.Reassembly.complete (StackEffect.Tx.ipMem R MB) r3 atIdx
          if b4 then v6.reassembled (StackEffect.Tx.ipMem R MB) { s with host := { s.host with now := eff }, reasm := r3 } eff atIdx
          else ok (.Done, { s with host := { s.host with now := eff }, reasm := r3 })) = ok (a', s') →
      v6.gather (StackEffect.Tx.ipMem R MB) s_o now cast p h at_f = ok (a', s')) :
    ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s_o q_o now t cast p h at_f a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
  let mem := StackEffect.Tx.ipMem R MB
  let host_eff : IpHostV6GM R MB := { s.host with now := eff }
  have hk_v6 : ∃ sv dv iv, k = .v6 sv dv iv := ⟨_, _, _, hk_def⟩
  have hfrags_new : ∀ f0 ∈ r_new.fragments, Aligned f0 ∧ f0.start % 8 = 0 ∧ f0.finish ≤ r0.data_max.val ∧ f0.ecn < 4 ∧
      (f0.more = false → r_new.last = some f0.finish) := by
    intro f0 hf0; rw [hrnew_eq] at hf0; simp only [List.mem_append, List.mem_singleton] at hf0
    rcases hf0 with hm_o | rfl
    · obtain ⟨ha, hs8, hfin_le, he4, hm0⟩ := hG0.fragments_ok f0 hm_o
      refine ⟨ha, hs8, hfin_le, he4, fun hfm => ?_⟩
      have hlo := hm0 hfm
      cases hgm : g.more with
      | true => rw [hrnew_eq]; simp [hgm, hlo]
      | false =>
        have hc0 := hm0_iff (hg_more.symm.trans hgm)
        rcases hG0.total_last with ⟨_, hno⟩ | ⟨htne, hls⟩
        · rw [hlo] at hno; cases hno
        · rw [hlo] at hls; rcases hc0.1 with hu | heq_e
          · exact absurd hu htne
          · rw [hrnew_eq]; simp [hgm, hg_finish, (Option.some.inj hls).trans (congrArg UScalar.val heq_e)]
    · refine ⟨haligned, by rw [hg_start, hstart_eq]; omega, by rw [hg_finish, hend_eq, hdm0]; exact hfit_dm,
        by rw [hg_ecn]; exact Nat.mod_lt _ (by decide), fun hgm => by rw [hrnew_eq]; simp [hgm]⟩
  have hreach_new : newReach.val = r_new.reach := by
    rw [hnr_val, hG0.reach_eq, ← hg_finish, hrnew_eq]; unfold Reassembly.reach; simp only [IpLayerV6.reach_append_singleton]
  have hlw_new : ∀ n, r_new.last = some n → ∃ f0 ∈ r_new.fragments, f0.more = false ∧ f0.finish = n := by
    intro n hn; rw [hrnew_eq] at hn ⊢; cases hgm : g.more with
    | true =>
      simp only [hgm, ↓reduceIte] at hn
      obtain ⟨f0, hf0, hfm, hff⟩ := hmatch0.lastWitness hgath0 n hn
      exact ⟨f0, List.mem_append_left _ hf0, hfm, hff⟩
    | false =>
      simp only [hgm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
      exact ⟨g, List.mem_append_right _ List.mem_cons_self, hgm, hn⟩
  have hblks_new : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
        ∃ f0 ∈ r_new.fragments, f0.start < f0.finish ∧ f0.start / 8 ≤ b ∧ b < ceilDiv8 f0.finish := by
    intro b hb; rw [hbs3_bk b hb]
    by_cases hhit : startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val
    · simp only [hhit.1, hhit.2.1, hhit.2.2, and_self, ↓reduceIte, true_iff]
      exact ⟨g, by rw [hrnew_eq]; exact List.mem_append_right _ List.mem_cons_self,
        by rw [hg_start, hg_finish]; exact hhit.1, by rw [hg_start]; exact hhit.2.1, by rw [hg_finish]; exact hhit.2.2⟩
    · simp only [hhit, ↓reduceIte, hG0.blocks_marked b hb]
      constructor
      · rintro ⟨f0, hf0, h1, h2, h3⟩; exact ⟨f0, by rw [hrnew_eq]; exact List.mem_append_left _ hf0, h1, h2, h3⟩
      · rintro ⟨f0, hf0, h1, h2, h3⟩; rw [hrnew_eq] at hf0; simp only [List.mem_append, List.mem_singleton] at hf0
        rcases hf0 with hmo | rfl
        · exact ⟨f0, hmo, h1, h2, h3⟩
        · rw [hg_start] at h1 h2; rw [hg_finish] at h1 h3; exact absurd ⟨h1, h2, h3⟩ hhit
  have hdat_new : ∀ pos, (∃ f0 ∈ r_new.fragments, f0.start ≤ pos ∧ pos < f0.finish) →
      ∃ f0 ∈ r_new.fragments, ∃ u : U8,
        bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
        f0.byteAt pos = some (UInt8.ofBitVec u.bv) := by
    rintro pos ⟨f0, hf0, hlo0, hhi0⟩
    rw [hbs3_dt pos (by have := (hfrags_new f0 hf0).2.2.1; omega)]
    by_cases hin : startU.val ≤ pos ∧ pos < endU.val
    · simp only [hin.1, hin.2, and_self, ↓reduceIte]
      have hidx_d : pos - startU.val < data.val.length := by show pos - startU.val < data.length; omega
      refine ⟨g, by rw [hrnew_eq]; exact List.mem_append_right _ List.mem_cons_self, data.val[pos - startU.val]'hidx_d,
        List.getElem?_eq_getElem hidx_d, ?_⟩
      unfold Fragment.byteAt
      simp only [hg_start, hin.1, ↓reduceIte, hg_bytes, wire, List.getElem?_map, List.getElem?_eq_getElem hidx_d, Option.map_some]
    · simp only [hin, ↓reduceIte]
      have hex_old : ∃ f0 ∈ q_base.fragments, f0.start ≤ pos ∧ pos < f0.finish := by
        rw [hrnew_eq] at hf0; simp only [List.mem_append, List.mem_singleton] at hf0
        rcases hf0 with hmo | rfl
        · exact ⟨f0, hmo, hlo0, hhi0⟩
        · rw [hg_start] at hlo0; rw [hg_finish] at hhi0; exact absurd ⟨hlo0, hhi0⟩ hin
      obtain ⟨f', hf', u, hu, hfb⟩ := hG0.data_held pos hex_old
      exact ⟨f', by rw [hrnew_eq]; exact List.mem_append_left _ hf', u, hu, hfb⟩
  have hclose_fin : ∀ (a' : _) (s' : _) (r_cur : _) (hr : v6.gather mem s_o now cast p h at_f = ok (a', s'))
      (hgf : GatherFinishEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 q eff t k r_new s atIdx r_cur q1 host_eff a' s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)),
      ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s_o q_o now t cast p h at_f a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
    intro a' s' r_cur hr hgf
    have hnow' : s'.host.now.val = t := by rw [hgf.core.now_eq]; exact heff_val
    rcases hgf.outcome with ⟨rfl, hrest⟩ | ⟨rfl, ⟨hhd⟩, hs4'⟩
    · rcases hrest with ⟨hinv', hinv6', hunf', hs4'⟩ | ⟨hfin, ag, qa, ev2, sg6, q2, hag, hsilent⟩
      · exact fin ⟨.Done, s', hr, Or.inr (Or.inl ⟨rfl, hnow', hgf.core, hgf.routes4, hgf.routes6, hgf.last6_until,
          q1, ev0, hev0, hstep1 (by rw [hrnext_eq]; exact hunf'), Or.inl ⟨hinv', hinv6', hs4'⟩⟩)⟩
      · exact fin ⟨.Done, s', hr, Or.inr (Or.inl ⟨rfl, hnow', hgf.core, hgf.routes4, hgf.routes6, hgf.last6_until,
          { q1 with held := some k }, ev0, hev0, hstep1_held (by rw [hrnext_eq]; exact hfin),
          Or.inr ⟨ag, qa, ev2, sg6, q2, hag, hsilent⟩⟩)⟩
    · have hk_eq : hhd.k = k := (Option.some.inj hhd.heldEq).symm
      have hmem_hhd : (k, hhd.r) ∈ q1.reasm := by have hm := hhd.memQ; dsimp only at hm; rw [hk_eq] at hm; exact hm
      have hr_eq : hhd.r = r_next := pairwise_unique_val hqr1_pw hmem_hhd (by rw [hq1_eq]; exact List.mem_append_right _ List.mem_cons_self)
      exact fin ⟨.Held, s', hr, Or.inr (Or.inr ⟨rfl, hnow', hgf.core, hgf.routes4, hgf.routes6, hgf.last6_until,
        { q1 with held := some k }, ev0, hev0, hstep1_held ⟨hhd.n, hhd.z, by rw [← hr_eq]; exact hhd.finished⟩,
        ⟨hhd⟩, hs4'⟩)⟩
  by_cases hfirst0 : startU = 0#usize ∧ (ss0.val[atIdx.val]'hvl0).head = 0#usize
  · obtain ⟨hstart0, hhd0_u⟩ := hfirst0
    have hg_start0 : g.start = 0 := by rw [hg_start, hstart0]; rfl
    have hfo0 : fragOffset (wire p.val) at_f.val = 0 := by
      have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; omega
    obtain ⟨hfm_t, hinv_insp, hinv_fext, hinv_shift⟩ := hzero_props hfo0
    have hqbase_znone : q_base.zero = none := hG0.head_zero_iff.mp (by rw [hhd0_u]; rfl)
    have hcast_eq : (IpLayerV4.castOf cast != .unicast) = (cast != .Unicast) := by
      cases cast <;> simp [IpLayerV4.castOf, bne, BEq.beq]
    have hrnew_z : r_new.zero = some (zero6of (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val (cast != .Unicast)) := by
      rw [hrnew_eq]; simp only [hqbase_znone, zeroIf6, hg_start0, ↓reduceIte, hcast_eq]
    have hbs3_dt0_0 : ∀ pos < r0.data_max.val,
        bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
          if pos < data.length then data.val[pos]?
          else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := fun pos hpos => by
      have := hbs3_dt pos hpos; rw [hstart0] at this; simp [hend_eq, hstart0] at this; exact this
    have hlife : life (keyOf key) = timeout (hostOf c e4 (withTaken6 e6 taken) g4 g6) (keyOf key) :=
      hto_r.timeout6 ⟨_, _, _, hkey_eq.trans hk_def⟩ _
    obtain ⟨r5, ss5, bs4, hkz⟩ :=
      v6_gather_keep_zero_spec mem c e4 (withTaken6 e6 taken) g4 g6 cast p h at_f i1 f h40_atf hatf_128 hi1_val
        hatf8_le hend_le hlim_eq hfld_pos hv6 (addressed6_withTaken6 haddr) hf_next hinv_insp hinv_fext hinv_shift
        data hdata_val hdata_len atIdx r0 r3 (by rw [hdm0]; exact hdl_le_dm)
        key hkey_v6 hcanon k hkey_eq r_new hrnew_z
        g hg_start0 (by rw [hg_finish, hend_eq, hstart0]; simp) (by rw [hg_more, hf_more]; exact hfm_t)
        hg_ecn (by rw [hrnew_eq]; exact List.mem_append_right _ List.mem_cons_self)
        ss0 bs0 ss3 bs3 hrinv0.wf.dataMaxAligned hvl0 hgath0 hkey0 hhd0_u hwf3
        (by rw [hcnt3]; exact hat_lt0) hcnt3 hdm3 hearl3 hhold3 hss3 hbs3 hss3_len hbs1l
        newTot ecn' newReach (by rw [hnr_val, hend_eq, hstart0]; simp) hss3_set hbs3_dt0_0 hbs3_ot0
        htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new hecn'_fold hecn'_nmix (by rw [hrnew_eq]; exact hq_nab)
        (by rw [hrnew_eq, ← hkey_eq, ← hlife]; exact hmatch0.deadlineEq) (by rw [hrnew_eq]; exact hmatch0.firstEq)
        (by rw [← hkey_eq, ← hlife]; exact hmatch0.timeoutEq)
    have zeroKeyDestination5 : ∀ z, r_new.zero = some z → ∀ source destination ident,
        k = Key.v6 source destination ident → destination6 z.header = destination := fun z stored s_ d_ i_ keyed =>
      (hkz.zero_destination z stored).trans (Key.v6.inj (hk_def.symm.trans keyed)).2.1
    have hzok5_stored : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z :=
      fun z stored => (hkz.zero_ok z stored).toV6ZeroStored
    have hzok5_addr : ∀ z, r_new.zero = some z → Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) z.header := fun z stored =>
      addressed6_same_destination ⟨(hkz.zero_ok z stored).headerAddr.fields.src_not_multicast, (hkz.zero_ok z stored).headerAddr.fields.src_not_loopback⟩ haddr
        (zeroKeyDestination5 z stored _ _ _ hk_def)
    have hsm5 : ∀ (h5 : atIdx.val < ss5.val.length),
        SlotMatches (life := life) rCfg r0.data_max.val bs4 atIdx.val (ss5.val[atIdx.val]'h5) k r_new := fun h5 =>
      slotMatches_v6_cfg (hto_r.timeout6 ⟨_, _, _, hk_def⟩ (hostOf c e4 (withTaken6 e6 taken) g4 g6)).symm (by rw [(hkz.slot_at h5).2.2, hkey_v6]) (hkz.slot_matches h5)
    have hrinv5 : ReasmInv (life := life) mem rCfg r5 q1.reasm := by
      rw [hq1_eq]
      exact hmk_rinv r5 ss5 bs4 hkz.wf hkz.count hkz.data_max hkz.earliest hkz.slots_ok hkz.memory_ok
        hkz.slots_len hkz.memory_len (hkz.slots_other hkz.slots_len)
        (fun h5 => ⟨by rw [(hkz.slot_at h5).1]; rfl, (hkz.slot_at h5).2.1, (hkz.slot_at h5).2.2,
          by rw [hrnext_eq]; exact hsm5 h5⟩) hkz.memory_other
    obtain ⟨a', s', hgf⟩ :=
      v6_gather_finish_taking fits s q hinv hinv6 eff t heff_val heff_ge heff_lt key hkey_v6 k hk_v6 r_new
        hzok5_stored hzok5_addr hpos_new zeroKeyDestination5
        atIdx r5 (by rw [hkz.count]; exact hat_lt0) (hkz.count.trans hcnt0) (hkz.data_max.trans hdm0)
        (hkz.holding.trans hhold0) q1 kr (by rw [hq1_eq, hrnext_eq, hqrRest_eq]) hto_r hrinv5
        (fun ssc bsc hssc hbsc => by
          rw [hkz.slots_ok, Result.ok.injEq] at hssc; subst hssc
          rw [hkz.memory_ok, Result.ok.injEq] at hbsc; subst hbsc
          have hss5_len := hkz.slots_len
          have hvl5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hss5_len; omega
          exact ⟨hvl5, (hkz.slot_at hvl5).1, (hkz.slot_at hvl5).2.2, by rw [hkz.data_max]; exact hsm5 hvl5⟩)
    have hrun_full : v6.gather mem s_o now cast p h at_f = ok (a', s') :=
      hrun_after_mark a' s' (by
        simp only [hstart0, ↓reduceIte]
        exact hkz.run_eq a' s' (fun r_fin => do
          let b4 ← reasm.Reassembly.complete mem r_fin atIdx
          if b4 then v6.reassembled mem { s with host := host_eff, reasm := r_fin } eff atIdx
          else ok (fictionet_core.layer.Arrival.Done, ({ s with host := host_eff, reasm := r_fin } : StackDriven.IpState R MB))) hgf.run_ok)
    exact hclose_fin a' s' r5 hrun_full hgf
  · have hrnew_z : r_new.zero = q_base.zero := by
      cases hz_o : q_base.zero with
      | some z' => rw [hrnew_eq]; simp [hz_o]
      | none =>
        have hhd0_eq : (ss0.val[atIdx.val]'hvl0).head = 0#usize := UScalar.eq_of_val_eq (by rw [hG0.head_zero_iff.mpr hz_o]; rfl)
        have hstart_ne : startU ≠ 0#usize := fun hs => hfirst0 ⟨hs, hhd0_eq⟩
        have hg_s_ne : g.start ≠ 0 := fun h0 => hstart_ne (UScalar.eq_of_val_eq (by rw [← hg_start, h0]; rfl))
        rw [hrnew_eq]; simp [hz_o, zeroIf6, hg_s_ne]
    have hzok_stored : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z :=
      fun z stored => hqbase_zok z (hrnew_z.symm.trans stored)
    have hzok_addr : ∀ z, r_new.zero = some z → Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) z.header := fun z stored =>
      addressed6_same_destination (hzok_stored z stored).headerSource haddr (hkey_new z stored _ _ _ hk_def)
    have hmatch0_h : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) k q_base :=
      slotMatches_v6_cfg (hto_r.timeout6 ⟨_, _, _, hk_def⟩ (hostOf c e4 e6 g4 g6)) (by rw [hkey0, hkey_v6]) (by have hm := hmatch0; rwa [hkey_eq] at hm)
    have hmatch3_h : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'hvl3) k r_new :=
      v6_gather_nonfirst_slot_match c e4 e6 g4 g6 r0 atIdx startU endU newTot newReach ecn' key k q_base r_new g
        ss0 ss3 bs0 bs3 hat_lt0 hvl0 hvl3 hblen0 hbs1l hrinv0.wf.dataMaxAligned
        hkey_v6 hgath0 hkey0 hmatch0_h hqbase_pos hnov
        hg_start hg_finish (by have := hpos_new g (by rw [hrnew_eq]; exact List.mem_append_right _ List.mem_cons_self); omega)
        (by rw [hrnew_eq]) (by rw [hrnew_eq]) (by rw [hrnew_eq]) hrnew_z hsl3_eq
        (fun pos hlo hhi => by
          have := hbs3_hd0 (pos - slotBase r0.data_max.val atIdx.val) (by omega)
          rwa [Nat.add_sub_cancel' hlo] at this)
        (fun pos hpos => by
          have h := hbs3_dt pos hpos
          by_cases hin : startU.val ≤ pos ∧ pos < endU.val
          · simp only [hin]; rfl
          · simp only [hin, ↓reduceIte] at h ⊢; exact h)
        htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new hecn'_fold hecn'_nmix
    have hmatch3 : SlotMatches (life := life) rCfg r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'hvl3) k r_new :=
      slotMatches_v6_cfg (hto_r.timeout6 ⟨_, _, _, hk_def⟩ (hostOf c e4 e6 g4 g6)).symm (by rw [hsl3_eq]; dsimp only; rw [hkey0, hkey_v6]) hmatch3_h
    have hrinv3 : ReasmInv (life := life) mem rCfg r3 q1.reasm := by
      rw [hq1_eq]
      exact hmk_rinv r3 ss3 bs3 hwf3 hcnt3 hdm3 hearl3 hss3 hbs3 hss3_len hbs1l
        (fun i hi hne => by simp only [hss3_set, List.getElem_set_ne (Ne.symm hne)])
        (fun _ => ⟨by rw [hsl3_eq, hgath0]; rfl, by rw [hsl3_eq], by rw [hsl3_eq]; exact hkey0, by rw [hrnext_eq]; exact hmatch3⟩)
        hbs3_ot0
    obtain ⟨a', s', hgf⟩ :=
      v6_gather_finish_taking fits s q hinv hinv6 eff t heff_val heff_ge heff_lt key hkey_v6 k hk_v6 r_new
        hzok_stored hzok_addr hpos_new hkey_new atIdx r3 (by rw [hcnt3]; exact hat_lt0)
        (hcnt3.trans hcnt0) (hdm3.trans hdm0) (hhold3.trans hhold0) q1 kr (by rw [hq1_eq, hrnext_eq, hqrRest_eq]) hto_r hrinv3
        (fun ssc bsc hssc hbsc => by
          rw [hss3, Result.ok.injEq] at hssc; subst hssc
          rw [hbs3, Result.ok.injEq] at hbsc; subst hbsc
          exact ⟨hvl3, by rw [hsl3_eq]; exact hgath0, by rw [hsl3_eq]; exact hkey0, by rw [hdm3]; exact hmatch3⟩)
    have hrun_full : v6.gather mem s_o now cast p h at_f = ok (a', s') :=
      hrun_after_mark a' s' (by
        by_cases hs0 : startU = 0#usize
        · have hhd_ne : (ss0.val[atIdx.val]'hvl0).head ≠ 0#usize := fun hh => hfirst0 ⟨hs0, hh⟩
          have hsl3_idx : Slice.index_usize ss3 atIdx = ok (ss3.val[atIdx.val]'hvl3) := by
            obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using hvl3))
            rw [hx, hxv]
          have hsl3_hdne : (ss3.val[atIdx.val]'hvl3).head ≠ 0#usize := by rw [hsl3_eq]; exact hhd_ne
          simp only [hs0, ↓reduceIte]; refine v6_step_bind hss3 (v6_step_bind hsl3_idx ?_)
          simp only [hsl3_hdne, ↓reduceIte]; exact hgf.run_ok
        · simp only [hs0, ↓reduceIte]; exact hgf.run_ok)
    exact hclose_fin a' s' r3 hrun_full hgf

end V6GatherMarkedEvolved

#print axioms v6_gather_marked_taking

end StackGlue.Poll
